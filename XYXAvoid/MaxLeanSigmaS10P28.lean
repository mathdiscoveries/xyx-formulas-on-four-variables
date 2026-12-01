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
# Pure-Kernel `W_sigma` Verification Part 28 for `S10` (states 2527..2592)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P28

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

private def st_2527 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 7)
private def h2 : HereWit := (HS (SW 3646 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F] h2 = true := rfl
private def h4_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T]] [T] []),(SF [1] [] [T,F,F,T] [T,F,F]),(SF [2] [] [T,F,F,T] [T,F,F])] 7)
private def d5_tl : List DesubTree := [(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d5_tl_ok : checkDesubChildren certSigmaS10Tbl h4_st A0 1 T 5 d5_tl = true := rfl
private def d6 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d6_ok : checkDesubTree certSigmaS10Tbl h4_st (A0.setS 1 4) d6 = true := rfl
private def d5_l4 : List DesubTree := d6 :: d5_tl
private theorem d5_l4_ok : checkDesubChildren certSigmaS10Tbl h4_st A0 1 T 4 d5_l4 = true := checkDesubChildren_cons_of d6_ok d5_tl_ok
private def d7 : DesubTree := (DL 3)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl h4_st (A0.setS 1 3) d7 = true := rfl
private def d5_l3 : List DesubTree := d7 :: d5_l4
private theorem d5_l3_ok : checkDesubChildren certSigmaS10Tbl h4_st A0 1 T 3 d5_l3 = true := checkDesubChildren_cons_of d7_ok d5_l4_ok
private def d8 : DesubTree := (DL 3)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl h4_st (A0.setS 1 2) d8 = true := rfl
private def d5_l2 : List DesubTree := d8 :: d5_l3
private theorem d5_l2_ok : checkDesubChildren certSigmaS10Tbl h4_st A0 1 T 2 d5_l2 = true := checkDesubChildren_cons_of d8_ok d5_l3_ok
private def d9 : DesubTree := (DL 8)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl h4_st (A0.setS 1 1) d9 = true := rfl
private def d5_l1 : List DesubTree := d9 :: d5_l2
private theorem d5_l1_ok : checkDesubChildren certSigmaS10Tbl h4_st A0 1 T 1 d5_l1 = true := checkDesubChildren_cons_of d9_ok d5_l2_ok
private def d10_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d10_tl_ok : checkDesubChildren certSigmaS10Tbl h4_st (A0.setS 1 0) 0 F 4 d10_tl = true := rfl
private def d11 : DesubTree := (DG 0 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl h4_st ((A0.setS 1 0).setP 0 3) d11 = true := rfl
private def d10_l3 : List DesubTree := d11 :: d10_tl
private theorem d10_l3_ok : checkDesubChildren certSigmaS10Tbl h4_st (A0.setS 1 0) 0 F 3 d10_l3 = true := checkDesubChildren_cons_of d11_ok d10_tl_ok
private def d12 : DesubTree := (DG 0 0)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl h4_st ((A0.setS 1 0).setP 0 2) d12 = true := rfl
private def d10_l2 : List DesubTree := d12 :: d10_l3
private theorem d10_l2_ok : checkDesubChildren certSigmaS10Tbl h4_st (A0.setS 1 0) 0 F 2 d10_l2 = true := checkDesubChildren_cons_of d12_ok d10_l3_ok
private def d13 : DesubTree := (DG 0 0)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl h4_st ((A0.setS 1 0).setP 0 1) d13 = true := rfl
private def d10_l1 : List DesubTree := d13 :: d10_l2
private theorem d10_l1_ok : checkDesubChildren certSigmaS10Tbl h4_st (A0.setS 1 0) 0 F 1 d10_l1 = true := checkDesubChildren_cons_of d13_ok d10_l2_ok
private def d14 : DesubTree := (DG 0 0)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl h4_st ((A0.setS 1 0).setP 0 0) d14 = true := rfl
private def d10_l0 : List DesubTree := d14 :: d10_l1
private theorem d10_l0_ok : checkDesubChildren certSigmaS10Tbl h4_st (A0.setS 1 0) 0 F 0 d10_l0 = true := checkDesubChildren_cons_of d14_ok d10_l1_ok
private def d10 : DesubTree := BP 0 d10_l0
private theorem d10_ok : checkDesubTree certSigmaS10Tbl h4_st (A0.setS 1 0) d10 = true := checkDesubTree_branchP_of rfl d10_l0_ok
private def d5_l0 : List DesubTree := d10 :: d5_l1
private theorem d5_l0_ok : checkDesubChildren certSigmaS10Tbl h4_st A0 1 T 0 d5_l0 = true := checkDesubChildren_cons_of d10_ok d5_l1_ok
private def d5 : DesubTree := BS 1 d5_l0
private theorem d5_ok : checkDesubTree certSigmaS10Tbl h4_st A0 d5 = true := checkDesubTree_branchS_of rfl d5_l0_ok
private def h4 : HereWit := HD d5
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F] h4 = true := checkHereWit_deadDesub_of (st' := h4_st) rfl d5_ok
private def t15 : ShortTree := PF
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,F] t15 = true := rfl
private def h17 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T] h17 = true := rfl
private def h19 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h19_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F] h19 = true := rfl
private def h21 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h21_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F] h21 = true := rfl
private def t22 : ShortTree := PF
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,F] t22 = true := rfl
private def h24 : HereWit := (HS (SW 2528 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T] h24 = true := rfl
private def h26 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,F] h26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,F] t27 = true := rfl
private def h29_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T])] 7)
private def d30_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d30_tl_ok : checkDesubChildren certSigmaS10Tbl h29_st A0 1 T 1 d30_tl = true := rfl
private def d31_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d31_tl_ok : checkDesubChildren certSigmaS10Tbl h29_st (A0.setS 1 0) 0 F 4 d31_tl = true := rfl
private def d32 : DesubTree := (DG 0 0)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl h29_st ((A0.setS 1 0).setP 0 3) d32 = true := rfl
private def d31_l3 : List DesubTree := d32 :: d31_tl
private theorem d31_l3_ok : checkDesubChildren certSigmaS10Tbl h29_st (A0.setS 1 0) 0 F 3 d31_l3 = true := checkDesubChildren_cons_of d32_ok d31_tl_ok
private def d33 : DesubTree := (DG 0 0)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl h29_st ((A0.setS 1 0).setP 0 2) d33 = true := rfl
private def d31_l2 : List DesubTree := d33 :: d31_l3
private theorem d31_l2_ok : checkDesubChildren certSigmaS10Tbl h29_st (A0.setS 1 0) 0 F 2 d31_l2 = true := checkDesubChildren_cons_of d33_ok d31_l3_ok
private def d34 : DesubTree := (DG 0 0)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl h29_st ((A0.setS 1 0).setP 0 1) d34 = true := rfl
private def d31_l1 : List DesubTree := d34 :: d31_l2
private theorem d31_l1_ok : checkDesubChildren certSigmaS10Tbl h29_st (A0.setS 1 0) 0 F 1 d31_l1 = true := checkDesubChildren_cons_of d34_ok d31_l2_ok
private def d35 : DesubTree := (DG 0 0)
private theorem d35_ok : checkDesubTree certSigmaS10Tbl h29_st ((A0.setS 1 0).setP 0 0) d35 = true := rfl
private def d31_l0 : List DesubTree := d35 :: d31_l1
private theorem d31_l0_ok : checkDesubChildren certSigmaS10Tbl h29_st (A0.setS 1 0) 0 F 0 d31_l0 = true := checkDesubChildren_cons_of d35_ok d31_l1_ok
private def d31 : DesubTree := BP 0 d31_l0
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h29_st (A0.setS 1 0) d31 = true := checkDesubTree_branchP_of rfl d31_l0_ok
private def d30_l0 : List DesubTree := d31 :: d30_tl
private theorem d30_l0_ok : checkDesubChildren certSigmaS10Tbl h29_st A0 1 T 0 d30_l0 = true := checkDesubChildren_cons_of d31_ok d30_tl_ok
private def d30 : DesubTree := BS 1 d30_l0
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h29_st A0 d30 = true := checkDesubTree_branchS_of rfl d30_l0_ok
private def h29 : HereWit := HD d30
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,F,T] h29 = true := checkHereWit_deadDesub_of (st' := h29_st) rfl d30_ok
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,F] t36 = true := rfl
private def h38 : HereWit := (DF 2)
private theorem h38_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,F,T,T] h38 = true := rfl
private def h40 : HereWit := (DF 2)
private theorem h40_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,F,T,T,F] h40 = true := rfl
private def h42 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,F,T,T,F,F] h42 = true := rfl
private def t43 : ShortTree := PF
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,T,F,F,F] t43 = true := rfl
private def t44 : ShortTree := (SL (HS (SW 2529 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,T,F,F,T] t44 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,T,F,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t45 : ShortTree := PF
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,T,F,T] t45 = true := rfl
private def t39 : ShortTree := SN (some h40) t41 t45
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,T,F] t39 = true := checkShortTree_node_of h40_ok t41_ok t45_ok
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,T,T] t46 = true := rfl
private def t37 : ShortTree := SN (some h38) t39 t46
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T,T] t37 = true := checkShortTree_node_of h38_ok t39_ok t46_ok
private def t28 : ShortTree := SN (some h29) t36 t37
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F,T] t28 = true := checkShortTree_node_of h29_ok t36_ok t37_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def h48 : HereWit := (DF 2)
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,T] h48 = true := rfl
private def h50 : HereWit := (DF 2)
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,T,F] h50 = true := rfl
private def h52_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F])] 7)
private def d53_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d53_tl_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 1 d53_tl = true := rfl
private def d54_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d54_tl_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 0) 0 F 4 d54_tl = true := rfl
private def d55 : DesubTree := (DG 0 0)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 0).setP 0 3) d55 = true := rfl
private def d54_l3 : List DesubTree := d55 :: d54_tl
private theorem d54_l3_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 0) 0 F 3 d54_l3 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d56 : DesubTree := (DG 0 0)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 0).setP 0 2) d56 = true := rfl
private def d54_l2 : List DesubTree := d56 :: d54_l3
private theorem d54_l2_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 0) 0 F 2 d54_l2 = true := checkDesubChildren_cons_of d56_ok d54_l3_ok
private def d57 : DesubTree := (DG 0 0)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 0).setP 0 1) d57 = true := rfl
private def d54_l1 : List DesubTree := d57 :: d54_l2
private theorem d54_l1_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 0) 0 F 1 d54_l1 = true := checkDesubChildren_cons_of d57_ok d54_l2_ok
private def d58 : DesubTree := (DG 0 0)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 0).setP 0 0) d58 = true := rfl
private def d54_l0 : List DesubTree := d58 :: d54_l1
private theorem d54_l0_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 0) 0 F 0 d54_l0 = true := checkDesubChildren_cons_of d58_ok d54_l1_ok
private def d54 : DesubTree := BP 0 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 0) d54 = true := checkDesubTree_branchP_of rfl d54_l0_ok
private def d53_l0 : List DesubTree := d54 :: d53_tl
private theorem d53_l0_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 0 d53_l0 = true := checkDesubChildren_cons_of d54_ok d53_tl_ok
private def d53 : DesubTree := BS 1 d53_l0
private theorem d53_ok : checkDesubTree certSigmaS10Tbl h52_st A0 d53 = true := checkDesubTree_branchS_of rfl d53_l0_ok
private def h52 : HereWit := HD d53
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,T,F,F] h52 = true := checkHereWit_deadDesub_of (st' := h52_st) rfl d53_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,F,F] t59 = true := rfl
private def h61 : HereWit := (DF 2)
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,T,F,F,T] h61 = true := rfl
private def h63 : HereWit := (DF 2)
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,F,T,T,F,F,T,F] h63 = true := rfl
private def t64 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)])))
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t64 = true := rfl
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t65 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t65
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,F,T,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t65_ok
private def t66 : ShortTree := PF
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,F,T,T] t66 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t66
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,F,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t66_ok
private def t51 : ShortTree := SN (some h52) t59 t60
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,F] t51 = true := checkShortTree_node_of h52_ok t59_ok t60_ok
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F,T] t67 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t67
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t67_ok
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T,T] t68 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t68
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T,T] t47 = true := checkShortTree_node_of h48_ok t49_ok t68_ok
private def t23 : ShortTree := SN (some h24) t25 t47
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F,T] t23 = true := checkShortTree_node_of h24_ok t25_ok t47_ok
private def t20 : ShortTree := SN (some h21) t22 t23
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,F] t20 = true := checkShortTree_node_of h21_ok t22_ok t23_ok
private def h70 : HereWit := (HS (SW 2530 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,T] h70 = true := rfl
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,F] t71 = true := rfl
private def h73 : HereWit := (DF 2)
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,T,T] h73 = true := rfl
private def h75 : HereWit := (DF 2)
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,T,T,F] h75 = true := rfl
private def h77_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F])] 7)
private def d78_tl : List DesubTree := [(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d78_tl_ok : checkDesubChildren certSigmaS10Tbl h77_st A0 1 T 5 d78_tl = true := rfl
private def d79 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d79_ok : checkDesubTree certSigmaS10Tbl h77_st (A0.setS 1 4) d79 = true := rfl
private def d78_l4 : List DesubTree := d79 :: d78_tl
private theorem d78_l4_ok : checkDesubChildren certSigmaS10Tbl h77_st A0 1 T 4 d78_l4 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d80 : DesubTree := (DL 3)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl h77_st (A0.setS 1 3) d80 = true := rfl
private def d78_l3 : List DesubTree := d80 :: d78_l4
private theorem d78_l3_ok : checkDesubChildren certSigmaS10Tbl h77_st A0 1 T 3 d78_l3 = true := checkDesubChildren_cons_of d80_ok d78_l4_ok
private def d81 : DesubTree := (DL 3)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl h77_st (A0.setS 1 2) d81 = true := rfl
private def d78_l2 : List DesubTree := d81 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS10Tbl h77_st A0 1 T 2 d78_l2 = true := checkDesubChildren_cons_of d81_ok d78_l3_ok
private def d82 : DesubTree := (DL 8)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl h77_st (A0.setS 1 1) d82 = true := rfl
private def d78_l1 : List DesubTree := d82 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS10Tbl h77_st A0 1 T 1 d78_l1 = true := checkDesubChildren_cons_of d82_ok d78_l2_ok
private def d83 : DesubTree := (DL 8)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl h77_st (A0.setS 1 0) d83 = true := rfl
private def d78_l0 : List DesubTree := d83 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS10Tbl h77_st A0 1 T 0 d78_l0 = true := checkDesubChildren_cons_of d83_ok d78_l1_ok
private def d78 : DesubTree := BS 1 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS10Tbl h77_st A0 d78 = true := checkDesubTree_branchS_of rfl d78_l0_ok
private def h77 : HereWit := HD d78
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,T,T,F,F] h77 = true := checkHereWit_deadDesub_of (st' := h77_st) rfl d78_ok
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,F,F] t84 = true := rfl
private def h86 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,T,T,F,F,T] h86 = true := rfl
private def h88 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,F,T,T,F,F,T,F] h88 = true := rfl
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,F,T,F,F] t89 = true := rfl
private def t90 : ShortTree := (SN (some (HS (SW 2531 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF (SL (DF 2)))
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,F,T,F,T] t90 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,F,T,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def t91 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2532 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF) PF)
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,F,T,T] t91 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t91
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,F,T] t85 = true := checkShortTree_node_of h86_ok t87_ok t91_ok
private def t76 : ShortTree := SN (some h77) t84 t85
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,F] t76 = true := checkShortTree_node_of h77_ok t84_ok t85_ok
private def t92 : ShortTree := PF
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F,T] t92 = true := rfl
private def t74 : ShortTree := SN (some h75) t76 t92
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t92_ok
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T,T] t93 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t93
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T,T] t72 = true := checkShortTree_node_of h73_ok t74_ok t93_ok
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F,T] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t18 : ShortTree := SN (some h19) t20 t69
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t69_ok
private def h95 : HereWit := (DF 2)
private theorem h95_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T] h95 = true := rfl
private def h97 : HereWit := (DF 2)
private theorem h97_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T,F] h97 = true := rfl
private def h99 : HereWit := (HS (SW 2533 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h99_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T,F,F] h99 = true := rfl
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,F] t100 = true := rfl
private def h102 : HereWit := (DF 2)
private theorem h102_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T,F,F,T] h102 = true := rfl
private def h104 : HereWit := (DF 2)
private theorem h104_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T,F,F,T,F] h104 = true := rfl
private def h106_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F])] 7)
private def d107_tl : List DesubTree := [(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d107_tl_ok : checkDesubChildren certSigmaS10Tbl h106_st A0 1 T 5 d107_tl = true := rfl
private def d108 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d108_ok : checkDesubTree certSigmaS10Tbl h106_st (A0.setS 1 4) d108 = true := rfl
private def d107_l4 : List DesubTree := d108 :: d107_tl
private theorem d107_l4_ok : checkDesubChildren certSigmaS10Tbl h106_st A0 1 T 4 d107_l4 = true := checkDesubChildren_cons_of d108_ok d107_tl_ok
private def d109 : DesubTree := (DL 3)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl h106_st (A0.setS 1 3) d109 = true := rfl
private def d107_l3 : List DesubTree := d109 :: d107_l4
private theorem d107_l3_ok : checkDesubChildren certSigmaS10Tbl h106_st A0 1 T 3 d107_l3 = true := checkDesubChildren_cons_of d109_ok d107_l4_ok
private def d110 : DesubTree := (DL 3)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl h106_st (A0.setS 1 2) d110 = true := rfl
private def d107_l2 : List DesubTree := d110 :: d107_l3
private theorem d107_l2_ok : checkDesubChildren certSigmaS10Tbl h106_st A0 1 T 2 d107_l2 = true := checkDesubChildren_cons_of d110_ok d107_l3_ok
private def d111 : DesubTree := (DL 8)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl h106_st (A0.setS 1 1) d111 = true := rfl
private def d107_l1 : List DesubTree := d111 :: d107_l2
private theorem d107_l1_ok : checkDesubChildren certSigmaS10Tbl h106_st A0 1 T 1 d107_l1 = true := checkDesubChildren_cons_of d111_ok d107_l2_ok
private def d112 : DesubTree := (DL 8)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl h106_st (A0.setS 1 0) d112 = true := rfl
private def d107_l0 : List DesubTree := d112 :: d107_l1
private theorem d107_l0_ok : checkDesubChildren certSigmaS10Tbl h106_st A0 1 T 0 d107_l0 = true := checkDesubChildren_cons_of d112_ok d107_l1_ok
private def d107 : DesubTree := BS 1 d107_l0
private theorem d107_ok : checkDesubTree certSigmaS10Tbl h106_st A0 d107 = true := checkDesubTree_branchS_of rfl d107_l0_ok
private def h106 : HereWit := HD d107
private theorem h106_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T,F,F,T,F,F] h106 = true := checkHereWit_deadDesub_of (st' := h106_st) rfl d107_ok
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,F,F] t113 = true := rfl
private def h115 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T,F,F,T,F,F,T] h115 = true := rfl
private def h117 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h117_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,F,T,T,F,F,T,F,F,T,F] h117 = true := rfl
private def t118 : ShortTree := PF
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,F,T,F,F] t118 = true := rfl
private def t119 : ShortTree := (SL (HS (SW 2534 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,F,T,F,T] t119 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t119
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,F,T,F] t116 = true := checkShortTree_node_of h117_ok t118_ok t119_ok
private def t120 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,F,T,T] t120 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t120
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,F,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t120_ok
private def t105 : ShortTree := SN (some h106) t113 t114
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,F] t105 = true := checkShortTree_node_of h106_ok t113_ok t114_ok
private def t121 : ShortTree := PF
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F,T] t121 = true := rfl
private def t103 : ShortTree := SN (some h104) t105 t121
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,F] t103 = true := checkShortTree_node_of h104_ok t105_ok t121_ok
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T,T] t122 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t122
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F,T] t101 = true := checkShortTree_node_of h102_ok t103_ok t122_ok
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,F] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def t123 : ShortTree := PF
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F,T] t123 = true := rfl
private def t96 : ShortTree := SN (some h97) t98 t123
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,F] t96 = true := checkShortTree_node_of h97_ok t98_ok t123_ok
private def t124 : ShortTree := PF
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T,T] t124 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t124
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T,T] t94 = true := checkShortTree_node_of h95_ok t96_ok t124_ok
private def t16 : ShortTree := SN (some h17) t18 t94
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F,T] t16 = true := checkShortTree_node_of h17_ok t18_ok t94_ok
private def t3 : ShortTree := SN (some h4) t15 t16
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,F] t3 = true := checkShortTree_node_of h4_ok t15_ok t16_ok
private def h126_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T]] [T] []),(SF [1] [] [T,F,T,T] [T,F,T]),(SF [2] [] [T,F,T,T] [T,F,T])] 7)
private def d127_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d127_tl_ok : checkDesubChildren certSigmaS10Tbl h126_st A0 1 T 1 d127_tl = true := rfl
private def d128_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d128_tl_ok : checkDesubChildren certSigmaS10Tbl h126_st (A0.setS 1 0) 0 F 4 d128_tl = true := rfl
private def d129 : DesubTree := (DG 0 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl h126_st ((A0.setS 1 0).setP 0 3) d129 = true := rfl
private def d128_l3 : List DesubTree := d129 :: d128_tl
private theorem d128_l3_ok : checkDesubChildren certSigmaS10Tbl h126_st (A0.setS 1 0) 0 F 3 d128_l3 = true := checkDesubChildren_cons_of d129_ok d128_tl_ok
private def d130 : DesubTree := (DG 0 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl h126_st ((A0.setS 1 0).setP 0 2) d130 = true := rfl
private def d128_l2 : List DesubTree := d130 :: d128_l3
private theorem d128_l2_ok : checkDesubChildren certSigmaS10Tbl h126_st (A0.setS 1 0) 0 F 2 d128_l2 = true := checkDesubChildren_cons_of d130_ok d128_l3_ok
private def d131 : DesubTree := (DG 0 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl h126_st ((A0.setS 1 0).setP 0 1) d131 = true := rfl
private def d128_l1 : List DesubTree := d131 :: d128_l2
private theorem d128_l1_ok : checkDesubChildren certSigmaS10Tbl h126_st (A0.setS 1 0) 0 F 1 d128_l1 = true := checkDesubChildren_cons_of d131_ok d128_l2_ok
private def d132 : DesubTree := (DG 0 0)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl h126_st ((A0.setS 1 0).setP 0 0) d132 = true := rfl
private def d128_l0 : List DesubTree := d132 :: d128_l1
private theorem d128_l0_ok : checkDesubChildren certSigmaS10Tbl h126_st (A0.setS 1 0) 0 F 0 d128_l0 = true := checkDesubChildren_cons_of d132_ok d128_l1_ok
private def d128 : DesubTree := BP 0 d128_l0
private theorem d128_ok : checkDesubTree certSigmaS10Tbl h126_st (A0.setS 1 0) d128 = true := checkDesubTree_branchP_of rfl d128_l0_ok
private def d127_l0 : List DesubTree := d128 :: d127_tl
private theorem d127_l0_ok : checkDesubChildren certSigmaS10Tbl h126_st A0 1 T 0 d127_l0 = true := checkDesubChildren_cons_of d128_ok d127_tl_ok
private def d127 : DesubTree := BS 1 d127_l0
private theorem d127_ok : checkDesubTree certSigmaS10Tbl h126_st A0 d127 = true := checkDesubTree_branchS_of rfl d127_l0_ok
private def h126 : HereWit := HD d127
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T] h126 = true := checkHereWit_deadDesub_of (st' := h126_st) rfl d127_ok
private def t133 : ShortTree := (PL 2 1)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,F] t133 = true := rfl
private def h135 : HereWit := (DF 2)
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T] h135 = true := rfl
private def h137 : HereWit := (DF 2)
private theorem h137_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F] h137 = true := rfl
private def h139 : HereWit := (HS (SW 2535 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F] h139 = true := rfl
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,F] t140 = true := rfl
private def h142 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T] h142 = true := rfl
private def h144 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h144_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,F] h144 = true := rfl
private def t145 : ShortTree := (PL 2 1)
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,F] t145 = true := rfl
private def h147_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T])] 7)
private def d148_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d148_tl_ok : checkDesubChildren certSigmaS10Tbl h147_st A0 1 T 1 d148_tl = true := rfl
private def d149_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d149_tl_ok : checkDesubChildren certSigmaS10Tbl h147_st (A0.setS 1 0) 0 F 4 d149_tl = true := rfl
private def d150 : DesubTree := (DG 0 0)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl h147_st ((A0.setS 1 0).setP 0 3) d150 = true := rfl
private def d149_l3 : List DesubTree := d150 :: d149_tl
private theorem d149_l3_ok : checkDesubChildren certSigmaS10Tbl h147_st (A0.setS 1 0) 0 F 3 d149_l3 = true := checkDesubChildren_cons_of d150_ok d149_tl_ok
private def d151 : DesubTree := (DG 0 0)
private theorem d151_ok : checkDesubTree certSigmaS10Tbl h147_st ((A0.setS 1 0).setP 0 2) d151 = true := rfl
private def d149_l2 : List DesubTree := d151 :: d149_l3
private theorem d149_l2_ok : checkDesubChildren certSigmaS10Tbl h147_st (A0.setS 1 0) 0 F 2 d149_l2 = true := checkDesubChildren_cons_of d151_ok d149_l3_ok
private def d152 : DesubTree := (DG 0 0)
private theorem d152_ok : checkDesubTree certSigmaS10Tbl h147_st ((A0.setS 1 0).setP 0 1) d152 = true := rfl
private def d149_l1 : List DesubTree := d152 :: d149_l2
private theorem d149_l1_ok : checkDesubChildren certSigmaS10Tbl h147_st (A0.setS 1 0) 0 F 1 d149_l1 = true := checkDesubChildren_cons_of d152_ok d149_l2_ok
private def d153 : DesubTree := (DG 0 0)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl h147_st ((A0.setS 1 0).setP 0 0) d153 = true := rfl
private def d149_l0 : List DesubTree := d153 :: d149_l1
private theorem d149_l0_ok : checkDesubChildren certSigmaS10Tbl h147_st (A0.setS 1 0) 0 F 0 d149_l0 = true := checkDesubChildren_cons_of d153_ok d149_l1_ok
private def d149 : DesubTree := BP 0 d149_l0
private theorem d149_ok : checkDesubTree certSigmaS10Tbl h147_st (A0.setS 1 0) d149 = true := checkDesubTree_branchP_of rfl d149_l0_ok
private def d148_l0 : List DesubTree := d149 :: d148_tl
private theorem d148_l0_ok : checkDesubChildren certSigmaS10Tbl h147_st A0 1 T 0 d148_l0 = true := checkDesubChildren_cons_of d149_ok d148_tl_ok
private def d148 : DesubTree := BS 1 d148_l0
private theorem d148_ok : checkDesubTree certSigmaS10Tbl h147_st A0 d148 = true := checkDesubTree_branchS_of rfl d148_l0_ok
private def h147 : HereWit := HD d148
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,F,T] h147 = true := checkHereWit_deadDesub_of (st' := h147_st) rfl d148_ok
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,F] t154 = true := rfl
private def h156 : HereWit := (DF 2)
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,F,T,T] h156 = true := rfl
private def h158 : HereWit := (DF 2)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,F,T,T,F] h158 = true := rfl
private def h160 : HereWit := (HS (SW 2536 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,F,T,T,F,F] h160 = true := rfl
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,T,F,F,F] t161 = true := rfl
private def t162 : ShortTree := (SL (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)])))
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,T,F,F,T] t162 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,T,F,F] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,T,F,T] t163 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t163
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,T,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t163_ok
private def t164 : ShortTree := PF
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,T,T] t164 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t164
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T,T] t155 = true := checkShortTree_node_of h156_ok t157_ok t164_ok
private def t146 : ShortTree := SN (some h147) t154 t155
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F,T] t146 = true := checkShortTree_node_of h147_ok t154_ok t155_ok
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,F] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def h166 : HereWit := (DF 2)
private theorem h166_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,T] h166 = true := rfl
private def h168 : HereWit := (DF 2)
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,T,F] h168 = true := rfl
private def h170_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F])] 7)
private def d171_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d171_tl_ok : checkDesubChildren certSigmaS10Tbl h170_st A0 1 T 1 d171_tl = true := rfl
private def d172_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d172_tl_ok : checkDesubChildren certSigmaS10Tbl h170_st (A0.setS 1 0) 0 F 4 d172_tl = true := rfl
private def d173 : DesubTree := (DG 0 0)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl h170_st ((A0.setS 1 0).setP 0 3) d173 = true := rfl
private def d172_l3 : List DesubTree := d173 :: d172_tl
private theorem d172_l3_ok : checkDesubChildren certSigmaS10Tbl h170_st (A0.setS 1 0) 0 F 3 d172_l3 = true := checkDesubChildren_cons_of d173_ok d172_tl_ok
private def d174 : DesubTree := (DG 0 0)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl h170_st ((A0.setS 1 0).setP 0 2) d174 = true := rfl
private def d172_l2 : List DesubTree := d174 :: d172_l3
private theorem d172_l2_ok : checkDesubChildren certSigmaS10Tbl h170_st (A0.setS 1 0) 0 F 2 d172_l2 = true := checkDesubChildren_cons_of d174_ok d172_l3_ok
private def d175 : DesubTree := (DG 0 0)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl h170_st ((A0.setS 1 0).setP 0 1) d175 = true := rfl
private def d172_l1 : List DesubTree := d175 :: d172_l2
private theorem d172_l1_ok : checkDesubChildren certSigmaS10Tbl h170_st (A0.setS 1 0) 0 F 1 d172_l1 = true := checkDesubChildren_cons_of d175_ok d172_l2_ok
private def d176 : DesubTree := (DG 0 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl h170_st ((A0.setS 1 0).setP 0 0) d176 = true := rfl
private def d172_l0 : List DesubTree := d176 :: d172_l1
private theorem d172_l0_ok : checkDesubChildren certSigmaS10Tbl h170_st (A0.setS 1 0) 0 F 0 d172_l0 = true := checkDesubChildren_cons_of d176_ok d172_l1_ok
private def d172 : DesubTree := BP 0 d172_l0
private theorem d172_ok : checkDesubTree certSigmaS10Tbl h170_st (A0.setS 1 0) d172 = true := checkDesubTree_branchP_of rfl d172_l0_ok
private def d171_l0 : List DesubTree := d172 :: d171_tl
private theorem d171_l0_ok : checkDesubChildren certSigmaS10Tbl h170_st A0 1 T 0 d171_l0 = true := checkDesubChildren_cons_of d172_ok d171_tl_ok
private def d171 : DesubTree := BS 1 d171_l0
private theorem d171_ok : checkDesubTree certSigmaS10Tbl h170_st A0 d171 = true := checkDesubTree_branchS_of rfl d171_l0_ok
private def h170 : HereWit := HD d171
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_2527 3 [F,T,T,F,F,T,T,F,F] h170 = true := checkHereWit_deadDesub_of (st' := h170_st) rfl d171_ok
private def t177 : ShortTree := PF
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,T,F,F,F] t177 = true := rfl
private def t178 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2537 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF) PF)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,T,F,F,T] t178 = true := rfl
private def t169 : ShortTree := SN (some h170) t177 t178
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,T,F,F] t169 = true := checkShortTree_node_of h170_ok t177_ok t178_ok
private def t179 : ShortTree := PF
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,T,F,T] t179 = true := rfl
private def t167 : ShortTree := SN (some h168) t169 t179
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,T,F] t167 = true := checkShortTree_node_of h168_ok t169_ok t179_ok
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,T,T] t180 = true := rfl
private def t165 : ShortTree := SN (some h166) t167 t180
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T,T] t165 = true := checkShortTree_node_of h166_ok t167_ok t180_ok
private def t141 : ShortTree := SN (some h142) t143 t165
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F,T] t141 = true := checkShortTree_node_of h142_ok t143_ok t165_ok
private def t138 : ShortTree := SN (some h139) t140 t141
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,F] t138 = true := checkShortTree_node_of h139_ok t140_ok t141_ok
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F,T] t181 = true := rfl
private def t136 : ShortTree := SN (some h137) t138 t181
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,F] t136 = true := checkShortTree_node_of h137_ok t138_ok t181_ok
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T,T] t182 = true := rfl
private def t134 : ShortTree := SN (some h135) t136 t182
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T,T] t134 = true := checkShortTree_node_of h135_ok t136_ok t182_ok
private def t125 : ShortTree := SN (some h126) t133 t134
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F,T] t125 = true := checkShortTree_node_of h126_ok t133_ok t134_ok
private def t1 : ShortTree := SN (some h2) t3 t125
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t125_ok
private def h184 : HereWit := (DF 2)
private theorem h184_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T] h184 = true := rfl
private def h186 : HereWit := (DF 2)
private theorem h186_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F] h186 = true := rfl
private def h188_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T]] [T] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F]),(SF [2] [] [T,T,F,F,T] [T,T,F,F])] 7)
private def d189_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS10Tbl h188_st A0 1 F 3 d189_tl = true := rfl
private def d190_tl : List DesubTree := [(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d190_tl_ok : checkDesubChildren certSigmaS10Tbl h188_st (A0.setP 1 2) 0 T 5 d190_tl = true := rfl
private def d191 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d191_ok : checkDesubTree certSigmaS10Tbl h188_st ((A0.setP 1 2).setS 0 4) d191 = true := rfl
private def d190_l4 : List DesubTree := d191 :: d190_tl
private theorem d190_l4_ok : checkDesubChildren certSigmaS10Tbl h188_st (A0.setP 1 2) 0 T 4 d190_l4 = true := checkDesubChildren_cons_of d191_ok d190_tl_ok
private def d192 : DesubTree := (DL 0)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl h188_st ((A0.setP 1 2).setS 0 3) d192 = true := rfl
private def d190_l3 : List DesubTree := d192 :: d190_l4
private theorem d190_l3_ok : checkDesubChildren certSigmaS10Tbl h188_st (A0.setP 1 2) 0 T 3 d190_l3 = true := checkDesubChildren_cons_of d192_ok d190_l4_ok
private def d193 : DesubTree := (DL 0)
private theorem d193_ok : checkDesubTree certSigmaS10Tbl h188_st ((A0.setP 1 2).setS 0 2) d193 = true := rfl
private def d190_l2 : List DesubTree := d193 :: d190_l3
private theorem d190_l2_ok : checkDesubChildren certSigmaS10Tbl h188_st (A0.setP 1 2) 0 T 2 d190_l2 = true := checkDesubChildren_cons_of d193_ok d190_l3_ok
private def d194 : DesubTree := (DG 0 1)
private theorem d194_ok : checkDesubTree certSigmaS10Tbl h188_st ((A0.setP 1 2).setS 0 1) d194 = true := rfl
private def d190_l1 : List DesubTree := d194 :: d190_l2
private theorem d190_l1_ok : checkDesubChildren certSigmaS10Tbl h188_st (A0.setP 1 2) 0 T 1 d190_l1 = true := checkDesubChildren_cons_of d194_ok d190_l2_ok
private def d195 : DesubTree := (DG 0 1)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl h188_st ((A0.setP 1 2).setS 0 0) d195 = true := rfl
private def d190_l0 : List DesubTree := d195 :: d190_l1
private theorem d190_l0_ok : checkDesubChildren certSigmaS10Tbl h188_st (A0.setP 1 2) 0 T 0 d190_l0 = true := checkDesubChildren_cons_of d195_ok d190_l1_ok
private def d190 : DesubTree := BS 0 d190_l0
private theorem d190_ok : checkDesubTree certSigmaS10Tbl h188_st (A0.setP 1 2) d190 = true := checkDesubTree_branchS_of rfl d190_l0_ok
private def d189_l2 : List DesubTree := d190 :: d189_tl
private theorem d189_l2_ok : checkDesubChildren certSigmaS10Tbl h188_st A0 1 F 2 d189_l2 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d196 : DesubTree := (DR 8)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl h188_st (A0.setP 1 1) d196 = true := rfl
private def d189_l1 : List DesubTree := d196 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS10Tbl h188_st A0 1 F 1 d189_l1 = true := checkDesubChildren_cons_of d196_ok d189_l2_ok
private def d197 : DesubTree := (DR 8)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl h188_st (A0.setP 1 0) d197 = true := rfl
private def d189_l0 : List DesubTree := d197 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS10Tbl h188_st A0 1 F 0 d189_l0 = true := checkDesubChildren_cons_of d197_ok d189_l1_ok
private def d189 : DesubTree := BP 1 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS10Tbl h188_st A0 d189 = true := checkDesubTree_branchP_of rfl d189_l0_ok
private def h188 : HereWit := HD d189
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F] h188 = true := checkHereWit_deadDesub_of (st' := h188_st) rfl d189_ok
private def t198 : ShortTree := PF
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,F] t198 = true := rfl
private def h200 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h200_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T] h200 = true := rfl
private def h202 : HereWit := (HS (SW 2538 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h202_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F] h202 = true := rfl
private def h204 : HereWit := (HS (SW 2539 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,F] h204 = true := rfl
private def t205 : ShortTree := PF
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,F] t205 = true := rfl
private def h207 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h207_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,F,T] h207 = true := rfl
private def h209 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h209_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,F,T,F] h209 = true := rfl
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,F,F] t210 = true := rfl
private def h212_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T])] 7)
private def d213_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d213_tl_ok : checkDesubChildren certSigmaS10Tbl h212_st A0 1 T 1 d213_tl = true := rfl
private def d214_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d214_tl_ok : checkDesubChildren certSigmaS10Tbl h212_st (A0.setS 1 0) 0 F 4 d214_tl = true := rfl
private def d215 : DesubTree := (DG 0 0)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl h212_st ((A0.setS 1 0).setP 0 3) d215 = true := rfl
private def d214_l3 : List DesubTree := d215 :: d214_tl
private theorem d214_l3_ok : checkDesubChildren certSigmaS10Tbl h212_st (A0.setS 1 0) 0 F 3 d214_l3 = true := checkDesubChildren_cons_of d215_ok d214_tl_ok
private def d216 : DesubTree := (DG 0 0)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl h212_st ((A0.setS 1 0).setP 0 2) d216 = true := rfl
private def d214_l2 : List DesubTree := d216 :: d214_l3
private theorem d214_l2_ok : checkDesubChildren certSigmaS10Tbl h212_st (A0.setS 1 0) 0 F 2 d214_l2 = true := checkDesubChildren_cons_of d216_ok d214_l3_ok
private def d217 : DesubTree := (DG 0 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl h212_st ((A0.setS 1 0).setP 0 1) d217 = true := rfl
private def d214_l1 : List DesubTree := d217 :: d214_l2
private theorem d214_l1_ok : checkDesubChildren certSigmaS10Tbl h212_st (A0.setS 1 0) 0 F 1 d214_l1 = true := checkDesubChildren_cons_of d217_ok d214_l2_ok
private def d218 : DesubTree := (DG 0 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl h212_st ((A0.setS 1 0).setP 0 0) d218 = true := rfl
private def d214_l0 : List DesubTree := d218 :: d214_l1
private theorem d214_l0_ok : checkDesubChildren certSigmaS10Tbl h212_st (A0.setS 1 0) 0 F 0 d214_l0 = true := checkDesubChildren_cons_of d218_ok d214_l1_ok
private def d214 : DesubTree := BP 0 d214_l0
private theorem d214_ok : checkDesubTree certSigmaS10Tbl h212_st (A0.setS 1 0) d214 = true := checkDesubTree_branchP_of rfl d214_l0_ok
private def d213_l0 : List DesubTree := d214 :: d213_tl
private theorem d213_l0_ok : checkDesubChildren certSigmaS10Tbl h212_st A0 1 T 0 d213_l0 = true := checkDesubChildren_cons_of d214_ok d213_tl_ok
private def d213 : DesubTree := BS 1 d213_l0
private theorem d213_ok : checkDesubTree certSigmaS10Tbl h212_st A0 d213 = true := checkDesubTree_branchS_of rfl d213_l0_ok
private def h212 : HereWit := HD d213
private theorem h212_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,F,T,F,T] h212 = true := checkHereWit_deadDesub_of (st' := h212_st) rfl d213_ok
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,F,T,F] t219 = true := rfl
private def t220 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2540 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF) PF)
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,F,T,T] t220 = true := rfl
private def t211 : ShortTree := SN (some h212) t219 t220
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,F,T] t211 = true := checkShortTree_node_of h212_ok t219_ok t220_ok
private def t208 : ShortTree := SN (some h209) t210 t211
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,F] t208 = true := checkShortTree_node_of h209_ok t210_ok t211_ok
private def h222 : HereWit := (DF 2)
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,F,T,T] h222 = true := rfl
private def h224 : HereWit := (DF 2)
private theorem h224_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,F,T,T,F] h224 = true := rfl
private def h226_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F])] 7)
private def d227_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d227_tl_ok : checkDesubChildren certSigmaS10Tbl h226_st A0 1 T 1 d227_tl = true := rfl
private def d228_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d228_tl_ok : checkDesubChildren certSigmaS10Tbl h226_st (A0.setS 1 0) 0 F 4 d228_tl = true := rfl
private def d229 : DesubTree := (DG 0 0)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl h226_st ((A0.setS 1 0).setP 0 3) d229 = true := rfl
private def d228_l3 : List DesubTree := d229 :: d228_tl
private theorem d228_l3_ok : checkDesubChildren certSigmaS10Tbl h226_st (A0.setS 1 0) 0 F 3 d228_l3 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d230 : DesubTree := (DG 0 0)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl h226_st ((A0.setS 1 0).setP 0 2) d230 = true := rfl
private def d228_l2 : List DesubTree := d230 :: d228_l3
private theorem d228_l2_ok : checkDesubChildren certSigmaS10Tbl h226_st (A0.setS 1 0) 0 F 2 d228_l2 = true := checkDesubChildren_cons_of d230_ok d228_l3_ok
private def d231 : DesubTree := (DG 0 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl h226_st ((A0.setS 1 0).setP 0 1) d231 = true := rfl
private def d228_l1 : List DesubTree := d231 :: d228_l2
private theorem d228_l1_ok : checkDesubChildren certSigmaS10Tbl h226_st (A0.setS 1 0) 0 F 1 d228_l1 = true := checkDesubChildren_cons_of d231_ok d228_l2_ok
private def d232 : DesubTree := (DG 0 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl h226_st ((A0.setS 1 0).setP 0 0) d232 = true := rfl
private def d228_l0 : List DesubTree := d232 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS10Tbl h226_st (A0.setS 1 0) 0 F 0 d228_l0 = true := checkDesubChildren_cons_of d232_ok d228_l1_ok
private def d228 : DesubTree := BP 0 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS10Tbl h226_st (A0.setS 1 0) d228 = true := checkDesubTree_branchP_of rfl d228_l0_ok
private def d227_l0 : List DesubTree := d228 :: d227_tl
private theorem d227_l0_ok : checkDesubChildren certSigmaS10Tbl h226_st A0 1 T 0 d227_l0 = true := checkDesubChildren_cons_of d228_ok d227_tl_ok
private def d227 : DesubTree := BS 1 d227_l0
private theorem d227_ok : checkDesubTree certSigmaS10Tbl h226_st A0 d227 = true := checkDesubTree_branchS_of rfl d227_l0_ok
private def h226 : HereWit := HD d227
private theorem h226_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,F,T,T,F,F] h226 = true := checkHereWit_deadDesub_of (st' := h226_st) rfl d227_ok
private def t233 : ShortTree := PF
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,T,F,F,F] t233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,T,F,F,T] t234 = true := rfl
private def t225 : ShortTree := SN (some h226) t233 t234
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,T,F,F] t225 = true := checkShortTree_node_of h226_ok t233_ok t234_ok
private def t235 : ShortTree := PF
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,T,F,T] t235 = true := rfl
private def t223 : ShortTree := SN (some h224) t225 t235
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,T,F] t223 = true := checkShortTree_node_of h224_ok t225_ok t235_ok
private def t236 : ShortTree := PF
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,T,T] t236 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t236
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t236_ok
private def t206 : ShortTree := SN (some h207) t208 t221
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F,T] t206 = true := checkShortTree_node_of h207_ok t208_ok t221_ok
private def t203 : ShortTree := SN (some h204) t205 t206
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,F] t203 = true := checkShortTree_node_of h204_ok t205_ok t206_ok
private def h238_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T])] 7)
private def d239_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl h238_st A0 1 T 1 d239_tl = true := rfl
private def d240_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d240_tl_ok : checkDesubChildren certSigmaS10Tbl h238_st (A0.setS 1 0) 0 F 4 d240_tl = true := rfl
private def d241 : DesubTree := (DG 0 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl h238_st ((A0.setS 1 0).setP 0 3) d241 = true := rfl
private def d240_l3 : List DesubTree := d241 :: d240_tl
private theorem d240_l3_ok : checkDesubChildren certSigmaS10Tbl h238_st (A0.setS 1 0) 0 F 3 d240_l3 = true := checkDesubChildren_cons_of d241_ok d240_tl_ok
private def d242 : DesubTree := (DG 0 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl h238_st ((A0.setS 1 0).setP 0 2) d242 = true := rfl
private def d240_l2 : List DesubTree := d242 :: d240_l3
private theorem d240_l2_ok : checkDesubChildren certSigmaS10Tbl h238_st (A0.setS 1 0) 0 F 2 d240_l2 = true := checkDesubChildren_cons_of d242_ok d240_l3_ok
private def d243 : DesubTree := (DG 0 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl h238_st ((A0.setS 1 0).setP 0 1) d243 = true := rfl
private def d240_l1 : List DesubTree := d243 :: d240_l2
private theorem d240_l1_ok : checkDesubChildren certSigmaS10Tbl h238_st (A0.setS 1 0) 0 F 1 d240_l1 = true := checkDesubChildren_cons_of d243_ok d240_l2_ok
private def d244 : DesubTree := (DG 0 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl h238_st ((A0.setS 1 0).setP 0 0) d244 = true := rfl
private def d240_l0 : List DesubTree := d244 :: d240_l1
private theorem d240_l0_ok : checkDesubChildren certSigmaS10Tbl h238_st (A0.setS 1 0) 0 F 0 d240_l0 = true := checkDesubChildren_cons_of d244_ok d240_l1_ok
private def d240 : DesubTree := BP 0 d240_l0
private theorem d240_ok : checkDesubTree certSigmaS10Tbl h238_st (A0.setS 1 0) d240 = true := checkDesubTree_branchP_of rfl d240_l0_ok
private def d239_l0 : List DesubTree := d240 :: d239_tl
private theorem d239_l0_ok : checkDesubChildren certSigmaS10Tbl h238_st A0 1 T 0 d239_l0 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d239 : DesubTree := BS 1 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS10Tbl h238_st A0 d239 = true := checkDesubTree_branchS_of rfl d239_l0_ok
private def h238 : HereWit := HD d239
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,T] h238 = true := checkHereWit_deadDesub_of (st' := h238_st) rfl d239_ok
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,F] t245 = true := rfl
private def h247 : HereWit := (DF 2)
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,T,T] h247 = true := rfl
private def h249 : HereWit := (DF 2)
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,T,T,F] h249 = true := rfl
private def h251 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]))
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,T,T,F,F] h251 = true := rfl
private def t252 : ShortTree := PF
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,F,F,F] t252 = true := rfl
private def h254 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h254_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,F,T,T,F,F,T] h254 = true := rfl
private def t255 : ShortTree := (PL 2 1)
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,F,F,T,F] t255 = true := rfl
private def t256 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,F,F,T,T] t256 = true := rfl
private def t253 : ShortTree := SN (some h254) t255 t256
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,F,F,T] t253 = true := checkShortTree_node_of h254_ok t255_ok t256_ok
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,F,F] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t257 : ShortTree := PF
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,F,T] t257 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t257
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,F] t248 = true := checkShortTree_node_of h249_ok t250_ok t257_ok
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T,T] t258 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t258
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T,T] t246 = true := checkShortTree_node_of h247_ok t248_ok t258_ok
private def t237 : ShortTree := SN (some h238) t245 t246
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F,T] t237 = true := checkShortTree_node_of h238_ok t245_ok t246_ok
private def t201 : ShortTree := SN (some h202) t203 t237
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,F] t201 = true := checkShortTree_node_of h202_ok t203_ok t237_ok
private def h260 : HereWit := (DF 2)
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,T] h260 = true := rfl
private def h262 : HereWit := (DF 2)
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,T,F] h262 = true := rfl
private def h264_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F])] 7)
private def d265_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d265_tl_ok : checkDesubChildren certSigmaS10Tbl h264_st A0 1 T 1 d265_tl = true := rfl
private def d266_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d266_tl_ok : checkDesubChildren certSigmaS10Tbl h264_st (A0.setS 1 0) 0 F 4 d266_tl = true := rfl
private def d267 : DesubTree := (DG 0 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl h264_st ((A0.setS 1 0).setP 0 3) d267 = true := rfl
private def d266_l3 : List DesubTree := d267 :: d266_tl
private theorem d266_l3_ok : checkDesubChildren certSigmaS10Tbl h264_st (A0.setS 1 0) 0 F 3 d266_l3 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d268 : DesubTree := (DG 0 0)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl h264_st ((A0.setS 1 0).setP 0 2) d268 = true := rfl
private def d266_l2 : List DesubTree := d268 :: d266_l3
private theorem d266_l2_ok : checkDesubChildren certSigmaS10Tbl h264_st (A0.setS 1 0) 0 F 2 d266_l2 = true := checkDesubChildren_cons_of d268_ok d266_l3_ok
private def d269 : DesubTree := (DG 0 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl h264_st ((A0.setS 1 0).setP 0 1) d269 = true := rfl
private def d266_l1 : List DesubTree := d269 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS10Tbl h264_st (A0.setS 1 0) 0 F 1 d266_l1 = true := checkDesubChildren_cons_of d269_ok d266_l2_ok
private def d270 : DesubTree := (DG 0 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl h264_st ((A0.setS 1 0).setP 0 0) d270 = true := rfl
private def d266_l0 : List DesubTree := d270 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS10Tbl h264_st (A0.setS 1 0) 0 F 0 d266_l0 = true := checkDesubChildren_cons_of d270_ok d266_l1_ok
private def d266 : DesubTree := BP 0 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS10Tbl h264_st (A0.setS 1 0) d266 = true := checkDesubTree_branchP_of rfl d266_l0_ok
private def d265_l0 : List DesubTree := d266 :: d265_tl
private theorem d265_l0_ok : checkDesubChildren certSigmaS10Tbl h264_st A0 1 T 0 d265_l0 = true := checkDesubChildren_cons_of d266_ok d265_tl_ok
private def d265 : DesubTree := BS 1 d265_l0
private theorem d265_ok : checkDesubTree certSigmaS10Tbl h264_st A0 d265 = true := checkDesubTree_branchS_of rfl d265_l0_ok
private def h264 : HereWit := HD d265
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,T,F,F] h264 = true := checkHereWit_deadDesub_of (st' := h264_st) rfl d265_ok
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,F] t271 = true := rfl
private def h273 : HereWit := (DF 2)
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,T,F,F,T] h273 = true := rfl
private def h275 : HereWit := (DF 2)
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,T,F,F,T,F] h275 = true := rfl
private def h277 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h277_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,T,F,F,T,F,F] h277 = true := rfl
private def t278 : ShortTree := PF
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,F,F,F] t278 = true := rfl
private def h280 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_2527 3 [T,F,F,T,T,F,F,T,F,F,T] h280 = true := rfl
private def t281 : ShortTree := (SL (HS (SW 2541 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t281 = true := rfl
private def t282 : ShortTree := (SL (DF 2))
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t282 = true := rfl
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,F,F,T] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,F,F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t283 : ShortTree := PF
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,F,T] t283 = true := rfl
private def t274 : ShortTree := SN (some h275) t276 t283
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,F] t274 = true := checkShortTree_node_of h275_ok t276_ok t283_ok
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T,T] t284 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t284
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t284_ok
private def t263 : ShortTree := SN (some h264) t271 t272
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,F] t263 = true := checkShortTree_node_of h264_ok t271_ok t272_ok
private def t285 : ShortTree := PF
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F,T] t285 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t285
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,F] t261 = true := checkShortTree_node_of h262_ok t263_ok t285_ok
private def t286 : ShortTree := PF
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T,T] t286 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t286
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t286_ok
private def t199 : ShortTree := SN (some h200) t201 t259
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t259_ok
private def t187 : ShortTree := SN (some h188) t198 t199
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,F] t187 = true := checkShortTree_node_of h188_ok t198_ok t199_ok
private def t287 : ShortTree := (PL 2 1)
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F,T] t287 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t287
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,F] t185 = true := checkShortTree_node_of h186_ok t187_ok t287_ok
private def t288 : ShortTree := (PL 2 1)
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T,T] t288 = true := rfl
private def t183 : ShortTree := SN (some h184) t185 t288
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [T] t183 = true := checkShortTree_node_of h184_ok t185_ok t288_ok
private def t0 : ShortTree := SN none t1 t183
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2527 3 T [] t0 = true := checkShortTree_node_of rfl t1_ok t183_ok
private theorem st_2527_ok : ∃ st mv, certSigmaS10Tbl.get 2527 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2527) (mv := MF 3 T (LS (SW 3119 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 3120 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2528 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 3121 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2529 sl1 = true := rfl

private def st_2530 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T]] [T] [])] 3)
private def h291 : HereWit := (DF 7)
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_2530 2 [F] h291 = true := rfl
private def h293 : HereWit := (DF 7)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_2530 2 [F,F] h293 = true := rfl
private def t294 : ShortTree := PF
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [F,F,F] t294 = true := rfl
private def h296 : HereWit := (DF 7)
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_2530 2 [F,F,T] h296 = true := rfl
private def t297 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3123 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF) PF))) PF) PF)))
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [F,F,T,F] t297 = true := rfl
private def t298 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3124 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3125 0 1 0 0 [0,1,3,2,7,4,5,6])))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [F,F,T,T] t298 = true := rfl
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [F,F,T] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [F,F] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t299 : ShortTree := (PL 7 0)
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [F,T] t299 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t299
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [F] t290 = true := checkShortTree_node_of h291_ok t292_ok t299_ok
private def t300 : ShortTree := (PL 7 0)
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [T] t300 = true := rfl
private def t289 : ShortTree := SN none t290 t300
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_2530 2 T [] t289 = true := checkShortTree_node_of rfl t290_ok t300_ok
private theorem st_2530_ok : ∃ st mv, certSigmaS10Tbl.get 2530 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2530) (mv := MF 2 T (LS (SW 3122 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t289) rfl (checkSigmaMove_freeze_of rfl rfl t289_ok)

private def st_2531 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 3)
private def t301 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3127 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_2531 2 T [] t301 = true := rfl
private theorem st_2531_ok : ∃ st mv, certSigmaS10Tbl.get 2531 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2531) (mv := MF 2 T (LS (SW 3126 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t301) rfl (checkSigmaMove_freeze_of rfl rfl t301_ok)

private def st_2532 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def h304 : HereWit := (DF 7)
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_2532 2 [F] h304 = true := rfl
private def h306 : HereWit := (DF 7)
private theorem h306_ok : checkHereWit certSigmaS10Tbl st_2532 2 [F,F] h306 = true := rfl
private def t307 : ShortTree := PF
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [F,F,F] t307 = true := rfl
private def h309 : HereWit := (DF 7)
private theorem h309_ok : checkHereWit certSigmaS10Tbl st_2532 2 [F,F,T] h309 = true := rfl
private def t310 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3123 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [F,F,T,F] t310 = true := rfl
private def t311 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3129 0 1 0 0 [0,1,3,2,7,4,5,6])))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [F,F,T,T] t311 = true := rfl
private def t308 : ShortTree := SN (some h309) t310 t311
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [F,F,T] t308 = true := checkShortTree_node_of h309_ok t310_ok t311_ok
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [F,F] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t312 : ShortTree := (PL 7 0)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [F,T] t312 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t312
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [F] t303 = true := checkShortTree_node_of h304_ok t305_ok t312_ok
private def t313 : ShortTree := (PL 7 0)
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [T] t313 = true := rfl
private def t302 : ShortTree := SN none t303 t313
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_2532 2 T [] t302 = true := checkShortTree_node_of rfl t303_ok t313_ok
private theorem st_2532_ok : ∃ st mv, certSigmaS10Tbl.get 2532 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2532) (mv := MF 2 T (LS (SW 3128 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t302) rfl (checkSigmaMove_freeze_of rfl rfl t302_ok)

private def st_2533 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def h316 : HereWit := (DF 7)
private theorem h316_ok : checkHereWit certSigmaS10Tbl st_2533 2 [F] h316 = true := rfl
private def h318 : HereWit := (DF 7)
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_2533 2 [F,F] h318 = true := rfl
private def t319 : ShortTree := PF
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [F,F,F] t319 = true := rfl
private def h321 : HereWit := (DF 7)
private theorem h321_ok : checkHereWit certSigmaS10Tbl st_2533 2 [F,F,T] h321 = true := rfl
private def t322 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3124 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 3127 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) PF)))
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [F,F,T,F] t322 = true := rfl
private def t323 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [F,F,T,T] t323 = true := rfl
private def t320 : ShortTree := SN (some h321) t322 t323
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [F,F,T] t320 = true := checkShortTree_node_of h321_ok t322_ok t323_ok
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [F,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t324 : ShortTree := (PL 7 0)
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [F,T] t324 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t324
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [F] t315 = true := checkShortTree_node_of h316_ok t317_ok t324_ok
private def t325 : ShortTree := (PL 7 0)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [T] t325 = true := rfl
private def t314 : ShortTree := SN none t315 t325
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_2533 2 T [] t314 = true := checkShortTree_node_of rfl t315_ok t325_ok
private theorem st_2533_ok : ∃ st mv, certSigmaS10Tbl.get 2533 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2533) (mv := MF 2 T (LS (SW 3130 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t314) rfl (checkSigmaMove_freeze_of rfl rfl t314_ok)

private def st_2534 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def h328 : HereWit := (DF 7)
private theorem h328_ok : checkHereWit certSigmaS10Tbl st_2534 2 [F] h328 = true := rfl
private def h330 : HereWit := (DF 7)
private theorem h330_ok : checkHereWit certSigmaS10Tbl st_2534 2 [F,F] h330 = true := rfl
private def t331 : ShortTree := PF
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [F,F,F] t331 = true := rfl
private def h333 : HereWit := (DF 7)
private theorem h333_ok : checkHereWit certSigmaS10Tbl st_2534 2 [F,F,T] h333 = true := rfl
private def t334 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3125 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3129 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF) PF))) PF) PF)))
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [F,F,T,F] t334 = true := rfl
private def t335 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [F,F,T,T] t335 = true := rfl
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [F,F,T] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t329 : ShortTree := SN (some h330) t331 t332
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [F,F] t329 = true := checkShortTree_node_of h330_ok t331_ok t332_ok
private def t336 : ShortTree := (PL 7 0)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [F,T] t336 = true := rfl
private def t327 : ShortTree := SN (some h328) t329 t336
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [F] t327 = true := checkShortTree_node_of h328_ok t329_ok t336_ok
private def t337 : ShortTree := (PL 7 0)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [T] t337 = true := rfl
private def t326 : ShortTree := SN none t327 t337
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2534 2 T [] t326 = true := checkShortTree_node_of rfl t327_ok t337_ok
private theorem st_2534_ok : ∃ st mv, certSigmaS10Tbl.get 2534 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2534) (mv := MF 2 T (LS (SW 3131 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t326) rfl (checkSigmaMove_freeze_of rfl rfl t326_ok)

private def st_2535 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T]] [T] [])] 3)
private def h340 : HereWit := (DF 7)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_2535 2 [F] h340 = true := rfl
private def h342 : HereWit := (DF 7)
private theorem h342_ok : checkHereWit certSigmaS10Tbl st_2535 2 [F,F] h342 = true := rfl
private def t343 : ShortTree := PF
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [F,F,F] t343 = true := rfl
private def h345 : HereWit := (DF 7)
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_2535 2 [T,F,F] h345 = true := rfl
private def t346 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3133 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (HS (SW 3134 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF))) PF) PF))) PF)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [F,T,F,F] t346 = true := rfl
private def t347 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3135 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [T,T,F,F] t347 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t347
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [T,F,F] t344 = true := checkShortTree_node_of h345_ok t346_ok t347_ok
private def t341 : ShortTree := SN (some h342) t343 t344
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [F,F] t341 = true := checkShortTree_node_of h342_ok t343_ok t344_ok
private def t348 : ShortTree := (PR 7 0)
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [T,F] t348 = true := rfl
private def t339 : ShortTree := SN (some h340) t341 t348
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [F] t339 = true := checkShortTree_node_of h340_ok t341_ok t348_ok
private def t349 : ShortTree := (PR 7 0)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [T] t349 = true := rfl
private def t338 : ShortTree := SN none t339 t349
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2535 2 F [] t338 = true := checkShortTree_node_of rfl t339_ok t349_ok
private theorem st_2535_ok : ∃ st mv, certSigmaS10Tbl.get 2535 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2535) (mv := MF 2 F (LS (SW 3132 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t338) rfl (checkSigmaMove_freeze_of rfl rfl t338_ok)

private def st_2536 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def t350 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3137 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0))
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2536 2 F [] t350 = true := rfl
private theorem st_2536_ok : ∃ st mv, certSigmaS10Tbl.get 2536 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2536) (mv := MF 2 F (LS (SW 3136 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t350) rfl (checkSigmaMove_freeze_of rfl rfl t350_ok)

private def st_2537 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def h353 : HereWit := (DF 7)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_2537 2 [F] h353 = true := rfl
private def h355 : HereWit := (DF 7)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_2537 2 [F,F] h355 = true := rfl
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [F,F,F] t356 = true := rfl
private def h358 : HereWit := (DF 7)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_2537 2 [T,F,F] h358 = true := rfl
private def t359 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [F,T,F,F] t359 = true := rfl
private def t360 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3134 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3139 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [T,T,F,F] t360 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [T,F,F] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [F,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t361 : ShortTree := (PR 7 0)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [T,F] t361 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t361
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [F] t352 = true := checkShortTree_node_of h353_ok t354_ok t361_ok
private def t362 : ShortTree := (PR 7 0)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [T] t362 = true := rfl
private def t351 : ShortTree := SN none t352 t362
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2537 2 F [] t351 = true := checkShortTree_node_of rfl t352_ok t362_ok
private theorem st_2537_ok : ∃ st mv, certSigmaS10Tbl.get 2537 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2537) (mv := MF 2 F (LS (SW 3138 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t351) rfl (checkSigmaMove_freeze_of rfl rfl t351_ok)

private def st_2538 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 3)
private def t363 : ShortTree := (SN none (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (HS (SW 3141 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SL (DF 3)))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1)))
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2538 2 T [] t363 = true := rfl
private theorem st_2538_ok : ∃ st mv, certSigmaS10Tbl.get 2538 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2538) (mv := MF 2 T (LS (SW 3140 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t363) rfl (checkSigmaMove_freeze_of rfl rfl t363_ok)

private def st_2539 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def h366 : HereWit := (DF 7)
private theorem h366_ok : checkHereWit certSigmaS10Tbl st_2539 2 [F] h366 = true := rfl
private def h368 : HereWit := (DF 7)
private theorem h368_ok : checkHereWit certSigmaS10Tbl st_2539 2 [F,F] h368 = true := rfl
private def t369 : ShortTree := PF
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [F,F,F] t369 = true := rfl
private def h371 : HereWit := (DF 7)
private theorem h371_ok : checkHereWit certSigmaS10Tbl st_2539 2 [T,F,F] h371 = true := rfl
private def t372 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [F,T,F,F] t372 = true := rfl
private def t373 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3133 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 3)) (SN (some (HS (SW 3137 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [T,T,F,F] t373 = true := rfl
private def t370 : ShortTree := SN (some h371) t372 t373
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [T,F,F] t370 = true := checkShortTree_node_of h371_ok t372_ok t373_ok
private def t367 : ShortTree := SN (some h368) t369 t370
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [F,F] t367 = true := checkShortTree_node_of h368_ok t369_ok t370_ok
private def t374 : ShortTree := (PR 7 0)
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [T,F] t374 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t374
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [F] t365 = true := checkShortTree_node_of h366_ok t367_ok t374_ok
private def t375 : ShortTree := (PR 7 0)
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [T] t375 = true := rfl
private def t364 : ShortTree := SN none t365 t375
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2539 2 F [] t364 = true := checkShortTree_node_of rfl t365_ok t375_ok
private theorem st_2539_ok : ∃ st mv, certSigmaS10Tbl.get 2539 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2539) (mv := MF 2 F (LS (SW 3142 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t364) rfl (checkSigmaMove_freeze_of rfl rfl t364_ok)

private def st_2540 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def h378 : HereWit := (DF 7)
private theorem h378_ok : checkHereWit certSigmaS10Tbl st_2540 2 [F] h378 = true := rfl
private def h380 : HereWit := (DF 7)
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_2540 2 [F,F] h380 = true := rfl
private def t381 : ShortTree := PF
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [F,F,F] t381 = true := rfl
private def h383 : HereWit := (DF 7)
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_2540 2 [T,F,F] h383 = true := rfl
private def t384 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 3139 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF))) PF) PF))) PF)
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [F,T,F,F] t384 = true := rfl
private def t385 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3135 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [T,T,F,F] t385 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [T,F,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [F,F] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t386 : ShortTree := (PR 7 0)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [T,F] t386 = true := rfl
private def t377 : ShortTree := SN (some h378) t379 t386
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [F] t377 = true := checkShortTree_node_of h378_ok t379_ok t386_ok
private def t387 : ShortTree := (PR 7 0)
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [T] t387 = true := rfl
private def t376 : ShortTree := SN none t377 t387
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_2540 2 F [] t376 = true := checkShortTree_node_of rfl t377_ok t387_ok
private theorem st_2540_ok : ∃ st mv, certSigmaS10Tbl.get 2540 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2540) (mv := MF 2 F (LS (SW 3143 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t376) rfl (checkSigmaMove_freeze_of rfl rfl t376_ok)

private def st_2541 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def t388 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3141 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_2541 2 F [] t388 = true := rfl
private theorem st_2541_ok : ∃ st mv, certSigmaS10Tbl.get 2541 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2541) (mv := MF 2 F (LS (SW 3144 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t388) rfl (checkSigmaMove_freeze_of rfl rfl t388_ok)

private def sl2 : List SigmaMove := [
  (MF 2 T (LS (SW 3145 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2542 sl2 = true := rfl

private def st_2543 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] [])] 3)
private def t389 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 3147 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2543 2 T [] t389 = true := rfl
private theorem st_2543_ok : ∃ st mv, certSigmaS10Tbl.get 2543 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2543) (mv := MF 2 T (LS (SW 3146 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t389) rfl (checkSigmaMove_freeze_of rfl rfl t389_ok)

private def st_2544 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T]] [T] [])] 3)
private def h392 : HereWit := (DF 7)
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_2544 2 [F] h392 = true := rfl
private def h394 : HereWit := (DF 7)
private theorem h394_ok : checkHereWit certSigmaS10Tbl st_2544 2 [F,F] h394 = true := rfl
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [F,F,F] t395 = true := rfl
private def h397 : HereWit := (DF 7)
private theorem h397_ok : checkHereWit certSigmaS10Tbl st_2544 2 [F,F,T] h397 = true := rfl
private def t398 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3149 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF) PF))) PF) PF)))
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [F,F,T,F] t398 = true := rfl
private def t399 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3150 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3151 1 0 0 0 [4,7,6,5,0,2,1,3])))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [F,F,T,T] t399 = true := rfl
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [F,F,T] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [F,F] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t400 : ShortTree := (PL 7 0)
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [F,T] t400 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t400
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [F] t391 = true := checkShortTree_node_of h392_ok t393_ok t400_ok
private def t401 : ShortTree := (PL 7 0)
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [T] t401 = true := rfl
private def t390 : ShortTree := SN none t391 t401
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_2544 2 T [] t390 = true := checkShortTree_node_of rfl t391_ok t401_ok
private theorem st_2544_ok : ∃ st mv, certSigmaS10Tbl.get 2544 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2544) (mv := MF 2 T (LS (SW 3148 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t390) rfl (checkSigmaMove_freeze_of rfl rfl t390_ok)

private def st_2545 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def h404 : HereWit := (DF 5)
private theorem h404_ok : checkHereWit certSigmaS10Tbl st_2545 1 [F] h404 = true := rfl
private def h406 : HereWit := (DF 5)
private theorem h406_ok : checkHereWit certSigmaS10Tbl st_2545 1 [F,F] h406 = true := rfl
private def t407 : ShortTree := PF
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [F,F,F] t407 = true := rfl
private def h409 : HereWit := (DF 5)
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_2545 1 [F,F,T] h409 = true := rfl
private def t410 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) PF) PF)))
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [F,F,T,F] t410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (HS (SW 3153 0 0 0 0 [0,1,2,3,4])))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [F,F,T,T] t411 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t411
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [F,F,T] t408 = true := checkShortTree_node_of h409_ok t410_ok t411_ok
private def t405 : ShortTree := SN (some h406) t407 t408
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [F,F] t405 = true := checkShortTree_node_of h406_ok t407_ok t408_ok
private def t412 : ShortTree := (PL 5 0)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [F,T] t412 = true := rfl
private def t403 : ShortTree := SN (some h404) t405 t412
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [F] t403 = true := checkShortTree_node_of h404_ok t405_ok t412_ok
private def t413 : ShortTree := (PL 5 0)
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [T] t413 = true := rfl
private def t402 : ShortTree := SN none t403 t413
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2545 1 T [] t402 = true := checkShortTree_node_of rfl t403_ok t413_ok
private theorem st_2545_ok : ∃ st mv, certSigmaS10Tbl.get 2545 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2545) (mv := MF 1 T (LS (SW 3152 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t402) rfl (checkSigmaMove_freeze_of rfl rfl t402_ok)

private def st_2546 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 1)
private def h416 : HereWit := (DF 5)
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_2546 1 [F] h416 = true := rfl
private def h418 : HereWit := (DF 5)
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_2546 1 [F,F] h418 = true := rfl
private def t419 : ShortTree := PF
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [F,F,F] t419 = true := rfl
private def h421 : HereWit := (DF 5)
private theorem h421_ok : checkHereWit certSigmaS10Tbl st_2546 1 [F,F,T] h421 = true := rfl
private def t422 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 8)) PF) PF))) PF) PF)))
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [F,F,T,F] t422 = true := rfl
private def t423 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 6))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [F,F,T,T] t423 = true := rfl
private def t420 : ShortTree := SN (some h421) t422 t423
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [F,F,T] t420 = true := checkShortTree_node_of h421_ok t422_ok t423_ok
private def t417 : ShortTree := SN (some h418) t419 t420
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [F,F] t417 = true := checkShortTree_node_of h418_ok t419_ok t420_ok
private def t424 : ShortTree := (PL 5 0)
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [F,T] t424 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t424
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [F] t415 = true := checkShortTree_node_of h416_ok t417_ok t424_ok
private def t425 : ShortTree := (PL 5 0)
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [T] t425 = true := rfl
private def t414 : ShortTree := SN none t415 t425
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2546 1 T [] t414 = true := checkShortTree_node_of rfl t415_ok t425_ok
private theorem st_2546_ok : ∃ st mv, certSigmaS10Tbl.get 2546 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2546) (mv := MF 1 T (LS (SW 3154 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t414) rfl (checkSigmaMove_freeze_of rfl rfl t414_ok)

private def st_2547 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 1)
private def t427 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 8)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 3156 0 0 0 0 [0,1,2,4,3]))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2547 1 F [F] t427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2547 1 F [T] t428 = true := rfl
private def t426 : ShortTree := SN none t427 t428
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_2547 1 F [] t426 = true := checkShortTree_node_of rfl t427_ok t428_ok
private theorem st_2547_ok : ∃ st mv, certSigmaS10Tbl.get 2547 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2547) (mv := MF 1 F (LS (SW 3155 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t426) rfl (checkSigmaMove_freeze_of rfl rfl t426_ok)

private def st_2548 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def h431 : HereWit := (DF 4)
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_2548 1 [F] h431 = true := rfl
private def h433 : HereWit := (DF 4)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_2548 1 [F,F] h433 = true := rfl
private def t434 : ShortTree := PF
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [F,F,F] t434 = true := rfl
private def h436 : HereWit := (DF 4)
private theorem h436_ok : checkHereWit certSigmaS10Tbl st_2548 1 [F,F,T] h436 = true := rfl
private def t437 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 5)) PF) PF))) PF) PF)))
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [F,F,T,F] t437 = true := rfl
private def t438 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 2559 0 0 0 0 [0,1,4,2,3])))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [F,F,T,T] t438 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t438
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [F,F,T] t435 = true := checkShortTree_node_of h436_ok t437_ok t438_ok
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [F,F] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t439 : ShortTree := (PL 4 0)
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [F,T] t439 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t439
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [F] t430 = true := checkShortTree_node_of h431_ok t432_ok t439_ok
private def t440 : ShortTree := (PL 4 0)
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [T] t440 = true := rfl
private def t429 : ShortTree := SN none t430 t440
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2548 1 T [] t429 = true := checkShortTree_node_of rfl t430_ok t440_ok
private theorem st_2548_ok : ∃ st mv, certSigmaS10Tbl.get 2548 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2548) (mv := MF 1 T (LS (SW 3157 0 1 0 0 [0,1,2,3,4,5,6,7])) t429) rfl (checkSigmaMove_freeze_of rfl rfl t429_ok)

private def st_2549 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 0)
private def t442 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2549 0 F [F] t442 = true := rfl
private def t443 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2549 0 F [T] t443 = true := rfl
private def t441 : ShortTree := SN none t442 t443
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2549 0 F [] t441 = true := checkShortTree_node_of rfl t442_ok t443_ok
private theorem st_2549_ok : ∃ st mv, certSigmaS10Tbl.get 2549 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2549) (mv := MF 0 F (LS (SW 3158 0 0 0 0 [0,1,2,3,4])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_2550 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] [])] 1)
private def h446 : HereWit := (DF 4)
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_2550 1 [F] h446 = true := rfl
private def h448 : HereWit := (DF 4)
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_2550 1 [F,F] h448 = true := rfl
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [F,F,F] t449 = true := rfl
private def h451 : HereWit := (DF 4)
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_2550 1 [F,F,T] h451 = true := rfl
private def t452 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3160 0 0 0 0 [0,4,1,3,2]))) PF) PF))) PF) PF)))
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [F,F,T,F] t452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 5))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [F,F,T,T] t453 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [F,F,T] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t447 : ShortTree := SN (some h448) t449 t450
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [F,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t450_ok
private def t454 : ShortTree := (PL 4 0)
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [F,T] t454 = true := rfl
private def t445 : ShortTree := SN (some h446) t447 t454
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [F] t445 = true := checkShortTree_node_of h446_ok t447_ok t454_ok
private def t455 : ShortTree := (PL 4 0)
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [T] t455 = true := rfl
private def t444 : ShortTree := SN none t445 t455
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_2550 1 T [] t444 = true := checkShortTree_node_of rfl t445_ok t455_ok
private theorem st_2550_ok : ∃ st mv, certSigmaS10Tbl.get 2550 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2550) (mv := MF 1 T (LS (SW 3159 1 0 0 0 [4,5,7,6,0,1,3,2])) t444) rfl (checkSigmaMove_freeze_of rfl rfl t444_ok)

private def st_2551 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] [])] 1)
private def t457 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (HS (SW 3162 0 0 0 0 [0,4,1,3,2]))) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2549 0 0 0 0 [0,4,1,3,2]))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2551 1 F [F] t457 = true := rfl
private def t458 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2551 1 F [T] t458 = true := rfl
private def t456 : ShortTree := SN none t457 t458
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_2551 1 F [] t456 = true := checkShortTree_node_of rfl t457_ok t458_ok
private theorem st_2551_ok : ∃ st mv, certSigmaS10Tbl.get 2551 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2551) (mv := MF 1 F (LS (SW 3161 1 0 0 0 [4,5,7,6,0,1,3,2])) t456) rfl (checkSigmaMove_freeze_of rfl rfl t456_ok)

private def st_2552 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 0)
private def t460 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_2552 0 F [F] t460 = true := rfl
private def t461 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_2552 0 F [T] t461 = true := rfl
private def t459 : ShortTree := SN none t460 t461
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_2552 0 F [] t459 = true := checkShortTree_node_of rfl t460_ok t461_ok
private theorem st_2552_ok : ∃ st mv, certSigmaS10Tbl.get 2552 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2552) (mv := MF 0 F (LS (SW 3163 0 0 0 0 [0,1,2,3,4])) t459) rfl (checkSigmaMove_freeze_of rfl rfl t459_ok)

private def st_2553 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 3)
private def t462 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3165 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_2553 2 T [] t462 = true := rfl
private theorem st_2553_ok : ∃ st mv, certSigmaS10Tbl.get 2553 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2553) (mv := MF 2 T (LS (SW 3164 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t462) rfl (checkSigmaMove_freeze_of rfl rfl t462_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 3166 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2554 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 3167 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 5 0))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2555 sl4 = true := rfl

private def st_2556 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def h465 : HereWit := (DF 7)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_2556 2 [F] h465 = true := rfl
private def h467 : HereWit := (DF 7)
private theorem h467_ok : checkHereWit certSigmaS10Tbl st_2556 2 [F,F] h467 = true := rfl
private def t468 : ShortTree := PF
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [F,F,F] t468 = true := rfl
private def h470 : HereWit := (DF 7)
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_2556 2 [F,F,T] h470 = true := rfl
private def t471 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3169 1 0 0 0 [7,4,6,5,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [F,F,T,F] t471 = true := rfl
private def t472 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3170 1 0 0 0 [4,7,6,5,0,2,1,3])))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [F,F,T,T] t472 = true := rfl
private def t469 : ShortTree := SN (some h470) t471 t472
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [F,F,T] t469 = true := checkShortTree_node_of h470_ok t471_ok t472_ok
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [F,F] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def t473 : ShortTree := (PL 7 0)
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [F,T] t473 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t473
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [F] t464 = true := checkShortTree_node_of h465_ok t466_ok t473_ok
private def t474 : ShortTree := (PL 7 0)
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [T] t474 = true := rfl
private def t463 : ShortTree := SN none t464 t474
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_2556 2 T [] t463 = true := checkShortTree_node_of rfl t464_ok t474_ok
private theorem st_2556_ok : ∃ st mv, certSigmaS10Tbl.get 2556 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2556) (mv := MF 2 T (LS (SW 3168 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t463) rfl (checkSigmaMove_freeze_of rfl rfl t463_ok)

private def st_2557 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 1)
private def t476 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_2557 1 F [F] t476 = true := rfl
private def t477 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 3172 0 0 0 0 [0,1,4,2,3]))) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2557 1 F [T] t477 = true := rfl
private def t475 : ShortTree := SN none t476 t477
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2557 1 F [] t475 = true := checkShortTree_node_of rfl t476_ok t477_ok
private theorem st_2557_ok : ∃ st mv, certSigmaS10Tbl.get 2557 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2557) (mv := MF 1 F (LS (SW 3171 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t475) rfl (checkSigmaMove_freeze_of rfl rfl t475_ok)

private def st_2558 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 1)
private def t479 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_2558 1 F [F] t479 = true := rfl
private def t480 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2552 0 0 0 0 [4,0,1,3,2]))) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_2558 1 F [T] t480 = true := rfl
private def t478 : ShortTree := SN none t479 t480
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2558 1 F [] t478 = true := checkShortTree_node_of rfl t479_ok t480_ok
private theorem st_2558_ok : ∃ st mv, certSigmaS10Tbl.get 2558 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2558) (mv := MF 1 F (LS (SW 3173 0 1 0 0 [0,1,2,3,4,5,6,7])) t478) rfl (checkSigmaMove_freeze_of rfl rfl t478_ok)

private def st_2559 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 0)
private def t482 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_2559 0 F [F] t482 = true := rfl
private def t483 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_2559 0 F [T] t483 = true := rfl
private def t481 : ShortTree := SN none t482 t483
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_2559 0 F [] t481 = true := checkShortTree_node_of rfl t482_ok t483_ok
private theorem st_2559_ok : ∃ st mv, certSigmaS10Tbl.get 2559 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2559) (mv := MF 0 F (LS (SW 3174 0 0 0 0 [0,1,2,3,4])) t481) rfl (checkSigmaMove_freeze_of rfl rfl t481_ok)

private def st_2560 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] [])] 3)
private def h486 : HereWit := (DF 7)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_2560 2 [F] h486 = true := rfl
private def h488 : HereWit := (DF 7)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_2560 2 [F,F] h488 = true := rfl
private def t489 : ShortTree := PF
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [F,F,F] t489 = true := rfl
private def h491 : HereWit := (DF 7)
private theorem h491_ok : checkHereWit certSigmaS10Tbl st_2560 2 [F,F,T] h491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2546 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 2554 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3176 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF) PF))) PF) PF)))
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [F,F,T,F] t492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [F,F,T,T] t493 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [F,F,T] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [F,F] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t494 : ShortTree := (PL 7 0)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [F,T] t494 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t494
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [F] t485 = true := checkShortTree_node_of h486_ok t487_ok t494_ok
private def t495 : ShortTree := (PL 7 0)
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [T] t495 = true := rfl
private def t484 : ShortTree := SN none t485 t495
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_2560 2 T [] t484 = true := checkShortTree_node_of rfl t485_ok t495_ok
private theorem st_2560_ok : ∃ st mv, certSigmaS10Tbl.get 2560 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2560) (mv := MF 2 T (LS (SW 3175 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t484) rfl (checkSigmaMove_freeze_of rfl rfl t484_ok)

private def st_2561 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] [])] 1)
private def h498 : HereWit := (DF 4)
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_2561 1 [F] h498 = true := rfl
private def h500 : HereWit := (DF 4)
private theorem h500_ok : checkHereWit certSigmaS10Tbl st_2561 1 [F,F] h500 = true := rfl
private def t501 : ShortTree := PF
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [F,F,F] t501 = true := rfl
private def h503 : HereWit := (DF 4)
private theorem h503_ok : checkHereWit certSigmaS10Tbl st_2561 1 [F,F,T] h503 = true := rfl
private def t504 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3178 0 0 0 0 [4,0,1,3,2]))) PF) PF))) PF) PF)))
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [F,F,T,F] t504 = true := rfl
private def t505 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 5))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [F,F,T,T] t505 = true := rfl
private def t502 : ShortTree := SN (some h503) t504 t505
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [F,F,T] t502 = true := checkShortTree_node_of h503_ok t504_ok t505_ok
private def t499 : ShortTree := SN (some h500) t501 t502
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [F,F] t499 = true := checkShortTree_node_of h500_ok t501_ok t502_ok
private def t506 : ShortTree := (PL 4 0)
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [F,T] t506 = true := rfl
private def t497 : ShortTree := SN (some h498) t499 t506
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [F] t497 = true := checkShortTree_node_of h498_ok t499_ok t506_ok
private def t507 : ShortTree := (PL 4 0)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [T] t507 = true := rfl
private def t496 : ShortTree := SN none t497 t507
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_2561 1 T [] t496 = true := checkShortTree_node_of rfl t497_ok t507_ok
private theorem st_2561_ok : ∃ st mv, certSigmaS10Tbl.get 2561 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2561) (mv := MF 1 T (LS (SW 3177 1 0 0 0 [4,5,7,6,0,3,1,2])) t496) rfl (checkSigmaMove_freeze_of rfl rfl t496_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 3179 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 5 0))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2562 sl5 = true := rfl

private def st_2563 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] [])] 3)
private def h510 : HereWit := (DF 7)
private theorem h510_ok : checkHereWit certSigmaS10Tbl st_2563 2 [F] h510 = true := rfl
private def h512 : HereWit := (DF 7)
private theorem h512_ok : checkHereWit certSigmaS10Tbl st_2563 2 [F,F] h512 = true := rfl
private def t513 : ShortTree := PF
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [F,F,F] t513 = true := rfl
private def h515 : HereWit := (DF 7)
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_2563 2 [F,F,T] h515 = true := rfl
private def t516 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2547 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2557 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF) PF))) PF) PF)))
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [F,F,T,F] t516 = true := rfl
private def t517 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3181 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [F,F,T,T] t517 = true := rfl
private def t514 : ShortTree := SN (some h515) t516 t517
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [F,F,T] t514 = true := checkShortTree_node_of h515_ok t516_ok t517_ok
private def t511 : ShortTree := SN (some h512) t513 t514
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [F,F] t511 = true := checkShortTree_node_of h512_ok t513_ok t514_ok
private def t518 : ShortTree := (PL 7 0)
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [F,T] t518 = true := rfl
private def t509 : ShortTree := SN (some h510) t511 t518
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [F] t509 = true := checkShortTree_node_of h510_ok t511_ok t518_ok
private def t519 : ShortTree := (PL 7 0)
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [T] t519 = true := rfl
private def t508 : ShortTree := SN none t509 t519
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_2563 2 T [] t508 = true := checkShortTree_node_of rfl t509_ok t519_ok
private theorem st_2563_ok : ∃ st mv, certSigmaS10Tbl.get 2563 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2563) (mv := MF 2 T (LS (SW 3180 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t508) rfl (checkSigmaMove_freeze_of rfl rfl t508_ok)

private def st_2564 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] [])] 1)
private def t521 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (HS (SW 3183 0 0 0 0 [4,0,1,3,2]))) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3172 0 0 0 0 [4,0,1,3,2]))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_2564 1 F [F] t521 = true := rfl
private def t522 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_2564 1 F [T] t522 = true := rfl
private def t520 : ShortTree := SN none t521 t522
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_2564 1 F [] t520 = true := checkShortTree_node_of rfl t521_ok t522_ok
private theorem st_2564_ok : ∃ st mv, certSigmaS10Tbl.get 2564 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2564) (mv := MF 1 F (LS (SW 3182 1 0 0 0 [4,5,7,6,0,3,1,2])) t520) rfl (checkSigmaMove_freeze_of rfl rfl t520_ok)

private def st_2565 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def t524 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_2565 1 F [F] t524 = true := rfl
private def t525 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3156 0 0 0 0 [4,0,3,1,2]))) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_2565 1 F [T] t525 = true := rfl
private def t523 : ShortTree := SN none t524 t525
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_2565 1 F [] t523 = true := checkShortTree_node_of rfl t524_ok t525_ok
private theorem st_2565_ok : ∃ st mv, certSigmaS10Tbl.get 2565 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2565) (mv := MF 1 F (LS (SW 3184 1 0 0 0 [4,5,7,6,0,3,1,2])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def st_2566 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T]] [T] [])] 3)
private def h528 : HereWit := (DF 7)
private theorem h528_ok : checkHereWit certSigmaS10Tbl st_2566 2 [F] h528 = true := rfl
private def h530 : HereWit := (DF 7)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_2566 2 [F,F] h530 = true := rfl
private def t531 : ShortTree := PF
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [F,F,F] t531 = true := rfl
private def h533 : HereWit := (DF 7)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_2566 2 [T,F,F] h533 = true := rfl
private def t534 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3186 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (HS (SW 3187 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF))) PF) PF))) PF)
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [F,T,F,F] t534 = true := rfl
private def t535 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3188 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [T,T,F,F] t535 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t535
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [T,F,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t535_ok
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [F,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t536 : ShortTree := (PR 7 0)
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [T,F] t536 = true := rfl
private def t527 : ShortTree := SN (some h528) t529 t536
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [F] t527 = true := checkShortTree_node_of h528_ok t529_ok t536_ok
private def t537 : ShortTree := (PR 7 0)
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [T] t537 = true := rfl
private def t526 : ShortTree := SN none t527 t537
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_2566 2 F [] t526 = true := checkShortTree_node_of rfl t527_ok t537_ok
private theorem st_2566_ok : ∃ st mv, certSigmaS10Tbl.get 2566 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2566) (mv := MF 2 F (LS (SW 3185 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t526) rfl (checkSigmaMove_freeze_of rfl rfl t526_ok)

private def st_2567 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h540 : HereWit := (DF 5)
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_2567 1 [F] h540 = true := rfl
private def h542 : HereWit := (DF 5)
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_2567 1 [F,F] h542 = true := rfl
private def t543 : ShortTree := PF
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [F,F,F] t543 = true := rfl
private def h545 : HereWit := (DF 5)
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_2567 1 [T,F,F] h545 = true := rfl
private def t546 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (DF 8)) PF))) PF) PF))) PF)
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [F,T,F,F] t546 = true := rfl
private def t547 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 6))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [T,T,F,F] t547 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t547
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [T,F,F] t544 = true := checkShortTree_node_of h545_ok t546_ok t547_ok
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [F,F] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def t548 : ShortTree := (PR 5 0)
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [T,F] t548 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t548
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [F] t539 = true := checkShortTree_node_of h540_ok t541_ok t548_ok
private def t549 : ShortTree := (PR 5 0)
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [T] t549 = true := rfl
private def t538 : ShortTree := SN none t539 t549
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_2567 1 F [] t538 = true := checkShortTree_node_of rfl t539_ok t549_ok
private theorem st_2567_ok : ∃ st mv, certSigmaS10Tbl.get 2567 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2567) (mv := MF 1 F (LS (SW 3189 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t538) rfl (checkSigmaMove_freeze_of rfl rfl t538_ok)

private def st_2568 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h552 : HereWit := (DF 5)
private theorem h552_ok : checkHereWit certSigmaS10Tbl st_2568 1 [F] h552 = true := rfl
private def h554 : HereWit := (DF 5)
private theorem h554_ok : checkHereWit certSigmaS10Tbl st_2568 1 [F,F] h554 = true := rfl
private def t555 : ShortTree := PF
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [F,F,F] t555 = true := rfl
private def h557 : HereWit := (DF 5)
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_2568 1 [T,F,F] h557 = true := rfl
private def t558 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [F,T,F,F] t558 = true := rfl
private def t559 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 3191 0 0 0 0 [0,1,2,3,4])))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [T,T,F,F] t559 = true := rfl
private def t556 : ShortTree := SN (some h557) t558 t559
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [T,F,F] t556 = true := checkShortTree_node_of h557_ok t558_ok t559_ok
private def t553 : ShortTree := SN (some h554) t555 t556
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [F,F] t553 = true := checkShortTree_node_of h554_ok t555_ok t556_ok
private def t560 : ShortTree := (PR 5 0)
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [T,F] t560 = true := rfl
private def t551 : ShortTree := SN (some h552) t553 t560
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [F] t551 = true := checkShortTree_node_of h552_ok t553_ok t560_ok
private def t561 : ShortTree := (PR 5 0)
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [T] t561 = true := rfl
private def t550 : ShortTree := SN none t551 t561
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_2568 1 F [] t550 = true := checkShortTree_node_of rfl t551_ok t561_ok
private theorem st_2568_ok : ∃ st mv, certSigmaS10Tbl.get 2568 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2568) (mv := MF 1 F (LS (SW 3190 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t550) rfl (checkSigmaMove_freeze_of rfl rfl t550_ok)

private def st_2569 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def h564 : HereWit := (DF 5)
private theorem h564_ok : checkHereWit certSigmaS10Tbl st_2569 1 [F] h564 = true := rfl
private def h566 : HereWit := (DF 5)
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_2569 1 [F,F] h566 = true := rfl
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [F,F,F] t567 = true := rfl
private def h569 : HereWit := (DF 5)
private theorem h569_ok : checkHereWit certSigmaS10Tbl st_2569 1 [T,F,F] h569 = true := rfl
private def t570 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 8)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (HS (SW 3193 0 0 0 0 [0,1,2,4,3]))) PF))) PF) PF))) PF)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [F,T,F,F] t570 = true := rfl
private def t571 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [T,T,F,F] t571 = true := rfl
private def t568 : ShortTree := SN (some h569) t570 t571
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [T,F,F] t568 = true := checkShortTree_node_of h569_ok t570_ok t571_ok
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [F,F] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t572 : ShortTree := (PR 5 0)
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [T,F] t572 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t572
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [F] t563 = true := checkShortTree_node_of h564_ok t565_ok t572_ok
private def t573 : ShortTree := (PR 5 0)
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [T] t573 = true := rfl
private def t562 : ShortTree := SN none t563 t573
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_2569 1 F [] t562 = true := checkShortTree_node_of rfl t563_ok t573_ok
private theorem st_2569_ok : ∃ st mv, certSigmaS10Tbl.get 2569 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2569) (mv := MF 1 F (LS (SW 3192 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t562) rfl (checkSigmaMove_freeze_of rfl rfl t562_ok)

private def st_2570 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] [])] 1)
private def h576 : HereWit := (DF 4)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_2570 1 [F] h576 = true := rfl
private def h578 : HereWit := (DF 4)
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_2570 1 [F,F] h578 = true := rfl
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [F,F,F] t579 = true := rfl
private def h581 : HereWit := (DF 4)
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_2570 1 [T,F,F] h581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 3195 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) PF)
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [F,T,F,F] t582 = true := rfl
private def t583 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [T,T,F,F] t583 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [T,F,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [F,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t584 : ShortTree := (PR 4 0)
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [T,F] t584 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t584
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [F] t575 = true := checkShortTree_node_of h576_ok t577_ok t584_ok
private def t585 : ShortTree := (PR 4 0)
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [T] t585 = true := rfl
private def t574 : ShortTree := SN none t575 t585
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_2570 1 F [] t574 = true := checkShortTree_node_of rfl t575_ok t585_ok
private theorem st_2570_ok : ∃ st mv, certSigmaS10Tbl.get 2570 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2570) (mv := MF 1 F (LS (SW 3194 1 0 0 0 [4,5,7,6,0,1,3,2])) t574) rfl (checkSigmaMove_freeze_of rfl rfl t574_ok)

private def st_2571 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h588 : HereWit := (DF 4)
private theorem h588_ok : checkHereWit certSigmaS10Tbl st_2571 1 [F] h588 = true := rfl
private def h590 : HereWit := (DF 4)
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_2571 1 [F,F] h590 = true := rfl
private def t591 : ShortTree := PF
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [F,F,F] t591 = true := rfl
private def h593 : HereWit := (DF 4)
private theorem h593_ok : checkHereWit certSigmaS10Tbl st_2571 1 [T,F,F] h593 = true := rfl
private def t594 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [F,T,F,F] t594 = true := rfl
private def t595 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 2581 0 0 0 0 [0,1,4,2,3])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [T,T,F,F] t595 = true := rfl
private def t592 : ShortTree := SN (some h593) t594 t595
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [T,F,F] t592 = true := checkShortTree_node_of h593_ok t594_ok t595_ok
private def t589 : ShortTree := SN (some h590) t591 t592
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [F,F] t589 = true := checkShortTree_node_of h590_ok t591_ok t592_ok
private def t596 : ShortTree := (PR 4 0)
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [T,F] t596 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t596
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [F] t587 = true := checkShortTree_node_of h588_ok t589_ok t596_ok
private def t597 : ShortTree := (PR 4 0)
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [T] t597 = true := rfl
private def t586 : ShortTree := SN none t587 t597
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2571 1 F [] t586 = true := checkShortTree_node_of rfl t587_ok t597_ok
private theorem st_2571_ok : ∃ st mv, certSigmaS10Tbl.get 2571 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2571) (mv := MF 1 F (LS (SW 3196 0 1 0 0 [0,1,2,3,4,5,6,7])) t586) rfl (checkSigmaMove_freeze_of rfl rfl t586_ok)

private def st_2572 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def h600 : HereWit := (DF 0)
private theorem h600_ok : checkHereWit certSigmaS10Tbl st_2572 0 [F] h600 = true := rfl
private def h602 : HereWit := (DF 0)
private theorem h602_ok : checkHereWit certSigmaS10Tbl st_2572 0 [F,F] h602 = true := rfl
private def t603 : ShortTree := PF
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [F,F,F] t603 = true := rfl
private def h605 : HereWit := (DF 0)
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_2572 0 [T,F,F] h605 = true := rfl
private def t606 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [F,T,F,F] t606 = true := rfl
private def t607 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [T,T,F,F] t607 = true := rfl
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [T,F,F] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def t601 : ShortTree := SN (some h602) t603 t604
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [F,F] t601 = true := checkShortTree_node_of h602_ok t603_ok t604_ok
private def t608 : ShortTree := (PR 0 0)
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [T,F] t608 = true := rfl
private def t599 : ShortTree := SN (some h600) t601 t608
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [F] t599 = true := checkShortTree_node_of h600_ok t601_ok t608_ok
private def t609 : ShortTree := (PR 0 0)
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [T] t609 = true := rfl
private def t598 : ShortTree := SN none t599 t609
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_2572 0 F [] t598 = true := checkShortTree_node_of rfl t599_ok t609_ok
private theorem st_2572_ok : ∃ st mv, certSigmaS10Tbl.get 2572 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2572) (mv := MF 0 F (LS (SW 3197 0 0 0 0 [0,1,2,3,4])) t598) rfl (checkSigmaMove_freeze_of rfl rfl t598_ok)

private def st_2573 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] [])] 1)
private def h612 : HereWit := (DF 4)
private theorem h612_ok : checkHereWit certSigmaS10Tbl st_2573 1 [F] h612 = true := rfl
private def h614 : HereWit := (DF 4)
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_2573 1 [F,F] h614 = true := rfl
private def t615 : ShortTree := PF
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [F,F,F] t615 = true := rfl
private def h617 : HereWit := (DF 4)
private theorem h617_ok : checkHereWit certSigmaS10Tbl st_2573 1 [T,F,F] h617 = true := rfl
private def t618 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3199 0 0 0 0 [0,4,1,3,2]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 2572 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) PF)
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [F,T,F,F] t618 = true := rfl
private def t619 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [T,T,F,F] t619 = true := rfl
private def t616 : ShortTree := SN (some h617) t618 t619
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [T,F,F] t616 = true := checkShortTree_node_of h617_ok t618_ok t619_ok
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [F,F] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t620 : ShortTree := (PR 4 0)
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [T,F] t620 = true := rfl
private def t611 : ShortTree := SN (some h612) t613 t620
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [F] t611 = true := checkShortTree_node_of h612_ok t613_ok t620_ok
private def t621 : ShortTree := (PR 4 0)
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [T] t621 = true := rfl
private def t610 : ShortTree := SN none t611 t621
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_2573 1 F [] t610 = true := checkShortTree_node_of rfl t611_ok t621_ok
private theorem st_2573_ok : ∃ st mv, certSigmaS10Tbl.get 2573 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2573) (mv := MF 1 F (LS (SW 3198 1 0 0 0 [4,5,7,6,0,1,3,2])) t610) rfl (checkSigmaMove_freeze_of rfl rfl t610_ok)

private def st_2574 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 0)
private def h624 : HereWit := (DF 0)
private theorem h624_ok : checkHereWit certSigmaS10Tbl st_2574 0 [F] h624 = true := rfl
private def h626 : HereWit := (DF 0)
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_2574 0 [F,F] h626 = true := rfl
private def t627 : ShortTree := PF
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [F,F,F] t627 = true := rfl
private def h629 : HereWit := (DF 0)
private theorem h629_ok : checkHereWit certSigmaS10Tbl st_2574 0 [T,F,F] h629 = true := rfl
private def t630 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [F,T,F,F] t630 = true := rfl
private def t631 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [T,T,F,F] t631 = true := rfl
private def t628 : ShortTree := SN (some h629) t630 t631
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [T,F,F] t628 = true := checkShortTree_node_of h629_ok t630_ok t631_ok
private def t625 : ShortTree := SN (some h626) t627 t628
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [F,F] t625 = true := checkShortTree_node_of h626_ok t627_ok t628_ok
private def t632 : ShortTree := (PR 0 0)
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [T,F] t632 = true := rfl
private def t623 : ShortTree := SN (some h624) t625 t632
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [F] t623 = true := checkShortTree_node_of h624_ok t625_ok t632_ok
private def t633 : ShortTree := (PR 0 0)
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [T] t633 = true := rfl
private def t622 : ShortTree := SN none t623 t633
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2574 0 F [] t622 = true := checkShortTree_node_of rfl t623_ok t633_ok
private theorem st_2574_ok : ∃ st mv, certSigmaS10Tbl.get 2574 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2574) (mv := MF 0 F (LS (SW 3200 0 0 0 0 [0,1,2,3,4])) t622) rfl (checkSigmaMove_freeze_of rfl rfl t622_ok)

private def st_2575 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def t634 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3202 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0))
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_2575 2 F [] t634 = true := rfl
private theorem st_2575_ok : ∃ st mv, certSigmaS10Tbl.get 2575 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2575) (mv := MF 2 F (LS (SW 3201 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t634) rfl (checkSigmaMove_freeze_of rfl rfl t634_ok)

private def sl6 : List SigmaMove := [
  (MF 1 T (LS (SW 3203 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) (PL 4 1)) (PL 4 1))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2576 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 3204 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2577 sl7 = true := rfl

private def st_2578 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def h637 : HereWit := (DF 7)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_2578 2 [F] h637 = true := rfl
private def h639 : HereWit := (DF 7)
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_2578 2 [F,F] h639 = true := rfl
private def t640 : ShortTree := PF
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [F,F,F] t640 = true := rfl
private def h642 : HereWit := (DF 7)
private theorem h642_ok : checkHereWit certSigmaS10Tbl st_2578 2 [T,F,F] h642 = true := rfl
private def t643 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [F,T,F,F] t643 = true := rfl
private def t644 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3206 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3207 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [T,T,F,F] t644 = true := rfl
private def t641 : ShortTree := SN (some h642) t643 t644
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [T,F,F] t641 = true := checkShortTree_node_of h642_ok t643_ok t644_ok
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [F,F] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t645 : ShortTree := (PR 7 0)
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [T,F] t645 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t645
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [F] t636 = true := checkShortTree_node_of h637_ok t638_ok t645_ok
private def t646 : ShortTree := (PR 7 0)
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [T] t646 = true := rfl
private def t635 : ShortTree := SN none t636 t646
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_2578 2 F [] t635 = true := checkShortTree_node_of rfl t636_ok t646_ok
private theorem st_2578_ok : ∃ st mv, certSigmaS10Tbl.get 2578 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2578) (mv := MF 2 F (LS (SW 3205 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t635) rfl (checkSigmaMove_freeze_of rfl rfl t635_ok)

private def st_2579 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def h649 : HereWit := (DF 5)
private theorem h649_ok : checkHereWit certSigmaS10Tbl st_2579 1 [F] h649 = true := rfl
private def h651 : HereWit := (DF 5)
private theorem h651_ok : checkHereWit certSigmaS10Tbl st_2579 1 [F,F] h651 = true := rfl
private def t652 : ShortTree := PF
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [F,F,F] t652 = true := rfl
private def h654 : HereWit := (DF 5)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_2579 1 [T,F,F] h654 = true := rfl
private def t655 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [F,T,F,F] t655 = true := rfl
private def t656 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 3209 0 0 0 0 [0,1,4,2,3]))) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [T,T,F,F] t656 = true := rfl
private def t653 : ShortTree := SN (some h654) t655 t656
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [T,F,F] t653 = true := checkShortTree_node_of h654_ok t655_ok t656_ok
private def t650 : ShortTree := SN (some h651) t652 t653
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [F,F] t650 = true := checkShortTree_node_of h651_ok t652_ok t653_ok
private def t657 : ShortTree := (PR 5 0)
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [T,F] t657 = true := rfl
private def t648 : ShortTree := SN (some h649) t650 t657
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [F] t648 = true := checkShortTree_node_of h649_ok t650_ok t657_ok
private def t658 : ShortTree := (PR 5 0)
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [T] t658 = true := rfl
private def t647 : ShortTree := SN none t648 t658
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_2579 1 F [] t647 = true := checkShortTree_node_of rfl t648_ok t658_ok
private theorem st_2579_ok : ∃ st mv, certSigmaS10Tbl.get 2579 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2579) (mv := MF 1 F (LS (SW 3208 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t647) rfl (checkSigmaMove_freeze_of rfl rfl t647_ok)

private def st_2580 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def h661 : HereWit := (DF 4)
private theorem h661_ok : checkHereWit certSigmaS10Tbl st_2580 1 [F] h661 = true := rfl
private def h663 : HereWit := (DF 4)
private theorem h663_ok : checkHereWit certSigmaS10Tbl st_2580 1 [F,F] h663 = true := rfl
private def t664 : ShortTree := PF
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [F,F,F] t664 = true := rfl
private def h666 : HereWit := (DF 4)
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_2580 1 [T,F,F] h666 = true := rfl
private def t667 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [F,T,F,F] t667 = true := rfl
private def t668 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2574 0 0 0 0 [4,0,1,3,2]))) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [T,T,F,F] t668 = true := rfl
private def t665 : ShortTree := SN (some h666) t667 t668
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [T,F,F] t665 = true := checkShortTree_node_of h666_ok t667_ok t668_ok
private def t662 : ShortTree := SN (some h663) t664 t665
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [F,F] t662 = true := checkShortTree_node_of h663_ok t664_ok t665_ok
private def t669 : ShortTree := (PR 4 0)
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [T,F] t669 = true := rfl
private def t660 : ShortTree := SN (some h661) t662 t669
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [F] t660 = true := checkShortTree_node_of h661_ok t662_ok t669_ok
private def t670 : ShortTree := (PR 4 0)
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [T] t670 = true := rfl
private def t659 : ShortTree := SN none t660 t670
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_2580 1 F [] t659 = true := checkShortTree_node_of rfl t660_ok t670_ok
private theorem st_2580_ok : ∃ st mv, certSigmaS10Tbl.get 2580 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2580) (mv := MF 1 F (LS (SW 3210 0 1 0 0 [0,1,2,3,4,5,6,7])) t659) rfl (checkSigmaMove_freeze_of rfl rfl t659_ok)

private def st_2581 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def h673 : HereWit := (DF 0)
private theorem h673_ok : checkHereWit certSigmaS10Tbl st_2581 0 [F] h673 = true := rfl
private def h675 : HereWit := (DF 0)
private theorem h675_ok : checkHereWit certSigmaS10Tbl st_2581 0 [F,F] h675 = true := rfl
private def t676 : ShortTree := PF
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [F,F,F] t676 = true := rfl
private def h678 : HereWit := (DF 0)
private theorem h678_ok : checkHereWit certSigmaS10Tbl st_2581 0 [T,F,F] h678 = true := rfl
private def t679 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [F,T,F,F] t679 = true := rfl
private def t680 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [T,T,F,F] t680 = true := rfl
private def t677 : ShortTree := SN (some h678) t679 t680
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [T,F,F] t677 = true := checkShortTree_node_of h678_ok t679_ok t680_ok
private def t674 : ShortTree := SN (some h675) t676 t677
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [F,F] t674 = true := checkShortTree_node_of h675_ok t676_ok t677_ok
private def t681 : ShortTree := (PR 0 0)
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [T,F] t681 = true := rfl
private def t672 : ShortTree := SN (some h673) t674 t681
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [F] t672 = true := checkShortTree_node_of h673_ok t674_ok t681_ok
private def t682 : ShortTree := (PR 0 0)
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [T] t682 = true := rfl
private def t671 : ShortTree := SN none t672 t682
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_2581 0 F [] t671 = true := checkShortTree_node_of rfl t672_ok t682_ok
private theorem st_2581_ok : ∃ st mv, certSigmaS10Tbl.get 2581 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2581) (mv := MF 0 F (LS (SW 3211 0 0 0 0 [0,1,2,3,4])) t671) rfl (checkSigmaMove_freeze_of rfl rfl t671_ok)

private def st_2582 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] [])] 3)
private def t684 : ShortTree := (PL 7 0)
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [F] t684 = true := rfl
private def h686 : HereWit := (DF 3)
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_2582 2 [T] h686 = true := rfl
private def h688 : HereWit := (DF 3)
private theorem h688_ok : checkHereWit certSigmaS10Tbl st_2582 2 [T,F] h688 = true := rfl
private def h690 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h690_ok : checkHereWit certSigmaS10Tbl st_2582 2 [T,F,F] h690 = true := rfl
private def t691 : ShortTree := PF
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [T,F,F,F] t691 = true := rfl
private def t692 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (SL (HS (SW 2592 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (SL (DF 3)))) PF) PF)) PF) PF))
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [T,F,F,T] t692 = true := rfl
private def t689 : ShortTree := SN (some h690) t691 t692
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [T,F,F] t689 = true := checkShortTree_node_of h690_ok t691_ok t692_ok
private def t693 : ShortTree := (PL 3 1)
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [T,F,T] t693 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t693
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [T,F] t687 = true := checkShortTree_node_of h688_ok t689_ok t693_ok
private def t694 : ShortTree := (PL 3 1)
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [T,T] t694 = true := rfl
private def t685 : ShortTree := SN (some h686) t687 t694
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [T] t685 = true := checkShortTree_node_of h686_ok t687_ok t694_ok
private def t683 : ShortTree := SN none t684 t685
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_2582 2 T [] t683 = true := checkShortTree_node_of rfl t684_ok t685_ok
private theorem st_2582_ok : ∃ st mv, certSigmaS10Tbl.get 2582 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2582) (mv := MF 2 T (LS (SW 3212 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t683) rfl (checkSigmaMove_freeze_of rfl rfl t683_ok)

private def sl8 : List SigmaMove := [
  (MF 1 F (LS (SW 3213 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) (PR 3 2))) (PR 4 0))),
  (MF 1 F (LS (SW 3214 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) (PR 3 2))) (PR 4 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2583 sl8 = true := rfl

private def st_2585 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] [])] 3)
private def h697 : HereWit := (DF 7)
private theorem h697_ok : checkHereWit certSigmaS10Tbl st_2585 2 [F] h697 = true := rfl
private def h699 : HereWit := (DF 7)
private theorem h699_ok : checkHereWit certSigmaS10Tbl st_2585 2 [F,F] h699 = true := rfl
private def t700 : ShortTree := PF
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [F,F,F] t700 = true := rfl
private def h702 : HereWit := (DF 7)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_2585 2 [T,F,F] h702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 3216 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF))) PF) PF))) PF)
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [F,T,F,F] t703 = true := rfl
private def t704 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2567 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 3)) (SN (some (HS (SW 2576 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [T,T,F,F] t704 = true := rfl
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [T,F,F] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def t698 : ShortTree := SN (some h699) t700 t701
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [F,F] t698 = true := checkShortTree_node_of h699_ok t700_ok t701_ok
private def t705 : ShortTree := (PR 7 0)
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [T,F] t705 = true := rfl
private def t696 : ShortTree := SN (some h697) t698 t705
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [F] t696 = true := checkShortTree_node_of h697_ok t698_ok t705_ok
private def t706 : ShortTree := (PR 7 0)
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [T] t706 = true := rfl
private def t695 : ShortTree := SN none t696 t706
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2585 2 F [] t695 = true := checkShortTree_node_of rfl t696_ok t706_ok
private theorem st_2585_ok : ∃ st mv, certSigmaS10Tbl.get 2585 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2585) (mv := MF 2 F (LS (SW 3215 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t695) rfl (checkSigmaMove_freeze_of rfl rfl t695_ok)

private def st_2586 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] [])] 1)
private def h709 : HereWit := (DF 4)
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_2586 1 [F] h709 = true := rfl
private def h711 : HereWit := (DF 4)
private theorem h711_ok : checkHereWit certSigmaS10Tbl st_2586 1 [F,F] h711 = true := rfl
private def t712 : ShortTree := PF
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [F,F,F] t712 = true := rfl
private def h714 : HereWit := (DF 4)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_2586 1 [T,F,F] h714 = true := rfl
private def t715 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 3218 0 0 0 0 [4,0,1,3,2]))) PF))) PF) PF))) PF)
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [F,T,F,F] t715 = true := rfl
private def t716 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [T,T,F,F] t716 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t716
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [T,F,F] t713 = true := checkShortTree_node_of h714_ok t715_ok t716_ok
private def t710 : ShortTree := SN (some h711) t712 t713
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [F,F] t710 = true := checkShortTree_node_of h711_ok t712_ok t713_ok
private def t717 : ShortTree := (PR 4 0)
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [T,F] t717 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t717
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [F] t708 = true := checkShortTree_node_of h709_ok t710_ok t717_ok
private def t718 : ShortTree := (PR 4 0)
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [T] t718 = true := rfl
private def t707 : ShortTree := SN none t708 t718
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_2586 1 F [] t707 = true := checkShortTree_node_of rfl t708_ok t718_ok
private theorem st_2586_ok : ∃ st mv, certSigmaS10Tbl.get 2586 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2586) (mv := MF 1 F (LS (SW 3217 1 0 0 0 [4,5,7,6,0,3,1,2])) t707) rfl (checkSigmaMove_freeze_of rfl rfl t707_ok)

private def sl9 : List SigmaMove := [
  (MF 1 T (LS (SW 3219 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2587 sl9 = true := rfl

private def st_2588 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] [])] 3)
private def h721 : HereWit := (DF 7)
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_2588 2 [F] h721 = true := rfl
private def h723 : HereWit := (DF 7)
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_2588 2 [F,F] h723 = true := rfl
private def t724 : ShortTree := PF
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [F,F,F] t724 = true := rfl
private def h726 : HereWit := (DF 7)
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_2588 2 [T,F,F] h726 = true := rfl
private def t727 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3221 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 2579 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF))) PF) PF))) PF)
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [F,T,F,F] t727 = true := rfl
private def t728 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2569 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [T,T,F,F] t728 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t728
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [T,F,F] t725 = true := checkShortTree_node_of h726_ok t727_ok t728_ok
private def t722 : ShortTree := SN (some h723) t724 t725
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [F,F] t722 = true := checkShortTree_node_of h723_ok t724_ok t725_ok
private def t729 : ShortTree := (PR 7 0)
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [T,F] t729 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t729
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [F] t720 = true := checkShortTree_node_of h721_ok t722_ok t729_ok
private def t730 : ShortTree := (PR 7 0)
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [T] t730 = true := rfl
private def t719 : ShortTree := SN none t720 t730
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_2588 2 F [] t719 = true := checkShortTree_node_of rfl t720_ok t730_ok
private theorem st_2588_ok : ∃ st mv, certSigmaS10Tbl.get 2588 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2588) (mv := MF 2 F (LS (SW 3220 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t719) rfl (checkSigmaMove_freeze_of rfl rfl t719_ok)

private def st_2589 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h733 : HereWit := (DF 4)
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_2589 1 [F] h733 = true := rfl
private def h735 : HereWit := (DF 4)
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_2589 1 [F,F] h735 = true := rfl
private def t736 : ShortTree := PF
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [F,F,F] t736 = true := rfl
private def h738 : HereWit := (DF 4)
private theorem h738_ok : checkHereWit certSigmaS10Tbl st_2589 1 [T,F,F] h738 = true := rfl
private def t739 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [F,T,F,F] t739 = true := rfl
private def t740 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3193 0 0 0 0 [4,0,3,1,2]))) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [T,T,F,F] t740 = true := rfl
private def t737 : ShortTree := SN (some h738) t739 t740
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [T,F,F] t737 = true := checkShortTree_node_of h738_ok t739_ok t740_ok
private def t734 : ShortTree := SN (some h735) t736 t737
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [F,F] t734 = true := checkShortTree_node_of h735_ok t736_ok t737_ok
private def t741 : ShortTree := (PR 4 0)
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [T,F] t741 = true := rfl
private def t732 : ShortTree := SN (some h733) t734 t741
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [F] t732 = true := checkShortTree_node_of h733_ok t734_ok t741_ok
private def t742 : ShortTree := (PR 4 0)
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [T] t742 = true := rfl
private def t731 : ShortTree := SN none t732 t742
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2589 1 F [] t731 = true := checkShortTree_node_of rfl t732_ok t742_ok
private theorem st_2589_ok : ∃ st mv, certSigmaS10Tbl.get 2589 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2589) (mv := MF 1 F (LS (SW 3222 1 0 0 0 [4,5,7,6,0,3,1,2])) t731) rfl (checkSigmaMove_freeze_of rfl rfl t731_ok)

private def st_2590 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] [])] 1)
private def h745 : HereWit := (DF 4)
private theorem h745_ok : checkHereWit certSigmaS10Tbl st_2590 1 [F] h745 = true := rfl
private def h747 : HereWit := (DF 4)
private theorem h747_ok : checkHereWit certSigmaS10Tbl st_2590 1 [F,F] h747 = true := rfl
private def t748 : ShortTree := PF
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [F,F,F] t748 = true := rfl
private def h750 : HereWit := (DF 4)
private theorem h750_ok : checkHereWit certSigmaS10Tbl st_2590 1 [T,F,F] h750 = true := rfl
private def t751 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3224 0 0 0 0 [4,0,1,3,2]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 3209 0 0 0 0 [4,0,1,3,2]))) PF))) PF) PF))) PF)
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [F,T,F,F] t751 = true := rfl
private def t752 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [T,T,F,F] t752 = true := rfl
private def t749 : ShortTree := SN (some h750) t751 t752
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [T,F,F] t749 = true := checkShortTree_node_of h750_ok t751_ok t752_ok
private def t746 : ShortTree := SN (some h747) t748 t749
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [F,F] t746 = true := checkShortTree_node_of h747_ok t748_ok t749_ok
private def t753 : ShortTree := (PR 4 0)
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [T,F] t753 = true := rfl
private def t744 : ShortTree := SN (some h745) t746 t753
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [F] t744 = true := checkShortTree_node_of h745_ok t746_ok t753_ok
private def t754 : ShortTree := (PR 4 0)
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [T] t754 = true := rfl
private def t743 : ShortTree := SN none t744 t754
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2590 1 F [] t743 = true := checkShortTree_node_of rfl t744_ok t754_ok
private theorem st_2590_ok : ∃ st mv, certSigmaS10Tbl.get 2590 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2590) (mv := MF 1 F (LS (SW 3223 1 0 0 0 [4,5,7,6,0,3,1,2])) t743) rfl (checkSigmaMove_freeze_of rfl rfl t743_ok)

private def st_2591 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def t755 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3226 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_2591 2 F [] t755 = true := rfl
private theorem st_2591_ok : ∃ st mv, certSigmaS10Tbl.get 2591 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2591) (mv := MF 2 F (LS (SW 3225 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t755) rfl (checkSigmaMove_freeze_of rfl rfl t755_ok)

private def sl10 : List SigmaMove := [
  (MF 1 F (LS (SW 3227 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2592 sl10 = true := rfl

theorem sigmaS10P28_ok :
    ∀ i, 2527 ≤ i → i < 2593 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2559
  · 
    by_cases h1 : i < 2543
    · 
      by_cases h2 : i < 2535
      · 
        by_cases h3 : i < 2531
        · 
          by_cases h4 : i < 2529
          · 
            by_cases h5 : i < 2528
            · exact (by omega : 2527 = i) ▸ st_2527_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2529; omega)
          · 
            by_cases h6 : i < 2530
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2530; omega)
            · exact (by omega : 2530 = i) ▸ st_2530_ok
        · 
          by_cases h7 : i < 2533
          · 
            by_cases h8 : i < 2532
            · exact (by omega : 2531 = i) ▸ st_2531_ok
            · exact (by omega : 2532 = i) ▸ st_2532_ok
          · 
            by_cases h9 : i < 2534
            · exact (by omega : 2533 = i) ▸ st_2533_ok
            · exact (by omega : 2534 = i) ▸ st_2534_ok
      · 
        by_cases h10 : i < 2539
        · 
          by_cases h11 : i < 2537
          · 
            by_cases h12 : i < 2536
            · exact (by omega : 2535 = i) ▸ st_2535_ok
            · exact (by omega : 2536 = i) ▸ st_2536_ok
          · 
            by_cases h13 : i < 2538
            · exact (by omega : 2537 = i) ▸ st_2537_ok
            · exact (by omega : 2538 = i) ▸ st_2538_ok
        · 
          by_cases h14 : i < 2541
          · 
            by_cases h15 : i < 2540
            · exact (by omega : 2539 = i) ▸ st_2539_ok
            · exact (by omega : 2540 = i) ▸ st_2540_ok
          · 
            by_cases h16 : i < 2542
            · exact (by omega : 2541 = i) ▸ st_2541_ok
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2543; omega)
    · 
      by_cases h17 : i < 2551
      · 
        by_cases h18 : i < 2547
        · 
          by_cases h19 : i < 2545
          · 
            by_cases h20 : i < 2544
            · exact (by omega : 2543 = i) ▸ st_2543_ok
            · exact (by omega : 2544 = i) ▸ st_2544_ok
          · 
            by_cases h21 : i < 2546
            · exact (by omega : 2545 = i) ▸ st_2545_ok
            · exact (by omega : 2546 = i) ▸ st_2546_ok
        · 
          by_cases h22 : i < 2549
          · 
            by_cases h23 : i < 2548
            · exact (by omega : 2547 = i) ▸ st_2547_ok
            · exact (by omega : 2548 = i) ▸ st_2548_ok
          · 
            by_cases h24 : i < 2550
            · exact (by omega : 2549 = i) ▸ st_2549_ok
            · exact (by omega : 2550 = i) ▸ st_2550_ok
      · 
        by_cases h25 : i < 2555
        · 
          by_cases h26 : i < 2553
          · 
            by_cases h27 : i < 2552
            · exact (by omega : 2551 = i) ▸ st_2551_ok
            · exact (by omega : 2552 = i) ▸ st_2552_ok
          · 
            by_cases h28 : i < 2554
            · exact (by omega : 2553 = i) ▸ st_2553_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2555; omega)
        · 
          by_cases h29 : i < 2557
          · 
            by_cases h30 : i < 2556
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2556; omega)
            · exact (by omega : 2556 = i) ▸ st_2556_ok
          · 
            by_cases h31 : i < 2558
            · exact (by omega : 2557 = i) ▸ st_2557_ok
            · exact (by omega : 2558 = i) ▸ st_2558_ok
  · 
    by_cases h32 : i < 2575
    · 
      by_cases h33 : i < 2567
      · 
        by_cases h34 : i < 2563
        · 
          by_cases h35 : i < 2561
          · 
            by_cases h36 : i < 2560
            · exact (by omega : 2559 = i) ▸ st_2559_ok
            · exact (by omega : 2560 = i) ▸ st_2560_ok
          · 
            by_cases h37 : i < 2562
            · exact (by omega : 2561 = i) ▸ st_2561_ok
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2563; omega)
        · 
          by_cases h38 : i < 2565
          · 
            by_cases h39 : i < 2564
            · exact (by omega : 2563 = i) ▸ st_2563_ok
            · exact (by omega : 2564 = i) ▸ st_2564_ok
          · 
            by_cases h40 : i < 2566
            · exact (by omega : 2565 = i) ▸ st_2565_ok
            · exact (by omega : 2566 = i) ▸ st_2566_ok
      · 
        by_cases h41 : i < 2571
        · 
          by_cases h42 : i < 2569
          · 
            by_cases h43 : i < 2568
            · exact (by omega : 2567 = i) ▸ st_2567_ok
            · exact (by omega : 2568 = i) ▸ st_2568_ok
          · 
            by_cases h44 : i < 2570
            · exact (by omega : 2569 = i) ▸ st_2569_ok
            · exact (by omega : 2570 = i) ▸ st_2570_ok
        · 
          by_cases h45 : i < 2573
          · 
            by_cases h46 : i < 2572
            · exact (by omega : 2571 = i) ▸ st_2571_ok
            · exact (by omega : 2572 = i) ▸ st_2572_ok
          · 
            by_cases h47 : i < 2574
            · exact (by omega : 2573 = i) ▸ st_2573_ok
            · exact (by omega : 2574 = i) ▸ st_2574_ok
    · 
      by_cases h48 : i < 2583
      · 
        by_cases h49 : i < 2579
        · 
          by_cases h50 : i < 2577
          · 
            by_cases h51 : i < 2576
            · exact (by omega : 2575 = i) ▸ st_2575_ok
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2577; omega)
          · 
            by_cases h52 : i < 2578
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2578; omega)
            · exact (by omega : 2578 = i) ▸ st_2578_ok
        · 
          by_cases h53 : i < 2581
          · 
            by_cases h54 : i < 2580
            · exact (by omega : 2579 = i) ▸ st_2579_ok
            · exact (by omega : 2580 = i) ▸ st_2580_ok
          · 
            by_cases h55 : i < 2582
            · exact (by omega : 2581 = i) ▸ st_2581_ok
            · exact (by omega : 2582 = i) ▸ st_2582_ok
      · 
        by_cases h56 : i < 2588
        · 
          by_cases h57 : i < 2586
          · 
            by_cases h58 : i < 2585
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2585; omega)
            · exact (by omega : 2585 = i) ▸ st_2585_ok
          · 
            by_cases h59 : i < 2587
            · exact (by omega : 2586 = i) ▸ st_2586_ok
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2588; omega)
        · 
          by_cases h60 : i < 2590
          · 
            by_cases h61 : i < 2589
            · exact (by omega : 2588 = i) ▸ st_2588_ok
            · exact (by omega : 2589 = i) ▸ st_2589_ok
          · 
            by_cases h62 : i < 2591
            · exact (by omega : 2590 = i) ▸ st_2590_ok
            · 
              by_cases h63 : i < 2592
              · exact (by omega : 2591 = i) ▸ st_2591_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2593; omega)

end SigmaS10P28

end XYXAvoid
