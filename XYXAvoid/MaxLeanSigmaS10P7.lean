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
# Pure-Kernel `W_sigma` Verification Part 7 for `S10` (states 503..503)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P7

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

private def st_503 : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,3,2] [[],[]] [] []),(SF [3,1,3] [[],[]] [] []),(SF [3,2,3] [[],[]] [] [])] 7)
private def h2 : HereWit := (HS (SW 681 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_503 3 [F] h2 = true := rfl
private def h4 : HereWit := (HS (SW 683 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,F] t5 = true := rfl
private def h7_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T]] [] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [2] [] [F,F,T] [F,F,T])] 7)
private def d8_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]
private theorem d8_tl_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 F 1 d8_tl = true := rfl
private def d9 : DesubTree := (BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d9_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setP 1 0) d9 = true := rfl
private def d8_l0 : List DesubTree := d9 :: d8_tl
private theorem d8_l0_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 F 0 d8_l0 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d8 : DesubTree := BP 1 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS10Tbl h7_st A0 d8 = true := checkDesubTree_branchP_of rfl d8_l0_ok
private def h7 : HereWit := HD d8
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T] h7 = true := checkHereWit_deadDesub_of (st' := h7_st) rfl d8_ok
private def h11_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F]] [] []),(SF [1] [] [F,F,T,F] [F,F,T,F]),(SF [2] [] [F,F,T,F] [F,F,T,F])] 7)
private def d12_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]
private theorem d12_tl_ok : checkDesubChildren certSigmaS10Tbl h11_st A0 1 F 1 d12_tl = true := rfl
private def d13 : DesubTree := (BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d13_ok : checkDesubTree certSigmaS10Tbl h11_st (A0.setP 1 0) d13 = true := rfl
private def d12_l0 : List DesubTree := d13 :: d12_tl
private theorem d12_l0_ok : checkDesubChildren certSigmaS10Tbl h11_st A0 1 F 0 d12_l0 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d12 : DesubTree := BP 1 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS10Tbl h11_st A0 d12 = true := checkDesubTree_branchP_of rfl d12_l0_ok
private def h11 : HereWit := HD d12
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F] h11 = true := checkHereWit_deadDesub_of (st' := h11_st) rfl d12_ok
private def h15 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]))
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F] h15 = true := rfl
private def t16 : ShortTree := PF
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,F] t16 = true := rfl
private def h18 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]))
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T] h18 = true := rfl
private def h20 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,F] h20 = true := rfl
private def t21 : ShortTree := PF
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,F] t21 = true := rfl
private def h23_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,F,T]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [2] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T])] 7)
private def d24_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d24_tl_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 7 d24_tl = true := rfl
private def d25_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d25_tl_ok : checkDesubChildren certSigmaS10Tbl h23_st (A0.setS 1 6) 0 F 4 d25_tl = true := rfl
private def d26 : DesubTree := (DG 0 0)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl h23_st ((A0.setS 1 6).setP 0 3) d26 = true := rfl
private def d25_l3 : List DesubTree := d26 :: d25_tl
private theorem d25_l3_ok : checkDesubChildren certSigmaS10Tbl h23_st (A0.setS 1 6) 0 F 3 d25_l3 = true := checkDesubChildren_cons_of d26_ok d25_tl_ok
private def d27 : DesubTree := (DG 0 0)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl h23_st ((A0.setS 1 6).setP 0 2) d27 = true := rfl
private def d25_l2 : List DesubTree := d27 :: d25_l3
private theorem d25_l2_ok : checkDesubChildren certSigmaS10Tbl h23_st (A0.setS 1 6) 0 F 2 d25_l2 = true := checkDesubChildren_cons_of d27_ok d25_l3_ok
private def d28 : DesubTree := (DG 0 0)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl h23_st ((A0.setS 1 6).setP 0 1) d28 = true := rfl
private def d25_l1 : List DesubTree := d28 :: d25_l2
private theorem d25_l1_ok : checkDesubChildren certSigmaS10Tbl h23_st (A0.setS 1 6) 0 F 1 d25_l1 = true := checkDesubChildren_cons_of d28_ok d25_l2_ok
private def d29 : DesubTree := (DG 0 0)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl h23_st ((A0.setS 1 6).setP 0 0) d29 = true := rfl
private def d25_l0 : List DesubTree := d29 :: d25_l1
private theorem d25_l0_ok : checkDesubChildren certSigmaS10Tbl h23_st (A0.setS 1 6) 0 F 0 d25_l0 = true := checkDesubChildren_cons_of d29_ok d25_l1_ok
private def d25 : DesubTree := BP 0 d25_l0
private theorem d25_ok : checkDesubTree certSigmaS10Tbl h23_st (A0.setS 1 6) d25 = true := checkDesubTree_branchP_of rfl d25_l0_ok
private def d24_l6 : List DesubTree := d25 :: d24_tl
private theorem d24_l6_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 6 d24_l6 = true := checkDesubChildren_cons_of d25_ok d24_tl_ok
private def d30 : DesubTree := (DL 8)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h23_st (A0.setS 1 5) d30 = true := rfl
private def d24_l5 : List DesubTree := d30 :: d24_l6
private theorem d24_l5_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 5 d24_l5 = true := checkDesubChildren_cons_of d30_ok d24_l6_ok
private def d31 : DesubTree := (DL 8)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h23_st (A0.setS 1 4) d31 = true := rfl
private def d24_l4 : List DesubTree := d31 :: d24_l5
private theorem d24_l4_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 4 d24_l4 = true := checkDesubChildren_cons_of d31_ok d24_l5_ok
private def d32 : DesubTree := (DL 8)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl h23_st (A0.setS 1 3) d32 = true := rfl
private def d24_l3 : List DesubTree := d32 :: d24_l4
private theorem d24_l3_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 3 d24_l3 = true := checkDesubChildren_cons_of d32_ok d24_l4_ok
private def d33 : DesubTree := (DL 8)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl h23_st (A0.setS 1 2) d33 = true := rfl
private def d24_l2 : List DesubTree := d33 :: d24_l3
private theorem d24_l2_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 2 d24_l2 = true := checkDesubChildren_cons_of d33_ok d24_l3_ok
private def d34 : DesubTree := (DL 8)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl h23_st (A0.setS 1 1) d34 = true := rfl
private def d24_l1 : List DesubTree := d34 :: d24_l2
private theorem d24_l1_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 1 d24_l1 = true := checkDesubChildren_cons_of d34_ok d24_l2_ok
private def d35 : DesubTree := (DL 8)
private theorem d35_ok : checkDesubTree certSigmaS10Tbl h23_st (A0.setS 1 0) d35 = true := rfl
private def d24_l0 : List DesubTree := d35 :: d24_l1
private theorem d24_l0_ok : checkDesubChildren certSigmaS10Tbl h23_st A0 1 T 0 d24_l0 = true := checkDesubChildren_cons_of d35_ok d24_l1_ok
private def d24 : DesubTree := BS 1 d24_l0
private theorem d24_ok : checkDesubTree certSigmaS10Tbl h23_st A0 d24 = true := checkDesubTree_branchS_of rfl d24_l0_ok
private def h23 : HereWit := HD d24
private theorem h23_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,F,T] h23 = true := checkHereWit_deadDesub_of (st' := h23_st) rfl d24_ok
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,F] t36 = true := rfl
private def h38 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h38_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,F,T,T] h38 = true := rfl
private def h40 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]))
private theorem h40_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,F,T,T,F] h40 = true := rfl
private def h42 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]))
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,F,T,T,F,F] h42 = true := rfl
private def t43 : ShortTree := PF
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,T,F,F,F] t43 = true := rfl
private def t44 : ShortTree := (SL (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)])))
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,T,F,F,T] t44 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,T,F,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t45 : ShortTree := PF
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,T,F,T] t45 = true := rfl
private def t39 : ShortTree := SN (some h40) t41 t45
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,T,F] t39 = true := checkShortTree_node_of h40_ok t41_ok t45_ok
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,T,T] t46 = true := rfl
private def t37 : ShortTree := SN (some h38) t39 t46
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T,T] t37 = true := checkShortTree_node_of h38_ok t39_ok t46_ok
private def t22 : ShortTree := SN (some h23) t36 t37
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F,T] t22 = true := checkShortTree_node_of h23_ok t36_ok t37_ok
private def t19 : ShortTree := SN (some h20) t21 t22
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t22_ok
private def h48 : HereWit := (HS (SW 504 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,T] h48 = true := rfl
private def h50 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,T,F] h50 = true := rfl
private def h52_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [2] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F])] 7)
private def d53_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d53_tl_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 7 d53_tl = true := rfl
private def d54_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d54_tl_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 6) 0 F 4 d54_tl = true := rfl
private def d55 : DesubTree := (DG 0 0)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 6).setP 0 3) d55 = true := rfl
private def d54_l3 : List DesubTree := d55 :: d54_tl
private theorem d54_l3_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 6) 0 F 3 d54_l3 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d56 : DesubTree := (DG 0 0)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 6).setP 0 2) d56 = true := rfl
private def d54_l2 : List DesubTree := d56 :: d54_l3
private theorem d54_l2_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 6) 0 F 2 d54_l2 = true := checkDesubChildren_cons_of d56_ok d54_l3_ok
private def d57 : DesubTree := (DG 0 0)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 6).setP 0 1) d57 = true := rfl
private def d54_l1 : List DesubTree := d57 :: d54_l2
private theorem d54_l1_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 6) 0 F 1 d54_l1 = true := checkDesubChildren_cons_of d57_ok d54_l2_ok
private def d58 : DesubTree := (DG 0 0)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setS 1 6).setP 0 0) d58 = true := rfl
private def d54_l0 : List DesubTree := d58 :: d54_l1
private theorem d54_l0_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setS 1 6) 0 F 0 d54_l0 = true := checkDesubChildren_cons_of d58_ok d54_l1_ok
private def d54 : DesubTree := BP 0 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 6) d54 = true := checkDesubTree_branchP_of rfl d54_l0_ok
private def d53_l6 : List DesubTree := d54 :: d53_tl
private theorem d53_l6_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 6 d53_l6 = true := checkDesubChildren_cons_of d54_ok d53_tl_ok
private def d59 : DesubTree := (DL 8)
private theorem d59_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 5) d59 = true := rfl
private def d53_l5 : List DesubTree := d59 :: d53_l6
private theorem d53_l5_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 5 d53_l5 = true := checkDesubChildren_cons_of d59_ok d53_l6_ok
private def d60 : DesubTree := (DL 8)
private theorem d60_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 4) d60 = true := rfl
private def d53_l4 : List DesubTree := d60 :: d53_l5
private theorem d53_l4_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 4 d53_l4 = true := checkDesubChildren_cons_of d60_ok d53_l5_ok
private def d61 : DesubTree := (DL 8)
private theorem d61_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 3) d61 = true := rfl
private def d53_l3 : List DesubTree := d61 :: d53_l4
private theorem d53_l3_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 3 d53_l3 = true := checkDesubChildren_cons_of d61_ok d53_l4_ok
private def d62 : DesubTree := (DL 8)
private theorem d62_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 2) d62 = true := rfl
private def d53_l2 : List DesubTree := d62 :: d53_l3
private theorem d53_l2_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 2 d53_l2 = true := checkDesubChildren_cons_of d62_ok d53_l3_ok
private def d63 : DesubTree := (DL 8)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 1) d63 = true := rfl
private def d53_l1 : List DesubTree := d63 :: d53_l2
private theorem d53_l1_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 1 d53_l1 = true := checkDesubChildren_cons_of d63_ok d53_l2_ok
private def d64 : DesubTree := (DL 8)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setS 1 0) d64 = true := rfl
private def d53_l0 : List DesubTree := d64 :: d53_l1
private theorem d53_l0_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 T 0 d53_l0 = true := checkDesubChildren_cons_of d64_ok d53_l1_ok
private def d53 : DesubTree := BS 1 d53_l0
private theorem d53_ok : checkDesubTree certSigmaS10Tbl h52_st A0 d53 = true := checkDesubTree_branchS_of rfl d53_l0_ok
private def h52 : HereWit := HD d53
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,T,F,F] h52 = true := checkHereWit_deadDesub_of (st' := h52_st) rfl d53_ok
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,F,F] t65 = true := rfl
private def h67 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,T,F,F,T] h67 = true := rfl
private def h69 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h69_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,F,T,T,F,F,T,F] h69 = true := rfl
private def t70 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8)])))
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t70 = true := rfl
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t71 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,F,T,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t72 : ShortTree := PF
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,F,T,T] t72 = true := rfl
private def t66 : ShortTree := SN (some h67) t68 t72
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,F,T] t66 = true := checkShortTree_node_of h67_ok t68_ok t72_ok
private def t51 : ShortTree := SN (some h52) t65 t66
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,F] t51 = true := checkShortTree_node_of h52_ok t65_ok t66_ok
private def t73 : ShortTree := PF
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F,T] t73 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t73
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t73_ok
private def t74 : ShortTree := PF
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T,T] t74 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t74
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T,T] t47 = true := checkShortTree_node_of h48_ok t49_ok t74_ok
private def t17 : ShortTree := SN (some h18) t19 t47
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F,T] t17 = true := checkShortTree_node_of h18_ok t19_ok t47_ok
private def t14 : ShortTree := SN (some h15) t16 t17
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,F] t14 = true := checkShortTree_node_of h15_ok t16_ok t17_ok
private def h76_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T]] [] []),(SF [1] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [2] [] [F,F,T,F,T] [F,F,T,F,T])] 7)
private def d77_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d77_tl_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 7 d77_tl = true := rfl
private def d78_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d78_tl_ok : checkDesubChildren certSigmaS10Tbl h76_st (A0.setS 1 6) 0 F 4 d78_tl = true := rfl
private def d79 : DesubTree := (DG 0 0)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl h76_st ((A0.setS 1 6).setP 0 3) d79 = true := rfl
private def d78_l3 : List DesubTree := d79 :: d78_tl
private theorem d78_l3_ok : checkDesubChildren certSigmaS10Tbl h76_st (A0.setS 1 6) 0 F 3 d78_l3 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d80 : DesubTree := (DG 0 0)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl h76_st ((A0.setS 1 6).setP 0 2) d80 = true := rfl
private def d78_l2 : List DesubTree := d80 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS10Tbl h76_st (A0.setS 1 6) 0 F 2 d78_l2 = true := checkDesubChildren_cons_of d80_ok d78_l3_ok
private def d81 : DesubTree := (DG 0 0)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl h76_st ((A0.setS 1 6).setP 0 1) d81 = true := rfl
private def d78_l1 : List DesubTree := d81 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS10Tbl h76_st (A0.setS 1 6) 0 F 1 d78_l1 = true := checkDesubChildren_cons_of d81_ok d78_l2_ok
private def d82 : DesubTree := (DG 0 0)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl h76_st ((A0.setS 1 6).setP 0 0) d82 = true := rfl
private def d78_l0 : List DesubTree := d82 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS10Tbl h76_st (A0.setS 1 6) 0 F 0 d78_l0 = true := checkDesubChildren_cons_of d82_ok d78_l1_ok
private def d78 : DesubTree := BP 0 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS10Tbl h76_st (A0.setS 1 6) d78 = true := checkDesubTree_branchP_of rfl d78_l0_ok
private def d77_l6 : List DesubTree := d78 :: d77_tl
private theorem d77_l6_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 6 d77_l6 = true := checkDesubChildren_cons_of d78_ok d77_tl_ok
private def d83 : DesubTree := (DL 8)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl h76_st (A0.setS 1 5) d83 = true := rfl
private def d77_l5 : List DesubTree := d83 :: d77_l6
private theorem d77_l5_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 5 d77_l5 = true := checkDesubChildren_cons_of d83_ok d77_l6_ok
private def d84 : DesubTree := (DL 8)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl h76_st (A0.setS 1 4) d84 = true := rfl
private def d77_l4 : List DesubTree := d84 :: d77_l5
private theorem d77_l4_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 4 d77_l4 = true := checkDesubChildren_cons_of d84_ok d77_l5_ok
private def d85 : DesubTree := (DL 8)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl h76_st (A0.setS 1 3) d85 = true := rfl
private def d77_l3 : List DesubTree := d85 :: d77_l4
private theorem d77_l3_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 3 d77_l3 = true := checkDesubChildren_cons_of d85_ok d77_l4_ok
private def d86 : DesubTree := (DL 8)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl h76_st (A0.setS 1 2) d86 = true := rfl
private def d77_l2 : List DesubTree := d86 :: d77_l3
private theorem d77_l2_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 2 d77_l2 = true := checkDesubChildren_cons_of d86_ok d77_l3_ok
private def d87 : DesubTree := (DL 8)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl h76_st (A0.setS 1 1) d87 = true := rfl
private def d77_l1 : List DesubTree := d87 :: d77_l2
private theorem d77_l1_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 1 d77_l1 = true := checkDesubChildren_cons_of d87_ok d77_l2_ok
private def d88 : DesubTree := (DL 8)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl h76_st (A0.setS 1 0) d88 = true := rfl
private def d77_l0 : List DesubTree := d88 :: d77_l1
private theorem d77_l0_ok : checkDesubChildren certSigmaS10Tbl h76_st A0 1 T 0 d77_l0 = true := checkDesubChildren_cons_of d88_ok d77_l1_ok
private def d77 : DesubTree := BS 1 d77_l0
private theorem d77_ok : checkDesubTree certSigmaS10Tbl h76_st A0 d77 = true := checkDesubTree_branchS_of rfl d77_l0_ok
private def h76 : HereWit := HD d77
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T] h76 = true := checkHereWit_deadDesub_of (st' := h76_st) rfl d77_ok
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,F] t89 = true := rfl
private def h91 : HereWit := (HS (SW 505 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T] h91 = true := rfl
private def h93 : HereWit := (HD (BP 1 [(BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F] h93 = true := rfl
private def h95 : HereWit := (HD (BP 1 [(BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h95_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F,F] h95 = true := rfl
private def t96 : ShortTree := PF
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,F] t96 = true := rfl
private def h98 : HereWit := (HD (BP 1 [(BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F,F,T] h98 = true := rfl
private def h100 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h100_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F,F,T,F] h100 = true := rfl
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,F,F] t101 = true := rfl
private def h103_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T])] 7)
private def d104_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d104_tl_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 7 d104_tl = true := rfl
private def d105_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d105_tl_ok : checkDesubChildren certSigmaS10Tbl h103_st (A0.setS 1 6) 0 F 4 d105_tl = true := rfl
private def d106 : DesubTree := (DG 0 0)
private theorem d106_ok : checkDesubTree certSigmaS10Tbl h103_st ((A0.setS 1 6).setP 0 3) d106 = true := rfl
private def d105_l3 : List DesubTree := d106 :: d105_tl
private theorem d105_l3_ok : checkDesubChildren certSigmaS10Tbl h103_st (A0.setS 1 6) 0 F 3 d105_l3 = true := checkDesubChildren_cons_of d106_ok d105_tl_ok
private def d107 : DesubTree := (DG 0 0)
private theorem d107_ok : checkDesubTree certSigmaS10Tbl h103_st ((A0.setS 1 6).setP 0 2) d107 = true := rfl
private def d105_l2 : List DesubTree := d107 :: d105_l3
private theorem d105_l2_ok : checkDesubChildren certSigmaS10Tbl h103_st (A0.setS 1 6) 0 F 2 d105_l2 = true := checkDesubChildren_cons_of d107_ok d105_l3_ok
private def d108 : DesubTree := (DG 0 0)
private theorem d108_ok : checkDesubTree certSigmaS10Tbl h103_st ((A0.setS 1 6).setP 0 1) d108 = true := rfl
private def d105_l1 : List DesubTree := d108 :: d105_l2
private theorem d105_l1_ok : checkDesubChildren certSigmaS10Tbl h103_st (A0.setS 1 6) 0 F 1 d105_l1 = true := checkDesubChildren_cons_of d108_ok d105_l2_ok
private def d109 : DesubTree := (DG 0 0)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl h103_st ((A0.setS 1 6).setP 0 0) d109 = true := rfl
private def d105_l0 : List DesubTree := d109 :: d105_l1
private theorem d105_l0_ok : checkDesubChildren certSigmaS10Tbl h103_st (A0.setS 1 6) 0 F 0 d105_l0 = true := checkDesubChildren_cons_of d109_ok d105_l1_ok
private def d105 : DesubTree := BP 0 d105_l0
private theorem d105_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setS 1 6) d105 = true := checkDesubTree_branchP_of rfl d105_l0_ok
private def d104_l6 : List DesubTree := d105 :: d104_tl
private theorem d104_l6_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 6 d104_l6 = true := checkDesubChildren_cons_of d105_ok d104_tl_ok
private def d110 : DesubTree := (DL 8)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setS 1 5) d110 = true := rfl
private def d104_l5 : List DesubTree := d110 :: d104_l6
private theorem d104_l5_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 5 d104_l5 = true := checkDesubChildren_cons_of d110_ok d104_l6_ok
private def d111 : DesubTree := (DL 8)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setS 1 4) d111 = true := rfl
private def d104_l4 : List DesubTree := d111 :: d104_l5
private theorem d104_l4_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 4 d104_l4 = true := checkDesubChildren_cons_of d111_ok d104_l5_ok
private def d112 : DesubTree := (DL 8)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setS 1 3) d112 = true := rfl
private def d104_l3 : List DesubTree := d112 :: d104_l4
private theorem d104_l3_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 3 d104_l3 = true := checkDesubChildren_cons_of d112_ok d104_l4_ok
private def d113 : DesubTree := (DL 8)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setS 1 2) d113 = true := rfl
private def d104_l2 : List DesubTree := d113 :: d104_l3
private theorem d104_l2_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 2 d104_l2 = true := checkDesubChildren_cons_of d113_ok d104_l3_ok
private def d114 : DesubTree := (DL 8)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setS 1 1) d114 = true := rfl
private def d104_l1 : List DesubTree := d114 :: d104_l2
private theorem d104_l1_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 1 d104_l1 = true := checkDesubChildren_cons_of d114_ok d104_l2_ok
private def d115 : DesubTree := (DL 8)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setS 1 0) d115 = true := rfl
private def d104_l0 : List DesubTree := d115 :: d104_l1
private theorem d104_l0_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 1 T 0 d104_l0 = true := checkDesubChildren_cons_of d115_ok d104_l1_ok
private def d104 : DesubTree := BS 1 d104_l0
private theorem d104_ok : checkDesubTree certSigmaS10Tbl h103_st A0 d104 = true := checkDesubTree_branchS_of rfl d104_l0_ok
private def h103 : HereWit := HD d104
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F,F,T,F,T] h103 = true := checkHereWit_deadDesub_of (st' := h103_st) rfl d104_ok
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,F,T,F] t116 = true := rfl
private def t117 : ShortTree := (SL (HS (SW 506 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,F,T,T] t117 = true := rfl
private def t102 : ShortTree := SN (some h103) t116 t117
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,F,T] t102 = true := checkShortTree_node_of h103_ok t116_ok t117_ok
private def t99 : ShortTree := SN (some h100) t101 t102
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,F] t99 = true := checkShortTree_node_of h100_ok t101_ok t102_ok
private def h119 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F,F,T,T] h119 = true := rfl
private def h121 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h121_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F,F,T,T,F] h121 = true := rfl
private def h123_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d124_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 7 d124_tl = true := rfl
private def d125_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d125_tl_ok : checkDesubChildren certSigmaS10Tbl h123_st (A0.setS 1 6) 0 F 4 d125_tl = true := rfl
private def d126 : DesubTree := (DG 0 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl h123_st ((A0.setS 1 6).setP 0 3) d126 = true := rfl
private def d125_l3 : List DesubTree := d126 :: d125_tl
private theorem d125_l3_ok : checkDesubChildren certSigmaS10Tbl h123_st (A0.setS 1 6) 0 F 3 d125_l3 = true := checkDesubChildren_cons_of d126_ok d125_tl_ok
private def d127 : DesubTree := (DG 0 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl h123_st ((A0.setS 1 6).setP 0 2) d127 = true := rfl
private def d125_l2 : List DesubTree := d127 :: d125_l3
private theorem d125_l2_ok : checkDesubChildren certSigmaS10Tbl h123_st (A0.setS 1 6) 0 F 2 d125_l2 = true := checkDesubChildren_cons_of d127_ok d125_l3_ok
private def d128 : DesubTree := (DG 0 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl h123_st ((A0.setS 1 6).setP 0 1) d128 = true := rfl
private def d125_l1 : List DesubTree := d128 :: d125_l2
private theorem d125_l1_ok : checkDesubChildren certSigmaS10Tbl h123_st (A0.setS 1 6) 0 F 1 d125_l1 = true := checkDesubChildren_cons_of d128_ok d125_l2_ok
private def d129 : DesubTree := (DG 0 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl h123_st ((A0.setS 1 6).setP 0 0) d129 = true := rfl
private def d125_l0 : List DesubTree := d129 :: d125_l1
private theorem d125_l0_ok : checkDesubChildren certSigmaS10Tbl h123_st (A0.setS 1 6) 0 F 0 d125_l0 = true := checkDesubChildren_cons_of d129_ok d125_l1_ok
private def d125 : DesubTree := BP 0 d125_l0
private theorem d125_ok : checkDesubTree certSigmaS10Tbl h123_st (A0.setS 1 6) d125 = true := checkDesubTree_branchP_of rfl d125_l0_ok
private def d124_l6 : List DesubTree := d125 :: d124_tl
private theorem d124_l6_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 6 d124_l6 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d130 : DesubTree := (DL 8)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl h123_st (A0.setS 1 5) d130 = true := rfl
private def d124_l5 : List DesubTree := d130 :: d124_l6
private theorem d124_l5_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 5 d124_l5 = true := checkDesubChildren_cons_of d130_ok d124_l6_ok
private def d131 : DesubTree := (DL 8)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl h123_st (A0.setS 1 4) d131 = true := rfl
private def d124_l4 : List DesubTree := d131 :: d124_l5
private theorem d124_l4_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 4 d124_l4 = true := checkDesubChildren_cons_of d131_ok d124_l5_ok
private def d132 : DesubTree := (DL 8)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl h123_st (A0.setS 1 3) d132 = true := rfl
private def d124_l3 : List DesubTree := d132 :: d124_l4
private theorem d124_l3_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 3 d124_l3 = true := checkDesubChildren_cons_of d132_ok d124_l4_ok
private def d133 : DesubTree := (DL 8)
private theorem d133_ok : checkDesubTree certSigmaS10Tbl h123_st (A0.setS 1 2) d133 = true := rfl
private def d124_l2 : List DesubTree := d133 :: d124_l3
private theorem d124_l2_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 2 d124_l2 = true := checkDesubChildren_cons_of d133_ok d124_l3_ok
private def d134 : DesubTree := (DL 8)
private theorem d134_ok : checkDesubTree certSigmaS10Tbl h123_st (A0.setS 1 1) d134 = true := rfl
private def d124_l1 : List DesubTree := d134 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 1 d124_l1 = true := checkDesubChildren_cons_of d134_ok d124_l2_ok
private def d135 : DesubTree := (DL 8)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl h123_st (A0.setS 1 0) d135 = true := rfl
private def d124_l0 : List DesubTree := d135 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS10Tbl h123_st A0 1 T 0 d124_l0 = true := checkDesubChildren_cons_of d135_ok d124_l1_ok
private def d124 : DesubTree := BS 1 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS10Tbl h123_st A0 d124 = true := checkDesubTree_branchS_of rfl d124_l0_ok
private def h123 : HereWit := HD d124
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,F,T,T,F,F,T,T,F,F] h123 = true := checkHereWit_deadDesub_of (st' := h123_st) rfl d124_ok
private def t122 : ShortTree := SL h123
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,T,F,F] t122 = true := checkShortTree_leaf_of rfl h123_ok
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,T,F,T] t136 = true := rfl
private def t120 : ShortTree := SN (some h121) t122 t136
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,T,F] t120 = true := checkShortTree_node_of h121_ok t122_ok t136_ok
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,T,T] t137 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t137
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T,T] t118 = true := checkShortTree_node_of h119_ok t120_ok t137_ok
private def t97 : ShortTree := SN (some h98) t99 t118
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F,T] t97 = true := checkShortTree_node_of h98_ok t99_ok t118_ok
private def t94 : ShortTree := SN (some h95) t96 t97
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,F] t94 = true := checkShortTree_node_of h95_ok t96_ok t97_ok
private def t138 : ShortTree := PF
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F,T] t138 = true := rfl
private def t92 : ShortTree := SN (some h93) t94 t138
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t138_ok
private def t139 : ShortTree := PF
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T,T] t139 = true := rfl
private def t90 : ShortTree := SN (some h91) t92 t139
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T,T] t90 = true := checkShortTree_node_of h91_ok t92_ok t139_ok
private def t75 : ShortTree := SN (some h76) t89 t90
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F,T] t75 = true := checkShortTree_node_of h76_ok t89_ok t90_ok
private def t10 : ShortTree := SN (some h11) t14 t75
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,F] t10 = true := checkShortTree_node_of h11_ok t14_ok t75_ok
private def h141 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T] h141 = true := rfl
private def h143 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F] h143 = true := rfl
private def h145_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F]] [] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F,F])] 7)
private def d146_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d146_tl_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 7 d146_tl = true := rfl
private def d147_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d147_tl_ok : checkDesubChildren certSigmaS10Tbl h145_st (A0.setS 1 6) 0 F 4 d147_tl = true := rfl
private def d148 : DesubTree := (DG 0 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl h145_st ((A0.setS 1 6).setP 0 3) d148 = true := rfl
private def d147_l3 : List DesubTree := d148 :: d147_tl
private theorem d147_l3_ok : checkDesubChildren certSigmaS10Tbl h145_st (A0.setS 1 6) 0 F 3 d147_l3 = true := checkDesubChildren_cons_of d148_ok d147_tl_ok
private def d149 : DesubTree := (DG 0 0)
private theorem d149_ok : checkDesubTree certSigmaS10Tbl h145_st ((A0.setS 1 6).setP 0 2) d149 = true := rfl
private def d147_l2 : List DesubTree := d149 :: d147_l3
private theorem d147_l2_ok : checkDesubChildren certSigmaS10Tbl h145_st (A0.setS 1 6) 0 F 2 d147_l2 = true := checkDesubChildren_cons_of d149_ok d147_l3_ok
private def d150 : DesubTree := (DG 0 0)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl h145_st ((A0.setS 1 6).setP 0 1) d150 = true := rfl
private def d147_l1 : List DesubTree := d150 :: d147_l2
private theorem d147_l1_ok : checkDesubChildren certSigmaS10Tbl h145_st (A0.setS 1 6) 0 F 1 d147_l1 = true := checkDesubChildren_cons_of d150_ok d147_l2_ok
private def d151 : DesubTree := (DG 0 0)
private theorem d151_ok : checkDesubTree certSigmaS10Tbl h145_st ((A0.setS 1 6).setP 0 0) d151 = true := rfl
private def d147_l0 : List DesubTree := d151 :: d147_l1
private theorem d147_l0_ok : checkDesubChildren certSigmaS10Tbl h145_st (A0.setS 1 6) 0 F 0 d147_l0 = true := checkDesubChildren_cons_of d151_ok d147_l1_ok
private def d147 : DesubTree := BP 0 d147_l0
private theorem d147_ok : checkDesubTree certSigmaS10Tbl h145_st (A0.setS 1 6) d147 = true := checkDesubTree_branchP_of rfl d147_l0_ok
private def d146_l6 : List DesubTree := d147 :: d146_tl
private theorem d146_l6_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 6 d146_l6 = true := checkDesubChildren_cons_of d147_ok d146_tl_ok
private def d152 : DesubTree := (DL 8)
private theorem d152_ok : checkDesubTree certSigmaS10Tbl h145_st (A0.setS 1 5) d152 = true := rfl
private def d146_l5 : List DesubTree := d152 :: d146_l6
private theorem d146_l5_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 5 d146_l5 = true := checkDesubChildren_cons_of d152_ok d146_l6_ok
private def d153 : DesubTree := (DL 8)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl h145_st (A0.setS 1 4) d153 = true := rfl
private def d146_l4 : List DesubTree := d153 :: d146_l5
private theorem d146_l4_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 4 d146_l4 = true := checkDesubChildren_cons_of d153_ok d146_l5_ok
private def d154 : DesubTree := (DL 8)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl h145_st (A0.setS 1 3) d154 = true := rfl
private def d146_l3 : List DesubTree := d154 :: d146_l4
private theorem d146_l3_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 3 d146_l3 = true := checkDesubChildren_cons_of d154_ok d146_l4_ok
private def d155 : DesubTree := (DL 8)
private theorem d155_ok : checkDesubTree certSigmaS10Tbl h145_st (A0.setS 1 2) d155 = true := rfl
private def d146_l2 : List DesubTree := d155 :: d146_l3
private theorem d146_l2_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 2 d146_l2 = true := checkDesubChildren_cons_of d155_ok d146_l3_ok
private def d156 : DesubTree := (DL 8)
private theorem d156_ok : checkDesubTree certSigmaS10Tbl h145_st (A0.setS 1 1) d156 = true := rfl
private def d146_l1 : List DesubTree := d156 :: d146_l2
private theorem d146_l1_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 1 d146_l1 = true := checkDesubChildren_cons_of d156_ok d146_l2_ok
private def d157 : DesubTree := (DL 8)
private theorem d157_ok : checkDesubTree certSigmaS10Tbl h145_st (A0.setS 1 0) d157 = true := rfl
private def d146_l0 : List DesubTree := d157 :: d146_l1
private theorem d146_l0_ok : checkDesubChildren certSigmaS10Tbl h145_st A0 1 T 0 d146_l0 = true := checkDesubChildren_cons_of d157_ok d146_l1_ok
private def d146 : DesubTree := BS 1 d146_l0
private theorem d146_ok : checkDesubTree certSigmaS10Tbl h145_st A0 d146 = true := checkDesubTree_branchS_of rfl d146_l0_ok
private def h145 : HereWit := HD d146
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F] h145 = true := checkHereWit_deadDesub_of (st' := h145_st) rfl d146_ok
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,F] t158 = true := rfl
private def h160 : HereWit := (HS (SW 507 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F,T] h160 = true := rfl
private def h162 : HereWit := (HD (BP 1 [(BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h162_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F,T,F] h162 = true := rfl
private def h164 : HereWit := (HD (BP 1 [(BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F,T,F,F] h164 = true := rfl
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,F] t165 = true := rfl
private def h167 : HereWit := (HD (BP 1 [(BS 0 [(BP 2 [(BS 1 [(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F,T,F,F,T] h167 = true := rfl
private def h169 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h169_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F,T,F,F,T,F] h169 = true := rfl
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,T,F,F] t170 = true := rfl
private def h172_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d173_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d173_tl_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 7 d173_tl = true := rfl
private def d174_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d174_tl_ok : checkDesubChildren certSigmaS10Tbl h172_st (A0.setS 1 6) 0 F 4 d174_tl = true := rfl
private def d175 : DesubTree := (DG 0 0)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl h172_st ((A0.setS 1 6).setP 0 3) d175 = true := rfl
private def d174_l3 : List DesubTree := d175 :: d174_tl
private theorem d174_l3_ok : checkDesubChildren certSigmaS10Tbl h172_st (A0.setS 1 6) 0 F 3 d174_l3 = true := checkDesubChildren_cons_of d175_ok d174_tl_ok
private def d176 : DesubTree := (DG 0 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl h172_st ((A0.setS 1 6).setP 0 2) d176 = true := rfl
private def d174_l2 : List DesubTree := d176 :: d174_l3
private theorem d174_l2_ok : checkDesubChildren certSigmaS10Tbl h172_st (A0.setS 1 6) 0 F 2 d174_l2 = true := checkDesubChildren_cons_of d176_ok d174_l3_ok
private def d177 : DesubTree := (DG 0 0)
private theorem d177_ok : checkDesubTree certSigmaS10Tbl h172_st ((A0.setS 1 6).setP 0 1) d177 = true := rfl
private def d174_l1 : List DesubTree := d177 :: d174_l2
private theorem d174_l1_ok : checkDesubChildren certSigmaS10Tbl h172_st (A0.setS 1 6) 0 F 1 d174_l1 = true := checkDesubChildren_cons_of d177_ok d174_l2_ok
private def d178 : DesubTree := (DG 0 0)
private theorem d178_ok : checkDesubTree certSigmaS10Tbl h172_st ((A0.setS 1 6).setP 0 0) d178 = true := rfl
private def d174_l0 : List DesubTree := d178 :: d174_l1
private theorem d174_l0_ok : checkDesubChildren certSigmaS10Tbl h172_st (A0.setS 1 6) 0 F 0 d174_l0 = true := checkDesubChildren_cons_of d178_ok d174_l1_ok
private def d174 : DesubTree := BP 0 d174_l0
private theorem d174_ok : checkDesubTree certSigmaS10Tbl h172_st (A0.setS 1 6) d174 = true := checkDesubTree_branchP_of rfl d174_l0_ok
private def d173_l6 : List DesubTree := d174 :: d173_tl
private theorem d173_l6_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 6 d173_l6 = true := checkDesubChildren_cons_of d174_ok d173_tl_ok
private def d179 : DesubTree := (DL 8)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl h172_st (A0.setS 1 5) d179 = true := rfl
private def d173_l5 : List DesubTree := d179 :: d173_l6
private theorem d173_l5_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 5 d173_l5 = true := checkDesubChildren_cons_of d179_ok d173_l6_ok
private def d180 : DesubTree := (DL 8)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl h172_st (A0.setS 1 4) d180 = true := rfl
private def d173_l4 : List DesubTree := d180 :: d173_l5
private theorem d173_l4_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 4 d173_l4 = true := checkDesubChildren_cons_of d180_ok d173_l5_ok
private def d181 : DesubTree := (DL 8)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl h172_st (A0.setS 1 3) d181 = true := rfl
private def d173_l3 : List DesubTree := d181 :: d173_l4
private theorem d173_l3_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 3 d173_l3 = true := checkDesubChildren_cons_of d181_ok d173_l4_ok
private def d182 : DesubTree := (DL 8)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl h172_st (A0.setS 1 2) d182 = true := rfl
private def d173_l2 : List DesubTree := d182 :: d173_l3
private theorem d173_l2_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 2 d173_l2 = true := checkDesubChildren_cons_of d182_ok d173_l3_ok
private def d183 : DesubTree := (DL 8)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl h172_st (A0.setS 1 1) d183 = true := rfl
private def d173_l1 : List DesubTree := d183 :: d173_l2
private theorem d173_l1_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 1 d173_l1 = true := checkDesubChildren_cons_of d183_ok d173_l2_ok
private def d184 : DesubTree := (DL 8)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl h172_st (A0.setS 1 0) d184 = true := rfl
private def d173_l0 : List DesubTree := d184 :: d173_l1
private theorem d173_l0_ok : checkDesubChildren certSigmaS10Tbl h172_st A0 1 T 0 d173_l0 = true := checkDesubChildren_cons_of d184_ok d173_l1_ok
private def d173 : DesubTree := BS 1 d173_l0
private theorem d173_ok : checkDesubTree certSigmaS10Tbl h172_st A0 d173 = true := checkDesubTree_branchS_of rfl d173_l0_ok
private def h172 : HereWit := HD d173
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F,T,F,F,T,F,T] h172 = true := checkHereWit_deadDesub_of (st' := h172_st) rfl d173_ok
private def t171 : ShortTree := SL h172
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,T,F,T] t171 = true := checkShortTree_leaf_of rfl h172_ok
private def t168 : ShortTree := SN (some h169) t170 t171
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,T,F] t168 = true := checkShortTree_node_of h169_ok t170_ok t171_ok
private def h186 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h186_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,F,T,T,F,F,T,F,F,T,T] h186 = true := rfl
private def t187 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t187 = true := rfl
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t188 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t188
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,T,T] t185 = true := checkShortTree_node_of h186_ok t187_ok t188_ok
private def t166 : ShortTree := SN (some h167) t168 t185
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t185_ok
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,F] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t189 : ShortTree := PF
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F,T] t189 = true := rfl
private def t161 : ShortTree := SN (some h162) t163 t189
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,F] t161 = true := checkShortTree_node_of h162_ok t163_ok t189_ok
private def t190 : ShortTree := PF
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T,T] t190 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t190
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t190_ok
private def t144 : ShortTree := SN (some h145) t158 t159
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,F] t144 = true := checkShortTree_node_of h145_ok t158_ok t159_ok
private def t191 : ShortTree := PF
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F,T] t191 = true := rfl
private def t142 : ShortTree := SN (some h143) t144 t191
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t191_ok
private def t192 : ShortTree := PF
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T,T] t192 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t192
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t192_ok
private def t6 : ShortTree := SN (some h7) t10 t140
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t10_ok t140_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h194_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T]] [] []),(SF [1] [] [F,T] [F,T]),(SF [2] [] [F,T] [F,T])] 7)
private def d195_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]
private theorem d195_tl_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 F 4 d195_tl = true := rfl
private def d196_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d196_tl_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 3) 0 T 5 d196_tl = true := rfl
private def d197 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d197_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 3).setS 0 4) d197 = true := rfl
private def d196_l4 : List DesubTree := d197 :: d196_tl
private theorem d196_l4_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 3) 0 T 4 d196_l4 = true := checkDesubChildren_cons_of d197_ok d196_tl_ok
private def d198 : DesubTree := (DG 0 1)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 3).setS 0 3) d198 = true := rfl
private def d196_l3 : List DesubTree := d198 :: d196_l4
private theorem d196_l3_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 3) 0 T 3 d196_l3 = true := checkDesubChildren_cons_of d198_ok d196_l4_ok
private def d199 : DesubTree := (DG 0 1)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 3).setS 0 2) d199 = true := rfl
private def d196_l2 : List DesubTree := d199 :: d196_l3
private theorem d196_l2_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 3) 0 T 2 d196_l2 = true := checkDesubChildren_cons_of d199_ok d196_l3_ok
private def d200 : DesubTree := (DG 0 1)
private theorem d200_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 3).setS 0 1) d200 = true := rfl
private def d196_l1 : List DesubTree := d200 :: d196_l2
private theorem d196_l1_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 3) 0 T 1 d196_l1 = true := checkDesubChildren_cons_of d200_ok d196_l2_ok
private def d201 : DesubTree := (DG 0 1)
private theorem d201_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 3).setS 0 0) d201 = true := rfl
private def d196_l0 : List DesubTree := d201 :: d196_l1
private theorem d196_l0_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 3) 0 T 0 d196_l0 = true := checkDesubChildren_cons_of d201_ok d196_l1_ok
private def d196 : DesubTree := BS 0 d196_l0
private theorem d196_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setP 1 3) d196 = true := checkDesubTree_branchS_of rfl d196_l0_ok
private def d195_l3 : List DesubTree := d196 :: d195_tl
private theorem d195_l3_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 F 3 d195_l3 = true := checkDesubChildren_cons_of d196_ok d195_tl_ok
private def d202 : DesubTree := (DR 8)
private theorem d202_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setP 1 2) d202 = true := rfl
private def d195_l2 : List DesubTree := d202 :: d195_l3
private theorem d195_l2_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 F 2 d195_l2 = true := checkDesubChildren_cons_of d202_ok d195_l3_ok
private def d203_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d203_tl_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 1) 0 T 4 d203_tl = true := rfl
private def d204 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d204_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 1).setS 0 3) d204 = true := rfl
private def d203_l3 : List DesubTree := d204 :: d203_tl
private theorem d203_l3_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 1) 0 T 3 d203_l3 = true := checkDesubChildren_cons_of d204_ok d203_tl_ok
private def d205 : DesubTree := (DG 0 1)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 1).setS 0 2) d205 = true := rfl
private def d203_l2 : List DesubTree := d205 :: d203_l3
private theorem d203_l2_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 1) 0 T 2 d203_l2 = true := checkDesubChildren_cons_of d205_ok d203_l3_ok
private def d206 : DesubTree := (DG 0 1)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 1).setS 0 1) d206 = true := rfl
private def d203_l1 : List DesubTree := d206 :: d203_l2
private theorem d203_l1_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 1) 0 T 1 d203_l1 = true := checkDesubChildren_cons_of d206_ok d203_l2_ok
private def d207 : DesubTree := (DG 0 1)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl h194_st ((A0.setP 1 1).setS 0 0) d207 = true := rfl
private def d203_l0 : List DesubTree := d207 :: d203_l1
private theorem d203_l0_ok : checkDesubChildren certSigmaS10Tbl h194_st (A0.setP 1 1) 0 T 0 d203_l0 = true := checkDesubChildren_cons_of d207_ok d203_l1_ok
private def d203 : DesubTree := BS 0 d203_l0
private theorem d203_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setP 1 1) d203 = true := checkDesubTree_branchS_of rfl d203_l0_ok
private def d195_l1 : List DesubTree := d203 :: d195_l2
private theorem d195_l1_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 F 1 d195_l1 = true := checkDesubChildren_cons_of d203_ok d195_l2_ok
private def d208 : DesubTree := (DR 8)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setP 1 0) d208 = true := rfl
private def d195_l0 : List DesubTree := d208 :: d195_l1
private theorem d195_l0_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 F 0 d195_l0 = true := checkDesubChildren_cons_of d208_ok d195_l1_ok
private def d195 : DesubTree := BP 1 d195_l0
private theorem d195_ok : checkDesubTree certSigmaS10Tbl h194_st A0 d195 = true := checkDesubTree_branchP_of rfl d195_l0_ok
private def h194 : HereWit := HD d195
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T] h194 = true := checkHereWit_deadDesub_of (st' := h194_st) rfl d195_ok
private def h210_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F]] [] []),(SF [1] [] [F,T,F] [F,T,F]),(SF [2] [] [F,T,F] [F,T,F])] 7)
private def d211_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]
private theorem d211_tl_ok : checkDesubChildren certSigmaS10Tbl h210_st A0 1 F 2 d211_tl = true := rfl
private def d212_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d212_tl_ok : checkDesubChildren certSigmaS10Tbl h210_st (A0.setP 1 1) 0 T 4 d212_tl = true := rfl
private def d213 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d213_ok : checkDesubTree certSigmaS10Tbl h210_st ((A0.setP 1 1).setS 0 3) d213 = true := rfl
private def d212_l3 : List DesubTree := d213 :: d212_tl
private theorem d212_l3_ok : checkDesubChildren certSigmaS10Tbl h210_st (A0.setP 1 1) 0 T 3 d212_l3 = true := checkDesubChildren_cons_of d213_ok d212_tl_ok
private def d214 : DesubTree := (DG 0 1)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl h210_st ((A0.setP 1 1).setS 0 2) d214 = true := rfl
private def d212_l2 : List DesubTree := d214 :: d212_l3
private theorem d212_l2_ok : checkDesubChildren certSigmaS10Tbl h210_st (A0.setP 1 1) 0 T 2 d212_l2 = true := checkDesubChildren_cons_of d214_ok d212_l3_ok
private def d215 : DesubTree := (DG 0 1)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl h210_st ((A0.setP 1 1).setS 0 1) d215 = true := rfl
private def d212_l1 : List DesubTree := d215 :: d212_l2
private theorem d212_l1_ok : checkDesubChildren certSigmaS10Tbl h210_st (A0.setP 1 1) 0 T 1 d212_l1 = true := checkDesubChildren_cons_of d215_ok d212_l2_ok
private def d216 : DesubTree := (DG 0 1)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl h210_st ((A0.setP 1 1).setS 0 0) d216 = true := rfl
private def d212_l0 : List DesubTree := d216 :: d212_l1
private theorem d212_l0_ok : checkDesubChildren certSigmaS10Tbl h210_st (A0.setP 1 1) 0 T 0 d212_l0 = true := checkDesubChildren_cons_of d216_ok d212_l1_ok
private def d212 : DesubTree := BS 0 d212_l0
private theorem d212_ok : checkDesubTree certSigmaS10Tbl h210_st (A0.setP 1 1) d212 = true := checkDesubTree_branchS_of rfl d212_l0_ok
private def d211_l1 : List DesubTree := d212 :: d211_tl
private theorem d211_l1_ok : checkDesubChildren certSigmaS10Tbl h210_st A0 1 F 1 d211_l1 = true := checkDesubChildren_cons_of d212_ok d211_tl_ok
private def d217 : DesubTree := (DR 8)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl h210_st (A0.setP 1 0) d217 = true := rfl
private def d211_l0 : List DesubTree := d217 :: d211_l1
private theorem d211_l0_ok : checkDesubChildren certSigmaS10Tbl h210_st A0 1 F 0 d211_l0 = true := checkDesubChildren_cons_of d217_ok d211_l1_ok
private def d211 : DesubTree := BP 1 d211_l0
private theorem d211_ok : checkDesubTree certSigmaS10Tbl h210_st A0 d211 = true := checkDesubTree_branchP_of rfl d211_l0_ok
private def h210 : HereWit := HD d211
private theorem h210_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F] h210 = true := checkHereWit_deadDesub_of (st' := h210_st) rfl d211_ok
private def h219 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]))
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F] h219 = true := rfl
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,F] t220 = true := rfl
private def h222 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]))
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T] h222 = true := rfl
private def h224 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h224_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,F] h224 = true := rfl
private def t225 : ShortTree := PF
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,F] t225 = true := rfl
private def h227_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T]] [] []),(SF [1] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T])] 7)
private def d228_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d228_tl_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 7 d228_tl = true := rfl
private def d229_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d229_tl_ok : checkDesubChildren certSigmaS10Tbl h227_st (A0.setS 1 6) 0 F 4 d229_tl = true := rfl
private def d230 : DesubTree := (DG 0 0)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl h227_st ((A0.setS 1 6).setP 0 3) d230 = true := rfl
private def d229_l3 : List DesubTree := d230 :: d229_tl
private theorem d229_l3_ok : checkDesubChildren certSigmaS10Tbl h227_st (A0.setS 1 6) 0 F 3 d229_l3 = true := checkDesubChildren_cons_of d230_ok d229_tl_ok
private def d231 : DesubTree := (DG 0 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl h227_st ((A0.setS 1 6).setP 0 2) d231 = true := rfl
private def d229_l2 : List DesubTree := d231 :: d229_l3
private theorem d229_l2_ok : checkDesubChildren certSigmaS10Tbl h227_st (A0.setS 1 6) 0 F 2 d229_l2 = true := checkDesubChildren_cons_of d231_ok d229_l3_ok
private def d232 : DesubTree := (DG 0 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl h227_st ((A0.setS 1 6).setP 0 1) d232 = true := rfl
private def d229_l1 : List DesubTree := d232 :: d229_l2
private theorem d229_l1_ok : checkDesubChildren certSigmaS10Tbl h227_st (A0.setS 1 6) 0 F 1 d229_l1 = true := checkDesubChildren_cons_of d232_ok d229_l2_ok
private def d233 : DesubTree := (DG 0 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl h227_st ((A0.setS 1 6).setP 0 0) d233 = true := rfl
private def d229_l0 : List DesubTree := d233 :: d229_l1
private theorem d229_l0_ok : checkDesubChildren certSigmaS10Tbl h227_st (A0.setS 1 6) 0 F 0 d229_l0 = true := checkDesubChildren_cons_of d233_ok d229_l1_ok
private def d229 : DesubTree := BP 0 d229_l0
private theorem d229_ok : checkDesubTree certSigmaS10Tbl h227_st (A0.setS 1 6) d229 = true := checkDesubTree_branchP_of rfl d229_l0_ok
private def d228_l6 : List DesubTree := d229 :: d228_tl
private theorem d228_l6_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 6 d228_l6 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d234 : DesubTree := (DL 8)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl h227_st (A0.setS 1 5) d234 = true := rfl
private def d228_l5 : List DesubTree := d234 :: d228_l6
private theorem d228_l5_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 5 d228_l5 = true := checkDesubChildren_cons_of d234_ok d228_l6_ok
private def d235 : DesubTree := (DL 8)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl h227_st (A0.setS 1 4) d235 = true := rfl
private def d228_l4 : List DesubTree := d235 :: d228_l5
private theorem d228_l4_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 4 d228_l4 = true := checkDesubChildren_cons_of d235_ok d228_l5_ok
private def d236 : DesubTree := (DL 8)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl h227_st (A0.setS 1 3) d236 = true := rfl
private def d228_l3 : List DesubTree := d236 :: d228_l4
private theorem d228_l3_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 3 d228_l3 = true := checkDesubChildren_cons_of d236_ok d228_l4_ok
private def d237 : DesubTree := (DL 8)
private theorem d237_ok : checkDesubTree certSigmaS10Tbl h227_st (A0.setS 1 2) d237 = true := rfl
private def d228_l2 : List DesubTree := d237 :: d228_l3
private theorem d228_l2_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 2 d228_l2 = true := checkDesubChildren_cons_of d237_ok d228_l3_ok
private def d238 : DesubTree := (DL 8)
private theorem d238_ok : checkDesubTree certSigmaS10Tbl h227_st (A0.setS 1 1) d238 = true := rfl
private def d228_l1 : List DesubTree := d238 :: d228_l2
private theorem d228_l1_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 1 d228_l1 = true := checkDesubChildren_cons_of d238_ok d228_l2_ok
private def d239 : DesubTree := (DL 8)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl h227_st (A0.setS 1 0) d239 = true := rfl
private def d228_l0 : List DesubTree := d239 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS10Tbl h227_st A0 1 T 0 d228_l0 = true := checkDesubChildren_cons_of d239_ok d228_l1_ok
private def d228 : DesubTree := BS 1 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS10Tbl h227_st A0 d228 = true := checkDesubTree_branchS_of rfl d228_l0_ok
private def h227 : HereWit := HD d228
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,F,T] h227 = true := checkHereWit_deadDesub_of (st' := h227_st) rfl d228_ok
private def t240 : ShortTree := PF
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,F] t240 = true := rfl
private def h242 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h242_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,F,T,T] h242 = true := rfl
private def h244 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]))
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,F,T,T,F] h244 = true := rfl
private def h246 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]))
private theorem h246_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,F,T,T,F,F] h246 = true := rfl
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,F,F,F] t247 = true := rfl
private def h249 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]))
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,F,T,T,F,F,T] h249 = true := rfl
private def t250 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)])))
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,F,F,T,F] t250 = true := rfl
private def t251 : ShortTree := (SL (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,F,F,T,T] t251 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t251
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,F,F,T] t248 = true := checkShortTree_node_of h249_ok t250_ok t251_ok
private def t245 : ShortTree := SN (some h246) t247 t248
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,F,F] t245 = true := checkShortTree_node_of h246_ok t247_ok t248_ok
private def t252 : ShortTree := PF
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,F,T] t252 = true := rfl
private def t243 : ShortTree := SN (some h244) t245 t252
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,F] t243 = true := checkShortTree_node_of h244_ok t245_ok t252_ok
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T,T] t253 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t253
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t253_ok
private def t226 : ShortTree := SN (some h227) t240 t241
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F,T] t226 = true := checkShortTree_node_of h227_ok t240_ok t241_ok
private def t223 : ShortTree := SN (some h224) t225 t226
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,F] t223 = true := checkShortTree_node_of h224_ok t225_ok t226_ok
private def h255 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,T] h255 = true := rfl
private def h257 : HereWit := (HS (SW 508 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,T,F] h257 = true := rfl
private def h259_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 7)
private def d260_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d260_tl_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 7 d260_tl = true := rfl
private def d261_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d261_tl_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setS 1 6) 0 F 4 d261_tl = true := rfl
private def d262 : DesubTree := (DG 0 0)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setS 1 6).setP 0 3) d262 = true := rfl
private def d261_l3 : List DesubTree := d262 :: d261_tl
private theorem d261_l3_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setS 1 6) 0 F 3 d261_l3 = true := checkDesubChildren_cons_of d262_ok d261_tl_ok
private def d263 : DesubTree := (DG 0 0)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setS 1 6).setP 0 2) d263 = true := rfl
private def d261_l2 : List DesubTree := d263 :: d261_l3
private theorem d261_l2_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setS 1 6) 0 F 2 d261_l2 = true := checkDesubChildren_cons_of d263_ok d261_l3_ok
private def d264 : DesubTree := (DG 0 0)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setS 1 6).setP 0 1) d264 = true := rfl
private def d261_l1 : List DesubTree := d264 :: d261_l2
private theorem d261_l1_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setS 1 6) 0 F 1 d261_l1 = true := checkDesubChildren_cons_of d264_ok d261_l2_ok
private def d265 : DesubTree := (DG 0 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setS 1 6).setP 0 0) d265 = true := rfl
private def d261_l0 : List DesubTree := d265 :: d261_l1
private theorem d261_l0_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setS 1 6) 0 F 0 d261_l0 = true := checkDesubChildren_cons_of d265_ok d261_l1_ok
private def d261 : DesubTree := BP 0 d261_l0
private theorem d261_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setS 1 6) d261 = true := checkDesubTree_branchP_of rfl d261_l0_ok
private def d260_l6 : List DesubTree := d261 :: d260_tl
private theorem d260_l6_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 6 d260_l6 = true := checkDesubChildren_cons_of d261_ok d260_tl_ok
private def d266 : DesubTree := (DL 8)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setS 1 5) d266 = true := rfl
private def d260_l5 : List DesubTree := d266 :: d260_l6
private theorem d260_l5_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 5 d260_l5 = true := checkDesubChildren_cons_of d266_ok d260_l6_ok
private def d267 : DesubTree := (DL 8)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setS 1 4) d267 = true := rfl
private def d260_l4 : List DesubTree := d267 :: d260_l5
private theorem d260_l4_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 4 d260_l4 = true := checkDesubChildren_cons_of d267_ok d260_l5_ok
private def d268 : DesubTree := (DL 8)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setS 1 3) d268 = true := rfl
private def d260_l3 : List DesubTree := d268 :: d260_l4
private theorem d260_l3_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 3 d260_l3 = true := checkDesubChildren_cons_of d268_ok d260_l4_ok
private def d269 : DesubTree := (DL 8)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setS 1 2) d269 = true := rfl
private def d260_l2 : List DesubTree := d269 :: d260_l3
private theorem d260_l2_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 2 d260_l2 = true := checkDesubChildren_cons_of d269_ok d260_l3_ok
private def d270 : DesubTree := (DL 8)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setS 1 1) d270 = true := rfl
private def d260_l1 : List DesubTree := d270 :: d260_l2
private theorem d260_l1_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 1 d260_l1 = true := checkDesubChildren_cons_of d270_ok d260_l2_ok
private def d271 : DesubTree := (DL 8)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setS 1 0) d271 = true := rfl
private def d260_l0 : List DesubTree := d271 :: d260_l1
private theorem d260_l0_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 1 T 0 d260_l0 = true := checkDesubChildren_cons_of d271_ok d260_l1_ok
private def d260 : DesubTree := BS 1 d260_l0
private theorem d260_ok : checkDesubTree certSigmaS10Tbl h259_st A0 d260 = true := checkDesubTree_branchS_of rfl d260_l0_ok
private def h259 : HereWit := HD d260
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,T,F,F] h259 = true := checkHereWit_deadDesub_of (st' := h259_st) rfl d260_ok
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,F] t272 = true := rfl
private def h274 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,T,F,F,T] h274 = true := rfl
private def h276 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,T,F,F,T,F] h276 = true := rfl
private def h278 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8)]))
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,F,T,T,F,F,T,F,F] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,T,F,F,F] t279 = true := rfl
private def t280 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,T,F,F,T] t280 = true := rfl
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,T,F,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t281 : ShortTree := PF
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,T,F,T] t281 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t281
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,T,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t281_ok
private def t282 : ShortTree := PF
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,T,T] t282 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t282
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t282_ok
private def t258 : ShortTree := SN (some h259) t272 t273
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,F] t258 = true := checkShortTree_node_of h259_ok t272_ok t273_ok
private def t283 : ShortTree := PF
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F,T] t283 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t283
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t283_ok
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T,T] t284 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t284
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T,T] t254 = true := checkShortTree_node_of h255_ok t256_ok t284_ok
private def t221 : ShortTree := SN (some h222) t223 t254
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t254_ok
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,F] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def h286_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T]] [] []),(SF [1] [] [F,T,F,T] [F,T,F,T]),(SF [2] [] [F,T,F,T] [F,T,F,T])] 7)
private def d287_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 7 d287_tl = true := rfl
private def d288_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d288_tl_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setS 1 6) 0 F 4 d288_tl = true := rfl
private def d289 : DesubTree := (DG 0 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setS 1 6).setP 0 3) d289 = true := rfl
private def d288_l3 : List DesubTree := d289 :: d288_tl
private theorem d288_l3_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setS 1 6) 0 F 3 d288_l3 = true := checkDesubChildren_cons_of d289_ok d288_tl_ok
private def d290 : DesubTree := (DG 0 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setS 1 6).setP 0 2) d290 = true := rfl
private def d288_l2 : List DesubTree := d290 :: d288_l3
private theorem d288_l2_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setS 1 6) 0 F 2 d288_l2 = true := checkDesubChildren_cons_of d290_ok d288_l3_ok
private def d291 : DesubTree := (DG 0 0)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setS 1 6).setP 0 1) d291 = true := rfl
private def d288_l1 : List DesubTree := d291 :: d288_l2
private theorem d288_l1_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setS 1 6) 0 F 1 d288_l1 = true := checkDesubChildren_cons_of d291_ok d288_l2_ok
private def d292 : DesubTree := (DG 0 0)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setS 1 6).setP 0 0) d292 = true := rfl
private def d288_l0 : List DesubTree := d292 :: d288_l1
private theorem d288_l0_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setS 1 6) 0 F 0 d288_l0 = true := checkDesubChildren_cons_of d292_ok d288_l1_ok
private def d288 : DesubTree := BP 0 d288_l0
private theorem d288_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setS 1 6) d288 = true := checkDesubTree_branchP_of rfl d288_l0_ok
private def d287_l6 : List DesubTree := d288 :: d287_tl
private theorem d287_l6_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 6 d287_l6 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d293 : DesubTree := (DL 8)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setS 1 5) d293 = true := rfl
private def d287_l5 : List DesubTree := d293 :: d287_l6
private theorem d287_l5_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 5 d287_l5 = true := checkDesubChildren_cons_of d293_ok d287_l6_ok
private def d294 : DesubTree := (DL 8)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setS 1 4) d294 = true := rfl
private def d287_l4 : List DesubTree := d294 :: d287_l5
private theorem d287_l4_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 4 d287_l4 = true := checkDesubChildren_cons_of d294_ok d287_l5_ok
private def d295 : DesubTree := (DL 8)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setS 1 3) d295 = true := rfl
private def d287_l3 : List DesubTree := d295 :: d287_l4
private theorem d287_l3_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 3 d287_l3 = true := checkDesubChildren_cons_of d295_ok d287_l4_ok
private def d296 : DesubTree := (DL 8)
private theorem d296_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setS 1 2) d296 = true := rfl
private def d287_l2 : List DesubTree := d296 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 2 d287_l2 = true := checkDesubChildren_cons_of d296_ok d287_l3_ok
private def d297 : DesubTree := (DL 8)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setS 1 1) d297 = true := rfl
private def d287_l1 : List DesubTree := d297 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 1 d287_l1 = true := checkDesubChildren_cons_of d297_ok d287_l2_ok
private def d298 : DesubTree := (DL 8)
private theorem d298_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setS 1 0) d298 = true := rfl
private def d287_l0 : List DesubTree := d298 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 T 0 d287_l0 = true := checkDesubChildren_cons_of d298_ok d287_l1_ok
private def d287 : DesubTree := BS 1 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS10Tbl h286_st A0 d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def h286 : HereWit := HD d287
private theorem h286_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T] h286 = true := checkHereWit_deadDesub_of (st' := h286_st) rfl d287_ok
private def t299 : ShortTree := PF
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,F] t299 = true := rfl
private def h301 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h301_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T] h301 = true := rfl
private def h303 : HereWit := (HS (SW 509 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h303_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F] h303 = true := rfl
private def h305_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F]] [] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F])] 7)
private def d306_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d306_tl_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 1 F 2 d306_tl = true := rfl
private def d307_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d307_tl_ok : checkDesubChildren certSigmaS10Tbl h305_st (A0.setP 1 1) 0 T 4 d307_tl = true := rfl
private def d308 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d308_ok : checkDesubTree certSigmaS10Tbl h305_st ((A0.setP 1 1).setS 0 3) d308 = true := rfl
private def d307_l3 : List DesubTree := d308 :: d307_tl
private theorem d307_l3_ok : checkDesubChildren certSigmaS10Tbl h305_st (A0.setP 1 1) 0 T 3 d307_l3 = true := checkDesubChildren_cons_of d308_ok d307_tl_ok
private def d309 : DesubTree := (DG 0 1)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl h305_st ((A0.setP 1 1).setS 0 2) d309 = true := rfl
private def d307_l2 : List DesubTree := d309 :: d307_l3
private theorem d307_l2_ok : checkDesubChildren certSigmaS10Tbl h305_st (A0.setP 1 1) 0 T 2 d307_l2 = true := checkDesubChildren_cons_of d309_ok d307_l3_ok
private def d310 : DesubTree := (DG 0 1)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl h305_st ((A0.setP 1 1).setS 0 1) d310 = true := rfl
private def d307_l1 : List DesubTree := d310 :: d307_l2
private theorem d307_l1_ok : checkDesubChildren certSigmaS10Tbl h305_st (A0.setP 1 1) 0 T 1 d307_l1 = true := checkDesubChildren_cons_of d310_ok d307_l2_ok
private def d311 : DesubTree := (DG 0 1)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl h305_st ((A0.setP 1 1).setS 0 0) d311 = true := rfl
private def d307_l0 : List DesubTree := d311 :: d307_l1
private theorem d307_l0_ok : checkDesubChildren certSigmaS10Tbl h305_st (A0.setP 1 1) 0 T 0 d307_l0 = true := checkDesubChildren_cons_of d311_ok d307_l1_ok
private def d307 : DesubTree := BS 0 d307_l0
private theorem d307_ok : checkDesubTree certSigmaS10Tbl h305_st (A0.setP 1 1) d307 = true := checkDesubTree_branchS_of rfl d307_l0_ok
private def d306_l1 : List DesubTree := d307 :: d306_tl
private theorem d306_l1_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 1 F 1 d306_l1 = true := checkDesubChildren_cons_of d307_ok d306_tl_ok
private def d312 : DesubTree := (DR 8)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl h305_st (A0.setP 1 0) d312 = true := rfl
private def d306_l0 : List DesubTree := d312 :: d306_l1
private theorem d306_l0_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 1 F 0 d306_l0 = true := checkDesubChildren_cons_of d312_ok d306_l1_ok
private def d306 : DesubTree := BP 1 d306_l0
private theorem d306_ok : checkDesubTree certSigmaS10Tbl h305_st A0 d306 = true := checkDesubTree_branchP_of rfl d306_l0_ok
private def h305 : HereWit := HD d306
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F] h305 = true := checkHereWit_deadDesub_of (st' := h305_st) rfl d306_ok
private def t313 : ShortTree := PF
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,F] t313 = true := rfl
private def h315_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [2] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T])] 7)
private def d316_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d316_tl_ok : checkDesubChildren certSigmaS10Tbl h315_st A0 1 F 2 d316_tl = true := rfl
private def d317_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d317_tl_ok : checkDesubChildren certSigmaS10Tbl h315_st (A0.setP 1 1) 0 T 4 d317_tl = true := rfl
private def d318 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d318_ok : checkDesubTree certSigmaS10Tbl h315_st ((A0.setP 1 1).setS 0 3) d318 = true := rfl
private def d317_l3 : List DesubTree := d318 :: d317_tl
private theorem d317_l3_ok : checkDesubChildren certSigmaS10Tbl h315_st (A0.setP 1 1) 0 T 3 d317_l3 = true := checkDesubChildren_cons_of d318_ok d317_tl_ok
private def d319 : DesubTree := (DG 0 1)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl h315_st ((A0.setP 1 1).setS 0 2) d319 = true := rfl
private def d317_l2 : List DesubTree := d319 :: d317_l3
private theorem d317_l2_ok : checkDesubChildren certSigmaS10Tbl h315_st (A0.setP 1 1) 0 T 2 d317_l2 = true := checkDesubChildren_cons_of d319_ok d317_l3_ok
private def d320 : DesubTree := (DG 0 1)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl h315_st ((A0.setP 1 1).setS 0 1) d320 = true := rfl
private def d317_l1 : List DesubTree := d320 :: d317_l2
private theorem d317_l1_ok : checkDesubChildren certSigmaS10Tbl h315_st (A0.setP 1 1) 0 T 1 d317_l1 = true := checkDesubChildren_cons_of d320_ok d317_l2_ok
private def d321 : DesubTree := (DG 0 1)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl h315_st ((A0.setP 1 1).setS 0 0) d321 = true := rfl
private def d317_l0 : List DesubTree := d321 :: d317_l1
private theorem d317_l0_ok : checkDesubChildren certSigmaS10Tbl h315_st (A0.setP 1 1) 0 T 0 d317_l0 = true := checkDesubChildren_cons_of d321_ok d317_l1_ok
private def d317 : DesubTree := BS 0 d317_l0
private theorem d317_ok : checkDesubTree certSigmaS10Tbl h315_st (A0.setP 1 1) d317 = true := checkDesubTree_branchS_of rfl d317_l0_ok
private def d316_l1 : List DesubTree := d317 :: d316_tl
private theorem d316_l1_ok : checkDesubChildren certSigmaS10Tbl h315_st A0 1 F 1 d316_l1 = true := checkDesubChildren_cons_of d317_ok d316_tl_ok
private def d322 : DesubTree := (DR 8)
private theorem d322_ok : checkDesubTree certSigmaS10Tbl h315_st (A0.setP 1 0) d322 = true := rfl
private def d316_l0 : List DesubTree := d322 :: d316_l1
private theorem d316_l0_ok : checkDesubChildren certSigmaS10Tbl h315_st A0 1 F 0 d316_l0 = true := checkDesubChildren_cons_of d322_ok d316_l1_ok
private def d316 : DesubTree := BP 1 d316_l0
private theorem d316_ok : checkDesubTree certSigmaS10Tbl h315_st A0 d316 = true := checkDesubTree_branchP_of rfl d316_l0_ok
private def h315 : HereWit := HD d316
private theorem h315_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F,T] h315 = true := checkHereWit_deadDesub_of (st' := h315_st) rfl d316_ok
private def h324 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F,T,F] h324 = true := rfl
private def t325 : ShortTree := PF
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,F,F] t325 = true := rfl
private def h327_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T])] 7)
private def d328_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d328_tl_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 7 d328_tl = true := rfl
private def d329_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d329_tl_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 1 6) 0 F 4 d329_tl = true := rfl
private def d330 : DesubTree := (DG 0 0)
private theorem d330_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 1 6).setP 0 3) d330 = true := rfl
private def d329_l3 : List DesubTree := d330 :: d329_tl
private theorem d329_l3_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 1 6) 0 F 3 d329_l3 = true := checkDesubChildren_cons_of d330_ok d329_tl_ok
private def d331 : DesubTree := (DG 0 0)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 1 6).setP 0 2) d331 = true := rfl
private def d329_l2 : List DesubTree := d331 :: d329_l3
private theorem d329_l2_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 1 6) 0 F 2 d329_l2 = true := checkDesubChildren_cons_of d331_ok d329_l3_ok
private def d332 : DesubTree := (DG 0 0)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 1 6).setP 0 1) d332 = true := rfl
private def d329_l1 : List DesubTree := d332 :: d329_l2
private theorem d329_l1_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 1 6) 0 F 1 d329_l1 = true := checkDesubChildren_cons_of d332_ok d329_l2_ok
private def d333 : DesubTree := (DG 0 0)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 1 6).setP 0 0) d333 = true := rfl
private def d329_l0 : List DesubTree := d333 :: d329_l1
private theorem d329_l0_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 1 6) 0 F 0 d329_l0 = true := checkDesubChildren_cons_of d333_ok d329_l1_ok
private def d329 : DesubTree := BP 0 d329_l0
private theorem d329_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 1 6) d329 = true := checkDesubTree_branchP_of rfl d329_l0_ok
private def d328_l6 : List DesubTree := d329 :: d328_tl
private theorem d328_l6_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 6 d328_l6 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d334 : DesubTree := (DL 8)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 1 5) d334 = true := rfl
private def d328_l5 : List DesubTree := d334 :: d328_l6
private theorem d328_l5_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 5 d328_l5 = true := checkDesubChildren_cons_of d334_ok d328_l6_ok
private def d335 : DesubTree := (DL 8)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 1 4) d335 = true := rfl
private def d328_l4 : List DesubTree := d335 :: d328_l5
private theorem d328_l4_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 4 d328_l4 = true := checkDesubChildren_cons_of d335_ok d328_l5_ok
private def d336 : DesubTree := (DL 8)
private theorem d336_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 1 3) d336 = true := rfl
private def d328_l3 : List DesubTree := d336 :: d328_l4
private theorem d328_l3_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 3 d328_l3 = true := checkDesubChildren_cons_of d336_ok d328_l4_ok
private def d337 : DesubTree := (DL 8)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 1 2) d337 = true := rfl
private def d328_l2 : List DesubTree := d337 :: d328_l3
private theorem d328_l2_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 2 d328_l2 = true := checkDesubChildren_cons_of d337_ok d328_l3_ok
private def d338 : DesubTree := (DL 8)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 1 1) d338 = true := rfl
private def d328_l1 : List DesubTree := d338 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 1 d328_l1 = true := checkDesubChildren_cons_of d338_ok d328_l2_ok
private def d339 : DesubTree := (DL 8)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 1 0) d339 = true := rfl
private def d328_l0 : List DesubTree := d339 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 1 T 0 d328_l0 = true := checkDesubChildren_cons_of d339_ok d328_l1_ok
private def d328 : DesubTree := BS 1 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS10Tbl h327_st A0 d328 = true := checkDesubTree_branchS_of rfl d328_l0_ok
private def h327 : HereWit := HD d328
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F,T,F,T] h327 = true := checkHereWit_deadDesub_of (st' := h327_st) rfl d328_ok
private def t340 : ShortTree := PF
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,F,T,F] t340 = true := rfl
private def h342 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h342_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F,T,F,T,T] h342 = true := rfl
private def t343 : ShortTree := (SL (HS (SW 510 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,F,T,T,F] t343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,F,T,T,T] t344 = true := rfl
private def t341 : ShortTree := SN (some h342) t343 t344
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,F,T,T] t341 = true := checkShortTree_node_of h342_ok t343_ok t344_ok
private def t326 : ShortTree := SN (some h327) t340 t341
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,F,T] t326 = true := checkShortTree_node_of h327_ok t340_ok t341_ok
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,F] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def h346 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h346_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F,T,T] h346 = true := rfl
private def h348 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h348_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F,T,T,F] h348 = true := rfl
private def h350_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d351_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d351_tl_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 7 d351_tl = true := rfl
private def d352_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d352_tl_ok : checkDesubChildren certSigmaS10Tbl h350_st (A0.setS 1 6) 0 F 4 d352_tl = true := rfl
private def d353 : DesubTree := (DG 0 0)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl h350_st ((A0.setS 1 6).setP 0 3) d353 = true := rfl
private def d352_l3 : List DesubTree := d353 :: d352_tl
private theorem d352_l3_ok : checkDesubChildren certSigmaS10Tbl h350_st (A0.setS 1 6) 0 F 3 d352_l3 = true := checkDesubChildren_cons_of d353_ok d352_tl_ok
private def d354 : DesubTree := (DG 0 0)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl h350_st ((A0.setS 1 6).setP 0 2) d354 = true := rfl
private def d352_l2 : List DesubTree := d354 :: d352_l3
private theorem d352_l2_ok : checkDesubChildren certSigmaS10Tbl h350_st (A0.setS 1 6) 0 F 2 d352_l2 = true := checkDesubChildren_cons_of d354_ok d352_l3_ok
private def d355 : DesubTree := (DG 0 0)
private theorem d355_ok : checkDesubTree certSigmaS10Tbl h350_st ((A0.setS 1 6).setP 0 1) d355 = true := rfl
private def d352_l1 : List DesubTree := d355 :: d352_l2
private theorem d352_l1_ok : checkDesubChildren certSigmaS10Tbl h350_st (A0.setS 1 6) 0 F 1 d352_l1 = true := checkDesubChildren_cons_of d355_ok d352_l2_ok
private def d356 : DesubTree := (DG 0 0)
private theorem d356_ok : checkDesubTree certSigmaS10Tbl h350_st ((A0.setS 1 6).setP 0 0) d356 = true := rfl
private def d352_l0 : List DesubTree := d356 :: d352_l1
private theorem d352_l0_ok : checkDesubChildren certSigmaS10Tbl h350_st (A0.setS 1 6) 0 F 0 d352_l0 = true := checkDesubChildren_cons_of d356_ok d352_l1_ok
private def d352 : DesubTree := BP 0 d352_l0
private theorem d352_ok : checkDesubTree certSigmaS10Tbl h350_st (A0.setS 1 6) d352 = true := checkDesubTree_branchP_of rfl d352_l0_ok
private def d351_l6 : List DesubTree := d352 :: d351_tl
private theorem d351_l6_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 6 d351_l6 = true := checkDesubChildren_cons_of d352_ok d351_tl_ok
private def d357 : DesubTree := (DL 8)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl h350_st (A0.setS 1 5) d357 = true := rfl
private def d351_l5 : List DesubTree := d357 :: d351_l6
private theorem d351_l5_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 5 d351_l5 = true := checkDesubChildren_cons_of d357_ok d351_l6_ok
private def d358 : DesubTree := (DL 8)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl h350_st (A0.setS 1 4) d358 = true := rfl
private def d351_l4 : List DesubTree := d358 :: d351_l5
private theorem d351_l4_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 4 d351_l4 = true := checkDesubChildren_cons_of d358_ok d351_l5_ok
private def d359 : DesubTree := (DL 8)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl h350_st (A0.setS 1 3) d359 = true := rfl
private def d351_l3 : List DesubTree := d359 :: d351_l4
private theorem d351_l3_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 3 d351_l3 = true := checkDesubChildren_cons_of d359_ok d351_l4_ok
private def d360 : DesubTree := (DL 8)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl h350_st (A0.setS 1 2) d360 = true := rfl
private def d351_l2 : List DesubTree := d360 :: d351_l3
private theorem d351_l2_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 2 d351_l2 = true := checkDesubChildren_cons_of d360_ok d351_l3_ok
private def d361 : DesubTree := (DL 8)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl h350_st (A0.setS 1 1) d361 = true := rfl
private def d351_l1 : List DesubTree := d361 :: d351_l2
private theorem d351_l1_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 1 d351_l1 = true := checkDesubChildren_cons_of d361_ok d351_l2_ok
private def d362 : DesubTree := (DL 8)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl h350_st (A0.setS 1 0) d362 = true := rfl
private def d351_l0 : List DesubTree := d362 :: d351_l1
private theorem d351_l0_ok : checkDesubChildren certSigmaS10Tbl h350_st A0 1 T 0 d351_l0 = true := checkDesubChildren_cons_of d362_ok d351_l1_ok
private def d351 : DesubTree := BS 1 d351_l0
private theorem d351_ok : checkDesubTree certSigmaS10Tbl h350_st A0 d351 = true := checkDesubTree_branchS_of rfl d351_l0_ok
private def h350 : HereWit := HD d351
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,F,T,T,F,F,T,T,F,F] h350 = true := checkHereWit_deadDesub_of (st' := h350_st) rfl d351_ok
private def t363 : ShortTree := PF
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,T,F,F,F] t363 = true := rfl
private def t364 : ShortTree := (SL (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,T,F,F,T] t364 = true := rfl
private def t349 : ShortTree := SN (some h350) t363 t364
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,T,F,F] t349 = true := checkShortTree_node_of h350_ok t363_ok t364_ok
private def t365 : ShortTree := PF
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,T,F,T] t365 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t365
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,T,F] t347 = true := checkShortTree_node_of h348_ok t349_ok t365_ok
private def t366 : ShortTree := PF
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,T,T] t366 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t366
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t366_ok
private def t314 : ShortTree := SN (some h315) t323 t345
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F,T] t314 = true := checkShortTree_node_of h315_ok t323_ok t345_ok
private def t304 : ShortTree := SN (some h305) t313 t314
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,F] t304 = true := checkShortTree_node_of h305_ok t313_ok t314_ok
private def t367 : ShortTree := PF
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F,T] t367 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t367
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,F] t302 = true := checkShortTree_node_of h303_ok t304_ok t367_ok
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T,T] t368 = true := rfl
private def t300 : ShortTree := SN (some h301) t302 t368
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T,T] t300 = true := checkShortTree_node_of h301_ok t302_ok t368_ok
private def t285 : ShortTree := SN (some h286) t299 t300
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F,T] t285 = true := checkShortTree_node_of h286_ok t299_ok t300_ok
private def t209 : ShortTree := SN (some h210) t218 t285
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,F] t209 = true := checkShortTree_node_of h210_ok t218_ok t285_ok
private def h370_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T]] [] []),(SF [1] [] [F,T,T] [F,T,T]),(SF [2] [] [F,T,T] [F,T,T])] 7)
private def d371_tl : List DesubTree := [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d371_tl_ok : checkDesubChildren certSigmaS10Tbl h370_st A0 1 T 1 d371_tl = true := rfl
private def d372 : DesubTree := (BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d372_ok : checkDesubTree certSigmaS10Tbl h370_st (A0.setS 1 0) d372 = true := rfl
private def d371_l0 : List DesubTree := d372 :: d371_tl
private theorem d371_l0_ok : checkDesubChildren certSigmaS10Tbl h370_st A0 1 T 0 d371_l0 = true := checkDesubChildren_cons_of d372_ok d371_tl_ok
private def d371 : DesubTree := BS 1 d371_l0
private theorem d371_ok : checkDesubTree certSigmaS10Tbl h370_st A0 d371 = true := checkDesubTree_branchS_of rfl d371_l0_ok
private def h370 : HereWit := HD d371
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T] h370 = true := checkHereWit_deadDesub_of (st' := h370_st) rfl d371_ok
private def h374_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F]] [] []),(SF [1] [] [F,T,T,F] [F,T,T,F]),(SF [2] [] [F,T,T,F] [F,T,T,F])] 7)
private def d375_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d375_tl_ok : checkDesubChildren certSigmaS10Tbl h374_st A0 1 F 4 d375_tl = true := rfl
private def d376_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d376_tl_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 3) 0 T 5 d376_tl = true := rfl
private def d377 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d377_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 3).setS 0 4) d377 = true := rfl
private def d376_l4 : List DesubTree := d377 :: d376_tl
private theorem d376_l4_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 3) 0 T 4 d376_l4 = true := checkDesubChildren_cons_of d377_ok d376_tl_ok
private def d378 : DesubTree := (DG 0 1)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 3).setS 0 3) d378 = true := rfl
private def d376_l3 : List DesubTree := d378 :: d376_l4
private theorem d376_l3_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 3) 0 T 3 d376_l3 = true := checkDesubChildren_cons_of d378_ok d376_l4_ok
private def d379 : DesubTree := (DG 0 1)
private theorem d379_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 3).setS 0 2) d379 = true := rfl
private def d376_l2 : List DesubTree := d379 :: d376_l3
private theorem d376_l2_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 3) 0 T 2 d376_l2 = true := checkDesubChildren_cons_of d379_ok d376_l3_ok
private def d380 : DesubTree := (DG 0 1)
private theorem d380_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 3).setS 0 1) d380 = true := rfl
private def d376_l1 : List DesubTree := d380 :: d376_l2
private theorem d376_l1_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 3) 0 T 1 d376_l1 = true := checkDesubChildren_cons_of d380_ok d376_l2_ok
private def d381 : DesubTree := (DG 0 1)
private theorem d381_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 3).setS 0 0) d381 = true := rfl
private def d376_l0 : List DesubTree := d381 :: d376_l1
private theorem d376_l0_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 3) 0 T 0 d376_l0 = true := checkDesubChildren_cons_of d381_ok d376_l1_ok
private def d376 : DesubTree := BS 0 d376_l0
private theorem d376_ok : checkDesubTree certSigmaS10Tbl h374_st (A0.setP 1 3) d376 = true := checkDesubTree_branchS_of rfl d376_l0_ok
private def d375_l3 : List DesubTree := d376 :: d375_tl
private theorem d375_l3_ok : checkDesubChildren certSigmaS10Tbl h374_st A0 1 F 3 d375_l3 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d382 : DesubTree := (DR 8)
private theorem d382_ok : checkDesubTree certSigmaS10Tbl h374_st (A0.setP 1 2) d382 = true := rfl
private def d375_l2 : List DesubTree := d382 :: d375_l3
private theorem d375_l2_ok : checkDesubChildren certSigmaS10Tbl h374_st A0 1 F 2 d375_l2 = true := checkDesubChildren_cons_of d382_ok d375_l3_ok
private def d383_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d383_tl_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 1) 0 T 4 d383_tl = true := rfl
private def d384 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d384_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 1).setS 0 3) d384 = true := rfl
private def d383_l3 : List DesubTree := d384 :: d383_tl
private theorem d383_l3_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 1) 0 T 3 d383_l3 = true := checkDesubChildren_cons_of d384_ok d383_tl_ok
private def d385 : DesubTree := (DG 0 1)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 1).setS 0 2) d385 = true := rfl
private def d383_l2 : List DesubTree := d385 :: d383_l3
private theorem d383_l2_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 1) 0 T 2 d383_l2 = true := checkDesubChildren_cons_of d385_ok d383_l3_ok
private def d386 : DesubTree := (DG 0 1)
private theorem d386_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 1).setS 0 1) d386 = true := rfl
private def d383_l1 : List DesubTree := d386 :: d383_l2
private theorem d383_l1_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 1) 0 T 1 d383_l1 = true := checkDesubChildren_cons_of d386_ok d383_l2_ok
private def d387 : DesubTree := (DG 0 1)
private theorem d387_ok : checkDesubTree certSigmaS10Tbl h374_st ((A0.setP 1 1).setS 0 0) d387 = true := rfl
private def d383_l0 : List DesubTree := d387 :: d383_l1
private theorem d383_l0_ok : checkDesubChildren certSigmaS10Tbl h374_st (A0.setP 1 1) 0 T 0 d383_l0 = true := checkDesubChildren_cons_of d387_ok d383_l1_ok
private def d383 : DesubTree := BS 0 d383_l0
private theorem d383_ok : checkDesubTree certSigmaS10Tbl h374_st (A0.setP 1 1) d383 = true := checkDesubTree_branchS_of rfl d383_l0_ok
private def d375_l1 : List DesubTree := d383 :: d375_l2
private theorem d375_l1_ok : checkDesubChildren certSigmaS10Tbl h374_st A0 1 F 1 d375_l1 = true := checkDesubChildren_cons_of d383_ok d375_l2_ok
private def d388 : DesubTree := (DR 8)
private theorem d388_ok : checkDesubTree certSigmaS10Tbl h374_st (A0.setP 1 0) d388 = true := rfl
private def d375_l0 : List DesubTree := d388 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS10Tbl h374_st A0 1 F 0 d375_l0 = true := checkDesubChildren_cons_of d388_ok d375_l1_ok
private def d375 : DesubTree := BP 1 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS10Tbl h374_st A0 d375 = true := checkDesubTree_branchP_of rfl d375_l0_ok
private def h374 : HereWit := HD d375
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F] h374 = true := checkHereWit_deadDesub_of (st' := h374_st) rfl d375_ok
private def h390_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [2] [] [F,T,T,F,F] [F,T,T,F,F])] 7)
private def d391_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d391_tl_ok : checkDesubChildren certSigmaS10Tbl h390_st A0 1 F 4 d391_tl = true := rfl
private def d392_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d392_tl_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 3) 0 T 5 d392_tl = true := rfl
private def d393 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d393_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 3).setS 0 4) d393 = true := rfl
private def d392_l4 : List DesubTree := d393 :: d392_tl
private theorem d392_l4_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 3) 0 T 4 d392_l4 = true := checkDesubChildren_cons_of d393_ok d392_tl_ok
private def d394 : DesubTree := (DG 0 1)
private theorem d394_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 3).setS 0 3) d394 = true := rfl
private def d392_l3 : List DesubTree := d394 :: d392_l4
private theorem d392_l3_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 3) 0 T 3 d392_l3 = true := checkDesubChildren_cons_of d394_ok d392_l4_ok
private def d395 : DesubTree := (DG 0 1)
private theorem d395_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 3).setS 0 2) d395 = true := rfl
private def d392_l2 : List DesubTree := d395 :: d392_l3
private theorem d392_l2_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 3) 0 T 2 d392_l2 = true := checkDesubChildren_cons_of d395_ok d392_l3_ok
private def d396 : DesubTree := (DG 0 1)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 3).setS 0 1) d396 = true := rfl
private def d392_l1 : List DesubTree := d396 :: d392_l2
private theorem d392_l1_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 3) 0 T 1 d392_l1 = true := checkDesubChildren_cons_of d396_ok d392_l2_ok
private def d397 : DesubTree := (DG 0 1)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 3).setS 0 0) d397 = true := rfl
private def d392_l0 : List DesubTree := d397 :: d392_l1
private theorem d392_l0_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 3) 0 T 0 d392_l0 = true := checkDesubChildren_cons_of d397_ok d392_l1_ok
private def d392 : DesubTree := BS 0 d392_l0
private theorem d392_ok : checkDesubTree certSigmaS10Tbl h390_st (A0.setP 1 3) d392 = true := checkDesubTree_branchS_of rfl d392_l0_ok
private def d391_l3 : List DesubTree := d392 :: d391_tl
private theorem d391_l3_ok : checkDesubChildren certSigmaS10Tbl h390_st A0 1 F 3 d391_l3 = true := checkDesubChildren_cons_of d392_ok d391_tl_ok
private def d398 : DesubTree := (DR 8)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl h390_st (A0.setP 1 2) d398 = true := rfl
private def d391_l2 : List DesubTree := d398 :: d391_l3
private theorem d391_l2_ok : checkDesubChildren certSigmaS10Tbl h390_st A0 1 F 2 d391_l2 = true := checkDesubChildren_cons_of d398_ok d391_l3_ok
private def d399_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d399_tl_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 1) 0 T 4 d399_tl = true := rfl
private def d400 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d400_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 1).setS 0 3) d400 = true := rfl
private def d399_l3 : List DesubTree := d400 :: d399_tl
private theorem d399_l3_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 1) 0 T 3 d399_l3 = true := checkDesubChildren_cons_of d400_ok d399_tl_ok
private def d401 : DesubTree := (DG 0 1)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 1).setS 0 2) d401 = true := rfl
private def d399_l2 : List DesubTree := d401 :: d399_l3
private theorem d399_l2_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 1) 0 T 2 d399_l2 = true := checkDesubChildren_cons_of d401_ok d399_l3_ok
private def d402 : DesubTree := (DG 0 1)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 1).setS 0 1) d402 = true := rfl
private def d399_l1 : List DesubTree := d402 :: d399_l2
private theorem d399_l1_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 1) 0 T 1 d399_l1 = true := checkDesubChildren_cons_of d402_ok d399_l2_ok
private def d403 : DesubTree := (DG 0 1)
private theorem d403_ok : checkDesubTree certSigmaS10Tbl h390_st ((A0.setP 1 1).setS 0 0) d403 = true := rfl
private def d399_l0 : List DesubTree := d403 :: d399_l1
private theorem d399_l0_ok : checkDesubChildren certSigmaS10Tbl h390_st (A0.setP 1 1) 0 T 0 d399_l0 = true := checkDesubChildren_cons_of d403_ok d399_l1_ok
private def d399 : DesubTree := BS 0 d399_l0
private theorem d399_ok : checkDesubTree certSigmaS10Tbl h390_st (A0.setP 1 1) d399 = true := checkDesubTree_branchS_of rfl d399_l0_ok
private def d391_l1 : List DesubTree := d399 :: d391_l2
private theorem d391_l1_ok : checkDesubChildren certSigmaS10Tbl h390_st A0 1 F 1 d391_l1 = true := checkDesubChildren_cons_of d399_ok d391_l2_ok
private def d404 : DesubTree := (DR 8)
private theorem d404_ok : checkDesubTree certSigmaS10Tbl h390_st (A0.setP 1 0) d404 = true := rfl
private def d391_l0 : List DesubTree := d404 :: d391_l1
private theorem d391_l0_ok : checkDesubChildren certSigmaS10Tbl h390_st A0 1 F 0 d391_l0 = true := checkDesubChildren_cons_of d404_ok d391_l1_ok
private def d391 : DesubTree := BP 1 d391_l0
private theorem d391_ok : checkDesubTree certSigmaS10Tbl h390_st A0 d391 = true := checkDesubTree_branchP_of rfl d391_l0_ok
private def h390 : HereWit := HD d391
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F] h390 = true := checkHereWit_deadDesub_of (st' := h390_st) rfl d391_ok
private def t405 : ShortTree := PF
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,F] t405 = true := rfl
private def h407 : HereWit := (HS (SW 511 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T] h407 = true := rfl
private def h409 : HereWit := (HS (SW 512 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F] h409 = true := rfl
private def h411_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 7)
private def d412_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d412_tl_ok : checkDesubChildren certSigmaS10Tbl h411_st A0 1 F 2 d412_tl = true := rfl
private def d413_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d413_tl_ok : checkDesubChildren certSigmaS10Tbl h411_st (A0.setP 1 1) 0 T 4 d413_tl = true := rfl
private def d414 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d414_ok : checkDesubTree certSigmaS10Tbl h411_st ((A0.setP 1 1).setS 0 3) d414 = true := rfl
private def d413_l3 : List DesubTree := d414 :: d413_tl
private theorem d413_l3_ok : checkDesubChildren certSigmaS10Tbl h411_st (A0.setP 1 1) 0 T 3 d413_l3 = true := checkDesubChildren_cons_of d414_ok d413_tl_ok
private def d415 : DesubTree := (DG 0 1)
private theorem d415_ok : checkDesubTree certSigmaS10Tbl h411_st ((A0.setP 1 1).setS 0 2) d415 = true := rfl
private def d413_l2 : List DesubTree := d415 :: d413_l3
private theorem d413_l2_ok : checkDesubChildren certSigmaS10Tbl h411_st (A0.setP 1 1) 0 T 2 d413_l2 = true := checkDesubChildren_cons_of d415_ok d413_l3_ok
private def d416 : DesubTree := (DG 0 1)
private theorem d416_ok : checkDesubTree certSigmaS10Tbl h411_st ((A0.setP 1 1).setS 0 1) d416 = true := rfl
private def d413_l1 : List DesubTree := d416 :: d413_l2
private theorem d413_l1_ok : checkDesubChildren certSigmaS10Tbl h411_st (A0.setP 1 1) 0 T 1 d413_l1 = true := checkDesubChildren_cons_of d416_ok d413_l2_ok
private def d417 : DesubTree := (DG 0 1)
private theorem d417_ok : checkDesubTree certSigmaS10Tbl h411_st ((A0.setP 1 1).setS 0 0) d417 = true := rfl
private def d413_l0 : List DesubTree := d417 :: d413_l1
private theorem d413_l0_ok : checkDesubChildren certSigmaS10Tbl h411_st (A0.setP 1 1) 0 T 0 d413_l0 = true := checkDesubChildren_cons_of d417_ok d413_l1_ok
private def d413 : DesubTree := BS 0 d413_l0
private theorem d413_ok : checkDesubTree certSigmaS10Tbl h411_st (A0.setP 1 1) d413 = true := checkDesubTree_branchS_of rfl d413_l0_ok
private def d412_l1 : List DesubTree := d413 :: d412_tl
private theorem d412_l1_ok : checkDesubChildren certSigmaS10Tbl h411_st A0 1 F 1 d412_l1 = true := checkDesubChildren_cons_of d413_ok d412_tl_ok
private def d418 : DesubTree := (DR 8)
private theorem d418_ok : checkDesubTree certSigmaS10Tbl h411_st (A0.setP 1 0) d418 = true := rfl
private def d412_l0 : List DesubTree := d418 :: d412_l1
private theorem d412_l0_ok : checkDesubChildren certSigmaS10Tbl h411_st A0 1 F 0 d412_l0 = true := checkDesubChildren_cons_of d418_ok d412_l1_ok
private def d412 : DesubTree := BP 1 d412_l0
private theorem d412_ok : checkDesubTree certSigmaS10Tbl h411_st A0 d412 = true := checkDesubTree_branchP_of rfl d412_l0_ok
private def h411 : HereWit := HD d412
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,F] h411 = true := checkHereWit_deadDesub_of (st' := h411_st) rfl d412_ok
private def t419 : ShortTree := PF
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,F] t419 = true := rfl
private def h421_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T])] 7)
private def d422_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d422_tl_ok : checkDesubChildren certSigmaS10Tbl h421_st A0 1 F 2 d422_tl = true := rfl
private def d423_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d423_tl_ok : checkDesubChildren certSigmaS10Tbl h421_st (A0.setP 1 1) 0 T 4 d423_tl = true := rfl
private def d424 : DesubTree := (BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d424_ok : checkDesubTree certSigmaS10Tbl h421_st ((A0.setP 1 1).setS 0 3) d424 = true := rfl
private def d423_l3 : List DesubTree := d424 :: d423_tl
private theorem d423_l3_ok : checkDesubChildren certSigmaS10Tbl h421_st (A0.setP 1 1) 0 T 3 d423_l3 = true := checkDesubChildren_cons_of d424_ok d423_tl_ok
private def d425 : DesubTree := (DG 0 1)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl h421_st ((A0.setP 1 1).setS 0 2) d425 = true := rfl
private def d423_l2 : List DesubTree := d425 :: d423_l3
private theorem d423_l2_ok : checkDesubChildren certSigmaS10Tbl h421_st (A0.setP 1 1) 0 T 2 d423_l2 = true := checkDesubChildren_cons_of d425_ok d423_l3_ok
private def d426 : DesubTree := (DG 0 1)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl h421_st ((A0.setP 1 1).setS 0 1) d426 = true := rfl
private def d423_l1 : List DesubTree := d426 :: d423_l2
private theorem d423_l1_ok : checkDesubChildren certSigmaS10Tbl h421_st (A0.setP 1 1) 0 T 1 d423_l1 = true := checkDesubChildren_cons_of d426_ok d423_l2_ok
private def d427 : DesubTree := (DG 0 1)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl h421_st ((A0.setP 1 1).setS 0 0) d427 = true := rfl
private def d423_l0 : List DesubTree := d427 :: d423_l1
private theorem d423_l0_ok : checkDesubChildren certSigmaS10Tbl h421_st (A0.setP 1 1) 0 T 0 d423_l0 = true := checkDesubChildren_cons_of d427_ok d423_l1_ok
private def d423 : DesubTree := BS 0 d423_l0
private theorem d423_ok : checkDesubTree certSigmaS10Tbl h421_st (A0.setP 1 1) d423 = true := checkDesubTree_branchS_of rfl d423_l0_ok
private def d422_l1 : List DesubTree := d423 :: d422_tl
private theorem d422_l1_ok : checkDesubChildren certSigmaS10Tbl h421_st A0 1 F 1 d422_l1 = true := checkDesubChildren_cons_of d423_ok d422_tl_ok
private def d428 : DesubTree := (DR 8)
private theorem d428_ok : checkDesubTree certSigmaS10Tbl h421_st (A0.setP 1 0) d428 = true := rfl
private def d422_l0 : List DesubTree := d428 :: d422_l1
private theorem d422_l0_ok : checkDesubChildren certSigmaS10Tbl h421_st A0 1 F 0 d422_l0 = true := checkDesubChildren_cons_of d428_ok d422_l1_ok
private def d422 : DesubTree := BP 1 d422_l0
private theorem d422_ok : checkDesubTree certSigmaS10Tbl h421_st A0 d422 = true := checkDesubTree_branchP_of rfl d422_l0_ok
private def h421 : HereWit := HD d422
private theorem h421_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,F,T] h421 = true := checkHereWit_deadDesub_of (st' := h421_st) rfl d422_ok
private def h430 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,F,T,F] h430 = true := rfl
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,F,F] t431 = true := rfl
private def h433_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d434_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d434_tl_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 7 d434_tl = true := rfl
private def d435_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d435_tl_ok : checkDesubChildren certSigmaS10Tbl h433_st (A0.setS 1 6) 0 F 4 d435_tl = true := rfl
private def d436 : DesubTree := (DG 0 0)
private theorem d436_ok : checkDesubTree certSigmaS10Tbl h433_st ((A0.setS 1 6).setP 0 3) d436 = true := rfl
private def d435_l3 : List DesubTree := d436 :: d435_tl
private theorem d435_l3_ok : checkDesubChildren certSigmaS10Tbl h433_st (A0.setS 1 6) 0 F 3 d435_l3 = true := checkDesubChildren_cons_of d436_ok d435_tl_ok
private def d437 : DesubTree := (DG 0 0)
private theorem d437_ok : checkDesubTree certSigmaS10Tbl h433_st ((A0.setS 1 6).setP 0 2) d437 = true := rfl
private def d435_l2 : List DesubTree := d437 :: d435_l3
private theorem d435_l2_ok : checkDesubChildren certSigmaS10Tbl h433_st (A0.setS 1 6) 0 F 2 d435_l2 = true := checkDesubChildren_cons_of d437_ok d435_l3_ok
private def d438 : DesubTree := (DG 0 0)
private theorem d438_ok : checkDesubTree certSigmaS10Tbl h433_st ((A0.setS 1 6).setP 0 1) d438 = true := rfl
private def d435_l1 : List DesubTree := d438 :: d435_l2
private theorem d435_l1_ok : checkDesubChildren certSigmaS10Tbl h433_st (A0.setS 1 6) 0 F 1 d435_l1 = true := checkDesubChildren_cons_of d438_ok d435_l2_ok
private def d439 : DesubTree := (DG 0 0)
private theorem d439_ok : checkDesubTree certSigmaS10Tbl h433_st ((A0.setS 1 6).setP 0 0) d439 = true := rfl
private def d435_l0 : List DesubTree := d439 :: d435_l1
private theorem d435_l0_ok : checkDesubChildren certSigmaS10Tbl h433_st (A0.setS 1 6) 0 F 0 d435_l0 = true := checkDesubChildren_cons_of d439_ok d435_l1_ok
private def d435 : DesubTree := BP 0 d435_l0
private theorem d435_ok : checkDesubTree certSigmaS10Tbl h433_st (A0.setS 1 6) d435 = true := checkDesubTree_branchP_of rfl d435_l0_ok
private def d434_l6 : List DesubTree := d435 :: d434_tl
private theorem d434_l6_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 6 d434_l6 = true := checkDesubChildren_cons_of d435_ok d434_tl_ok
private def d440 : DesubTree := (DL 8)
private theorem d440_ok : checkDesubTree certSigmaS10Tbl h433_st (A0.setS 1 5) d440 = true := rfl
private def d434_l5 : List DesubTree := d440 :: d434_l6
private theorem d434_l5_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 5 d434_l5 = true := checkDesubChildren_cons_of d440_ok d434_l6_ok
private def d441 : DesubTree := (DL 8)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl h433_st (A0.setS 1 4) d441 = true := rfl
private def d434_l4 : List DesubTree := d441 :: d434_l5
private theorem d434_l4_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 4 d434_l4 = true := checkDesubChildren_cons_of d441_ok d434_l5_ok
private def d442 : DesubTree := (DL 8)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl h433_st (A0.setS 1 3) d442 = true := rfl
private def d434_l3 : List DesubTree := d442 :: d434_l4
private theorem d434_l3_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 3 d434_l3 = true := checkDesubChildren_cons_of d442_ok d434_l4_ok
private def d443 : DesubTree := (DL 8)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl h433_st (A0.setS 1 2) d443 = true := rfl
private def d434_l2 : List DesubTree := d443 :: d434_l3
private theorem d434_l2_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 2 d434_l2 = true := checkDesubChildren_cons_of d443_ok d434_l3_ok
private def d444 : DesubTree := (DL 8)
private theorem d444_ok : checkDesubTree certSigmaS10Tbl h433_st (A0.setS 1 1) d444 = true := rfl
private def d434_l1 : List DesubTree := d444 :: d434_l2
private theorem d434_l1_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 1 d434_l1 = true := checkDesubChildren_cons_of d444_ok d434_l2_ok
private def d445 : DesubTree := (DL 8)
private theorem d445_ok : checkDesubTree certSigmaS10Tbl h433_st (A0.setS 1 0) d445 = true := rfl
private def d434_l0 : List DesubTree := d445 :: d434_l1
private theorem d434_l0_ok : checkDesubChildren certSigmaS10Tbl h433_st A0 1 T 0 d434_l0 = true := checkDesubChildren_cons_of d445_ok d434_l1_ok
private def d434 : DesubTree := BS 1 d434_l0
private theorem d434_ok : checkDesubTree certSigmaS10Tbl h433_st A0 d434 = true := checkDesubTree_branchS_of rfl d434_l0_ok
private def h433 : HereWit := HD d434
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,F,T,F,T] h433 = true := checkHereWit_deadDesub_of (st' := h433_st) rfl d434_ok
private def t446 : ShortTree := PF
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,F,T,F] t446 = true := rfl
private def t447 : ShortTree := (SL (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,F,T,T] t447 = true := rfl
private def t432 : ShortTree := SN (some h433) t446 t447
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,F,T] t432 = true := checkShortTree_node_of h433_ok t446_ok t447_ok
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def h449 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h449_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,F,T,T] h449 = true := rfl
private def h451 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,F,T,T,F] h451 = true := rfl
private def h453_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F])] 7)
private def d454_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d454_tl_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 7 d454_tl = true := rfl
private def d455_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d455_tl_ok : checkDesubChildren certSigmaS10Tbl h453_st (A0.setS 1 6) 0 F 4 d455_tl = true := rfl
private def d456 : DesubTree := (DG 0 0)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl h453_st ((A0.setS 1 6).setP 0 3) d456 = true := rfl
private def d455_l3 : List DesubTree := d456 :: d455_tl
private theorem d455_l3_ok : checkDesubChildren certSigmaS10Tbl h453_st (A0.setS 1 6) 0 F 3 d455_l3 = true := checkDesubChildren_cons_of d456_ok d455_tl_ok
private def d457 : DesubTree := (DG 0 0)
private theorem d457_ok : checkDesubTree certSigmaS10Tbl h453_st ((A0.setS 1 6).setP 0 2) d457 = true := rfl
private def d455_l2 : List DesubTree := d457 :: d455_l3
private theorem d455_l2_ok : checkDesubChildren certSigmaS10Tbl h453_st (A0.setS 1 6) 0 F 2 d455_l2 = true := checkDesubChildren_cons_of d457_ok d455_l3_ok
private def d458 : DesubTree := (DG 0 0)
private theorem d458_ok : checkDesubTree certSigmaS10Tbl h453_st ((A0.setS 1 6).setP 0 1) d458 = true := rfl
private def d455_l1 : List DesubTree := d458 :: d455_l2
private theorem d455_l1_ok : checkDesubChildren certSigmaS10Tbl h453_st (A0.setS 1 6) 0 F 1 d455_l1 = true := checkDesubChildren_cons_of d458_ok d455_l2_ok
private def d459 : DesubTree := (DG 0 0)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl h453_st ((A0.setS 1 6).setP 0 0) d459 = true := rfl
private def d455_l0 : List DesubTree := d459 :: d455_l1
private theorem d455_l0_ok : checkDesubChildren certSigmaS10Tbl h453_st (A0.setS 1 6) 0 F 0 d455_l0 = true := checkDesubChildren_cons_of d459_ok d455_l1_ok
private def d455 : DesubTree := BP 0 d455_l0
private theorem d455_ok : checkDesubTree certSigmaS10Tbl h453_st (A0.setS 1 6) d455 = true := checkDesubTree_branchP_of rfl d455_l0_ok
private def d454_l6 : List DesubTree := d455 :: d454_tl
private theorem d454_l6_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 6 d454_l6 = true := checkDesubChildren_cons_of d455_ok d454_tl_ok
private def d460 : DesubTree := (DL 8)
private theorem d460_ok : checkDesubTree certSigmaS10Tbl h453_st (A0.setS 1 5) d460 = true := rfl
private def d454_l5 : List DesubTree := d460 :: d454_l6
private theorem d454_l5_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 5 d454_l5 = true := checkDesubChildren_cons_of d460_ok d454_l6_ok
private def d461 : DesubTree := (DL 8)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl h453_st (A0.setS 1 4) d461 = true := rfl
private def d454_l4 : List DesubTree := d461 :: d454_l5
private theorem d454_l4_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 4 d454_l4 = true := checkDesubChildren_cons_of d461_ok d454_l5_ok
private def d462 : DesubTree := (DL 8)
private theorem d462_ok : checkDesubTree certSigmaS10Tbl h453_st (A0.setS 1 3) d462 = true := rfl
private def d454_l3 : List DesubTree := d462 :: d454_l4
private theorem d454_l3_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 3 d454_l3 = true := checkDesubChildren_cons_of d462_ok d454_l4_ok
private def d463 : DesubTree := (DL 8)
private theorem d463_ok : checkDesubTree certSigmaS10Tbl h453_st (A0.setS 1 2) d463 = true := rfl
private def d454_l2 : List DesubTree := d463 :: d454_l3
private theorem d454_l2_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 2 d454_l2 = true := checkDesubChildren_cons_of d463_ok d454_l3_ok
private def d464 : DesubTree := (DL 8)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl h453_st (A0.setS 1 1) d464 = true := rfl
private def d454_l1 : List DesubTree := d464 :: d454_l2
private theorem d454_l1_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 1 d454_l1 = true := checkDesubChildren_cons_of d464_ok d454_l2_ok
private def d465 : DesubTree := (DL 8)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl h453_st (A0.setS 1 0) d465 = true := rfl
private def d454_l0 : List DesubTree := d465 :: d454_l1
private theorem d454_l0_ok : checkDesubChildren certSigmaS10Tbl h453_st A0 1 T 0 d454_l0 = true := checkDesubChildren_cons_of d465_ok d454_l1_ok
private def d454 : DesubTree := BS 1 d454_l0
private theorem d454_ok : checkDesubTree certSigmaS10Tbl h453_st A0 d454 = true := checkDesubTree_branchS_of rfl d454_l0_ok
private def h453 : HereWit := HD d454
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,F,T,T,F,F] h453 = true := checkHereWit_deadDesub_of (st' := h453_st) rfl d454_ok
private def t452 : ShortTree := SL h453
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,T,F,F] t452 = true := checkShortTree_leaf_of rfl h453_ok
private def t466 : ShortTree := PF
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,T,F,T] t466 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t466
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,T,F] t450 = true := checkShortTree_node_of h451_ok t452_ok t466_ok
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,T,T] t467 = true := rfl
private def t448 : ShortTree := SN (some h449) t450 t467
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T,T] t448 = true := checkShortTree_node_of h449_ok t450_ok t467_ok
private def t420 : ShortTree := SN (some h421) t429 t448
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F,T] t420 = true := checkShortTree_node_of h421_ok t429_ok t448_ok
private def t410 : ShortTree := SN (some h411) t419 t420
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,F] t410 = true := checkShortTree_node_of h411_ok t419_ok t420_ok
private def h469_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T])] 7)
private def d470_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 7 d470_tl = true := rfl
private def d471_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d471_tl_ok : checkDesubChildren certSigmaS10Tbl h469_st (A0.setS 1 6) 0 F 4 d471_tl = true := rfl
private def d472 : DesubTree := (DG 0 0)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl h469_st ((A0.setS 1 6).setP 0 3) d472 = true := rfl
private def d471_l3 : List DesubTree := d472 :: d471_tl
private theorem d471_l3_ok : checkDesubChildren certSigmaS10Tbl h469_st (A0.setS 1 6) 0 F 3 d471_l3 = true := checkDesubChildren_cons_of d472_ok d471_tl_ok
private def d473 : DesubTree := (DG 0 0)
private theorem d473_ok : checkDesubTree certSigmaS10Tbl h469_st ((A0.setS 1 6).setP 0 2) d473 = true := rfl
private def d471_l2 : List DesubTree := d473 :: d471_l3
private theorem d471_l2_ok : checkDesubChildren certSigmaS10Tbl h469_st (A0.setS 1 6) 0 F 2 d471_l2 = true := checkDesubChildren_cons_of d473_ok d471_l3_ok
private def d474 : DesubTree := (DG 0 0)
private theorem d474_ok : checkDesubTree certSigmaS10Tbl h469_st ((A0.setS 1 6).setP 0 1) d474 = true := rfl
private def d471_l1 : List DesubTree := d474 :: d471_l2
private theorem d471_l1_ok : checkDesubChildren certSigmaS10Tbl h469_st (A0.setS 1 6) 0 F 1 d471_l1 = true := checkDesubChildren_cons_of d474_ok d471_l2_ok
private def d475 : DesubTree := (DG 0 0)
private theorem d475_ok : checkDesubTree certSigmaS10Tbl h469_st ((A0.setS 1 6).setP 0 0) d475 = true := rfl
private def d471_l0 : List DesubTree := d475 :: d471_l1
private theorem d471_l0_ok : checkDesubChildren certSigmaS10Tbl h469_st (A0.setS 1 6) 0 F 0 d471_l0 = true := checkDesubChildren_cons_of d475_ok d471_l1_ok
private def d471 : DesubTree := BP 0 d471_l0
private theorem d471_ok : checkDesubTree certSigmaS10Tbl h469_st (A0.setS 1 6) d471 = true := checkDesubTree_branchP_of rfl d471_l0_ok
private def d470_l6 : List DesubTree := d471 :: d470_tl
private theorem d470_l6_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 6 d470_l6 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d476 : DesubTree := (DL 8)
private theorem d476_ok : checkDesubTree certSigmaS10Tbl h469_st (A0.setS 1 5) d476 = true := rfl
private def d470_l5 : List DesubTree := d476 :: d470_l6
private theorem d470_l5_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 5 d470_l5 = true := checkDesubChildren_cons_of d476_ok d470_l6_ok
private def d477 : DesubTree := (DL 8)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl h469_st (A0.setS 1 4) d477 = true := rfl
private def d470_l4 : List DesubTree := d477 :: d470_l5
private theorem d470_l4_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 4 d470_l4 = true := checkDesubChildren_cons_of d477_ok d470_l5_ok
private def d478 : DesubTree := (DL 8)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl h469_st (A0.setS 1 3) d478 = true := rfl
private def d470_l3 : List DesubTree := d478 :: d470_l4
private theorem d470_l3_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 3 d470_l3 = true := checkDesubChildren_cons_of d478_ok d470_l4_ok
private def d479 : DesubTree := (DL 8)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl h469_st (A0.setS 1 2) d479 = true := rfl
private def d470_l2 : List DesubTree := d479 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 2 d470_l2 = true := checkDesubChildren_cons_of d479_ok d470_l3_ok
private def d480 : DesubTree := (DL 8)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl h469_st (A0.setS 1 1) d480 = true := rfl
private def d470_l1 : List DesubTree := d480 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 1 d470_l1 = true := checkDesubChildren_cons_of d480_ok d470_l2_ok
private def d481 : DesubTree := (DL 8)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl h469_st (A0.setS 1 0) d481 = true := rfl
private def d470_l0 : List DesubTree := d481 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS10Tbl h469_st A0 1 T 0 d470_l0 = true := checkDesubChildren_cons_of d481_ok d470_l1_ok
private def d470 : DesubTree := BS 1 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS10Tbl h469_st A0 d470 = true := checkDesubTree_branchS_of rfl d470_l0_ok
private def h469 : HereWit := HD d470
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,T] h469 = true := checkHereWit_deadDesub_of (st' := h469_st) rfl d470_ok
private def t482 : ShortTree := PF
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,F] t482 = true := rfl
private def h484 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,T,T] h484 = true := rfl
private def h486 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,T,T,F] h486 = true := rfl
private def h488 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,F,T,T,F,F] h488 = true := rfl
private def t489 : ShortTree := PF
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,T,F,F,F] t489 = true := rfl
private def t490 : ShortTree := (SL (HS (SW 513 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,T,F,F,T] t490 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,T,F,F] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,T,F,T] t491 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t491
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,T,F] t485 = true := checkShortTree_node_of h486_ok t487_ok t491_ok
private def t492 : ShortTree := PF
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,T,T] t492 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t492
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T,T] t483 = true := checkShortTree_node_of h484_ok t485_ok t492_ok
private def t468 : ShortTree := SN (some h469) t482 t483
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F,T] t468 = true := checkShortTree_node_of h469_ok t482_ok t483_ok
private def t408 : ShortTree := SN (some h409) t410 t468
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,F] t408 = true := checkShortTree_node_of h409_ok t410_ok t468_ok
private def h494 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h494_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,T] h494 = true := rfl
private def h496 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h496_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,T,F] h496 = true := rfl
private def h498_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F])] 7)
private def d499_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d499_tl_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 7 d499_tl = true := rfl
private def d500_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d500_tl_ok : checkDesubChildren certSigmaS10Tbl h498_st (A0.setS 1 6) 0 F 4 d500_tl = true := rfl
private def d501 : DesubTree := (DG 0 0)
private theorem d501_ok : checkDesubTree certSigmaS10Tbl h498_st ((A0.setS 1 6).setP 0 3) d501 = true := rfl
private def d500_l3 : List DesubTree := d501 :: d500_tl
private theorem d500_l3_ok : checkDesubChildren certSigmaS10Tbl h498_st (A0.setS 1 6) 0 F 3 d500_l3 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d502 : DesubTree := (DG 0 0)
private theorem d502_ok : checkDesubTree certSigmaS10Tbl h498_st ((A0.setS 1 6).setP 0 2) d502 = true := rfl
private def d500_l2 : List DesubTree := d502 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS10Tbl h498_st (A0.setS 1 6) 0 F 2 d500_l2 = true := checkDesubChildren_cons_of d502_ok d500_l3_ok
private def d503 : DesubTree := (DG 0 0)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl h498_st ((A0.setS 1 6).setP 0 1) d503 = true := rfl
private def d500_l1 : List DesubTree := d503 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS10Tbl h498_st (A0.setS 1 6) 0 F 1 d500_l1 = true := checkDesubChildren_cons_of d503_ok d500_l2_ok
private def d504 : DesubTree := (DG 0 0)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl h498_st ((A0.setS 1 6).setP 0 0) d504 = true := rfl
private def d500_l0 : List DesubTree := d504 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS10Tbl h498_st (A0.setS 1 6) 0 F 0 d500_l0 = true := checkDesubChildren_cons_of d504_ok d500_l1_ok
private def d500 : DesubTree := BP 0 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 1 6) d500 = true := checkDesubTree_branchP_of rfl d500_l0_ok
private def d499_l6 : List DesubTree := d500 :: d499_tl
private theorem d499_l6_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 6 d499_l6 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d505 : DesubTree := (DL 8)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 1 5) d505 = true := rfl
private def d499_l5 : List DesubTree := d505 :: d499_l6
private theorem d499_l5_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 5 d499_l5 = true := checkDesubChildren_cons_of d505_ok d499_l6_ok
private def d506 : DesubTree := (DL 8)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 1 4) d506 = true := rfl
private def d499_l4 : List DesubTree := d506 :: d499_l5
private theorem d499_l4_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 4 d499_l4 = true := checkDesubChildren_cons_of d506_ok d499_l5_ok
private def d507 : DesubTree := (DL 8)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 1 3) d507 = true := rfl
private def d499_l3 : List DesubTree := d507 :: d499_l4
private theorem d499_l3_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 3 d499_l3 = true := checkDesubChildren_cons_of d507_ok d499_l4_ok
private def d508 : DesubTree := (DL 8)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 1 2) d508 = true := rfl
private def d499_l2 : List DesubTree := d508 :: d499_l3
private theorem d499_l2_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 2 d499_l2 = true := checkDesubChildren_cons_of d508_ok d499_l3_ok
private def d509 : DesubTree := (DL 8)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 1 1) d509 = true := rfl
private def d499_l1 : List DesubTree := d509 :: d499_l2
private theorem d499_l1_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 1 d499_l1 = true := checkDesubChildren_cons_of d509_ok d499_l2_ok
private def d510 : DesubTree := (DL 8)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 1 0) d510 = true := rfl
private def d499_l0 : List DesubTree := d510 :: d499_l1
private theorem d499_l0_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 1 T 0 d499_l0 = true := checkDesubChildren_cons_of d510_ok d499_l1_ok
private def d499 : DesubTree := BS 1 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS10Tbl h498_st A0 d499 = true := checkDesubTree_branchS_of rfl d499_l0_ok
private def h498 : HereWit := HD d499
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,T,F,F] h498 = true := checkHereWit_deadDesub_of (st' := h498_st) rfl d499_ok
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,F,F] t511 = true := rfl
private def h513 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h513_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,T,F,F,T] h513 = true := rfl
private def h515_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F])] 7)
private def d516_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d516_tl_ok : checkDesubChildren certSigmaS10Tbl h515_st A0 1 F 4 d516_tl = true := rfl
private def d517_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS10Tbl h515_st (A0.setP 1 3) 0 T 5 d517_tl = true := rfl
private def d518 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d518_ok : checkDesubTree certSigmaS10Tbl h515_st ((A0.setP 1 3).setS 0 4) d518 = true := rfl
private def d517_l4 : List DesubTree := d518 :: d517_tl
private theorem d517_l4_ok : checkDesubChildren certSigmaS10Tbl h515_st (A0.setP 1 3) 0 T 4 d517_l4 = true := checkDesubChildren_cons_of d518_ok d517_tl_ok
private def d519 : DesubTree := (DG 0 1)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl h515_st ((A0.setP 1 3).setS 0 3) d519 = true := rfl
private def d517_l3 : List DesubTree := d519 :: d517_l4
private theorem d517_l3_ok : checkDesubChildren certSigmaS10Tbl h515_st (A0.setP 1 3) 0 T 3 d517_l3 = true := checkDesubChildren_cons_of d519_ok d517_l4_ok
private def d520 : DesubTree := (DG 0 1)
private theorem d520_ok : checkDesubTree certSigmaS10Tbl h515_st ((A0.setP 1 3).setS 0 2) d520 = true := rfl
private def d517_l2 : List DesubTree := d520 :: d517_l3
private theorem d517_l2_ok : checkDesubChildren certSigmaS10Tbl h515_st (A0.setP 1 3) 0 T 2 d517_l2 = true := checkDesubChildren_cons_of d520_ok d517_l3_ok
private def d521 : DesubTree := (DG 0 1)
private theorem d521_ok : checkDesubTree certSigmaS10Tbl h515_st ((A0.setP 1 3).setS 0 1) d521 = true := rfl
private def d517_l1 : List DesubTree := d521 :: d517_l2
private theorem d517_l1_ok : checkDesubChildren certSigmaS10Tbl h515_st (A0.setP 1 3) 0 T 1 d517_l1 = true := checkDesubChildren_cons_of d521_ok d517_l2_ok
private def d522 : DesubTree := (DG 0 1)
private theorem d522_ok : checkDesubTree certSigmaS10Tbl h515_st ((A0.setP 1 3).setS 0 0) d522 = true := rfl
private def d517_l0 : List DesubTree := d522 :: d517_l1
private theorem d517_l0_ok : checkDesubChildren certSigmaS10Tbl h515_st (A0.setP 1 3) 0 T 0 d517_l0 = true := checkDesubChildren_cons_of d522_ok d517_l1_ok
private def d517 : DesubTree := BS 0 d517_l0
private theorem d517_ok : checkDesubTree certSigmaS10Tbl h515_st (A0.setP 1 3) d517 = true := checkDesubTree_branchS_of rfl d517_l0_ok
private def d516_l3 : List DesubTree := d517 :: d516_tl
private theorem d516_l3_ok : checkDesubChildren certSigmaS10Tbl h515_st A0 1 F 3 d516_l3 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d523 : DesubTree := (DR 8)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl h515_st (A0.setP 1 2) d523 = true := rfl
private def d516_l2 : List DesubTree := d523 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS10Tbl h515_st A0 1 F 2 d516_l2 = true := checkDesubChildren_cons_of d523_ok d516_l3_ok
private def d524 : DesubTree := (DR 8)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl h515_st (A0.setP 1 1) d524 = true := rfl
private def d516_l1 : List DesubTree := d524 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS10Tbl h515_st A0 1 F 1 d516_l1 = true := checkDesubChildren_cons_of d524_ok d516_l2_ok
private def d525 : DesubTree := (DR 8)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl h515_st (A0.setP 1 0) d525 = true := rfl
private def d516_l0 : List DesubTree := d525 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS10Tbl h515_st A0 1 F 0 d516_l0 = true := checkDesubChildren_cons_of d525_ok d516_l1_ok
private def d516 : DesubTree := BP 1 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS10Tbl h515_st A0 d516 = true := checkDesubTree_branchP_of rfl d516_l0_ok
private def h515 : HereWit := HD d516
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,T,F,F,T,F] h515 = true := checkHereWit_deadDesub_of (st' := h515_st) rfl d516_ok
private def h527_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F])] 7)
private def d528_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d528_tl_ok : checkDesubChildren certSigmaS10Tbl h527_st A0 1 F 4 d528_tl = true := rfl
private def d529_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d529_tl_ok : checkDesubChildren certSigmaS10Tbl h527_st (A0.setP 1 3) 0 T 5 d529_tl = true := rfl
private def d530 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d530_ok : checkDesubTree certSigmaS10Tbl h527_st ((A0.setP 1 3).setS 0 4) d530 = true := rfl
private def d529_l4 : List DesubTree := d530 :: d529_tl
private theorem d529_l4_ok : checkDesubChildren certSigmaS10Tbl h527_st (A0.setP 1 3) 0 T 4 d529_l4 = true := checkDesubChildren_cons_of d530_ok d529_tl_ok
private def d531 : DesubTree := (DG 0 1)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl h527_st ((A0.setP 1 3).setS 0 3) d531 = true := rfl
private def d529_l3 : List DesubTree := d531 :: d529_l4
private theorem d529_l3_ok : checkDesubChildren certSigmaS10Tbl h527_st (A0.setP 1 3) 0 T 3 d529_l3 = true := checkDesubChildren_cons_of d531_ok d529_l4_ok
private def d532 : DesubTree := (DG 0 1)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl h527_st ((A0.setP 1 3).setS 0 2) d532 = true := rfl
private def d529_l2 : List DesubTree := d532 :: d529_l3
private theorem d529_l2_ok : checkDesubChildren certSigmaS10Tbl h527_st (A0.setP 1 3) 0 T 2 d529_l2 = true := checkDesubChildren_cons_of d532_ok d529_l3_ok
private def d533 : DesubTree := (DG 0 1)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl h527_st ((A0.setP 1 3).setS 0 1) d533 = true := rfl
private def d529_l1 : List DesubTree := d533 :: d529_l2
private theorem d529_l1_ok : checkDesubChildren certSigmaS10Tbl h527_st (A0.setP 1 3) 0 T 1 d529_l1 = true := checkDesubChildren_cons_of d533_ok d529_l2_ok
private def d534 : DesubTree := (DG 0 1)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl h527_st ((A0.setP 1 3).setS 0 0) d534 = true := rfl
private def d529_l0 : List DesubTree := d534 :: d529_l1
private theorem d529_l0_ok : checkDesubChildren certSigmaS10Tbl h527_st (A0.setP 1 3) 0 T 0 d529_l0 = true := checkDesubChildren_cons_of d534_ok d529_l1_ok
private def d529 : DesubTree := BS 0 d529_l0
private theorem d529_ok : checkDesubTree certSigmaS10Tbl h527_st (A0.setP 1 3) d529 = true := checkDesubTree_branchS_of rfl d529_l0_ok
private def d528_l3 : List DesubTree := d529 :: d528_tl
private theorem d528_l3_ok : checkDesubChildren certSigmaS10Tbl h527_st A0 1 F 3 d528_l3 = true := checkDesubChildren_cons_of d529_ok d528_tl_ok
private def d535 : DesubTree := (DR 8)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl h527_st (A0.setP 1 2) d535 = true := rfl
private def d528_l2 : List DesubTree := d535 :: d528_l3
private theorem d528_l2_ok : checkDesubChildren certSigmaS10Tbl h527_st A0 1 F 2 d528_l2 = true := checkDesubChildren_cons_of d535_ok d528_l3_ok
private def d536 : DesubTree := (DR 8)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl h527_st (A0.setP 1 1) d536 = true := rfl
private def d528_l1 : List DesubTree := d536 :: d528_l2
private theorem d528_l1_ok : checkDesubChildren certSigmaS10Tbl h527_st A0 1 F 1 d528_l1 = true := checkDesubChildren_cons_of d536_ok d528_l2_ok
private def d537 : DesubTree := (DR 8)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl h527_st (A0.setP 1 0) d537 = true := rfl
private def d528_l0 : List DesubTree := d537 :: d528_l1
private theorem d528_l0_ok : checkDesubChildren certSigmaS10Tbl h527_st A0 1 F 0 d528_l0 = true := checkDesubChildren_cons_of d537_ok d528_l1_ok
private def d528 : DesubTree := BP 1 d528_l0
private theorem d528_ok : checkDesubTree certSigmaS10Tbl h527_st A0 d528 = true := checkDesubTree_branchP_of rfl d528_l0_ok
private def h527 : HereWit := HD d528
private theorem h527_ok : checkHereWit certSigmaS10Tbl st_503 3 [F,T,T,F,F,T,T,F,F,T,F,F] h527 = true := checkHereWit_deadDesub_of (st' := h527_st) rfl d528_ok
private def t526 : ShortTree := SL h527
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,F,T,F,F] t526 = true := checkShortTree_leaf_of rfl h527_ok
private def t538 : ShortTree := PF
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,F,T,F,T] t538 = true := rfl
private def t514 : ShortTree := SN (some h515) t526 t538
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,F,T,F] t514 = true := checkShortTree_node_of h515_ok t526_ok t538_ok
private def t539 : ShortTree := PF
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,F,T,T] t539 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t539
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,F,T] t512 = true := checkShortTree_node_of h513_ok t514_ok t539_ok
private def t497 : ShortTree := SN (some h498) t511 t512
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,F] t497 = true := checkShortTree_node_of h498_ok t511_ok t512_ok
private def t540 : ShortTree := PF
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F,T] t540 = true := rfl
private def t495 : ShortTree := SN (some h496) t497 t540
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,F] t495 = true := checkShortTree_node_of h496_ok t497_ok t540_ok
private def t541 : ShortTree := PF
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T,T] t541 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t541
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T,T] t493 = true := checkShortTree_node_of h494_ok t495_ok t541_ok
private def t406 : ShortTree := SN (some h407) t408 t493
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F,T] t406 = true := checkShortTree_node_of h407_ok t408_ok t493_ok
private def t389 : ShortTree := SN (some h390) t405 t406
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,F] t389 = true := checkShortTree_node_of h390_ok t405_ok t406_ok
private def t542 : ShortTree := PF
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F,T] t542 = true := rfl
private def t373 : ShortTree := SN (some h374) t389 t542
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,F] t373 = true := checkShortTree_node_of h374_ok t389_ok t542_ok
private def t543 : ShortTree := PF
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T,T] t543 = true := rfl
private def t369 : ShortTree := SN (some h370) t373 t543
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T,T] t369 = true := checkShortTree_node_of h370_ok t373_ok t543_ok
private def t193 : ShortTree := SN (some h194) t209 t369
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F,T] t193 = true := checkShortTree_node_of h194_ok t209_ok t369_ok
private def t1 : ShortTree := SN (some h2) t3 t193
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_503 3 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t193_ok
private def h545 : HereWit := (HS (SW 685 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_503 3 [T] h545 = true := rfl
private def h547_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F]] [] []),(SF [1] [] [T,F] [T,F]),(SF [2] [] [T,F] [T,F])] 7)
private def d548_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]
private theorem d548_tl_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 1 T 6 d548_tl = true := rfl
private def d549 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d549_ok : checkDesubTree certSigmaS10Tbl h547_st (A0.setS 1 5) d549 = true := rfl
private def d548_l5 : List DesubTree := d549 :: d548_tl
private theorem d548_l5_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 1 T 5 d548_l5 = true := checkDesubChildren_cons_of d549_ok d548_tl_ok
private def d550 : DesubTree := (DL 8)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl h547_st (A0.setS 1 4) d550 = true := rfl
private def d548_l4 : List DesubTree := d550 :: d548_l5
private theorem d548_l4_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 1 T 4 d548_l4 = true := checkDesubChildren_cons_of d550_ok d548_l5_ok
private def d551 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d551_ok : checkDesubTree certSigmaS10Tbl h547_st (A0.setS 1 3) d551 = true := rfl
private def d548_l3 : List DesubTree := d551 :: d548_l4
private theorem d548_l3_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 1 T 3 d548_l3 = true := checkDesubChildren_cons_of d551_ok d548_l4_ok
private def d552 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)])
private theorem d552_ok : checkDesubTree certSigmaS10Tbl h547_st (A0.setS 1 2) d552 = true := rfl
private def d548_l2 : List DesubTree := d552 :: d548_l3
private theorem d548_l2_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 1 T 2 d548_l2 = true := checkDesubChildren_cons_of d552_ok d548_l3_ok
private def d553 : DesubTree := (DL 8)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl h547_st (A0.setS 1 1) d553 = true := rfl
private def d548_l1 : List DesubTree := d553 :: d548_l2
private theorem d548_l1_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 1 T 1 d548_l1 = true := checkDesubChildren_cons_of d553_ok d548_l2_ok
private def d554 : DesubTree := (DL 8)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl h547_st (A0.setS 1 0) d554 = true := rfl
private def d548_l0 : List DesubTree := d554 :: d548_l1
private theorem d548_l0_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 1 T 0 d548_l0 = true := checkDesubChildren_cons_of d554_ok d548_l1_ok
private def d548 : DesubTree := BS 1 d548_l0
private theorem d548_ok : checkDesubTree certSigmaS10Tbl h547_st A0 d548 = true := checkDesubTree_branchS_of rfl d548_l0_ok
private def h547 : HereWit := HD d548
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F] h547 = true := checkHereWit_deadDesub_of (st' := h547_st) rfl d548_ok
private def h556_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F]] [] []),(SF [1] [] [T,F,F] [T,F,F]),(SF [2] [] [T,F,F] [T,F,F])] 7)
private def d557_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d557_tl_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 9 d557_tl = true := rfl
private def d558 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d558_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 8) d558 = true := rfl
private def d557_l8 : List DesubTree := d558 :: d557_tl
private theorem d557_l8_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 8 d557_l8 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d559 : DesubTree := (DL 8)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 7) d559 = true := rfl
private def d557_l7 : List DesubTree := d559 :: d557_l8
private theorem d557_l7_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 7 d557_l7 = true := checkDesubChildren_cons_of d559_ok d557_l8_ok
private def d560_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d560_tl_ok : checkDesubChildren certSigmaS10Tbl h556_st (A0.setS 1 6) 0 F 4 d560_tl = true := rfl
private def d561 : DesubTree := (DG 0 0)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl h556_st ((A0.setS 1 6).setP 0 3) d561 = true := rfl
private def d560_l3 : List DesubTree := d561 :: d560_tl
private theorem d560_l3_ok : checkDesubChildren certSigmaS10Tbl h556_st (A0.setS 1 6) 0 F 3 d560_l3 = true := checkDesubChildren_cons_of d561_ok d560_tl_ok
private def d562 : DesubTree := (DG 0 0)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl h556_st ((A0.setS 1 6).setP 0 2) d562 = true := rfl
private def d560_l2 : List DesubTree := d562 :: d560_l3
private theorem d560_l2_ok : checkDesubChildren certSigmaS10Tbl h556_st (A0.setS 1 6) 0 F 2 d560_l2 = true := checkDesubChildren_cons_of d562_ok d560_l3_ok
private def d563 : DesubTree := (DG 0 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl h556_st ((A0.setS 1 6).setP 0 1) d563 = true := rfl
private def d560_l1 : List DesubTree := d563 :: d560_l2
private theorem d560_l1_ok : checkDesubChildren certSigmaS10Tbl h556_st (A0.setS 1 6) 0 F 1 d560_l1 = true := checkDesubChildren_cons_of d563_ok d560_l2_ok
private def d564 : DesubTree := (DG 0 0)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl h556_st ((A0.setS 1 6).setP 0 0) d564 = true := rfl
private def d560_l0 : List DesubTree := d564 :: d560_l1
private theorem d560_l0_ok : checkDesubChildren certSigmaS10Tbl h556_st (A0.setS 1 6) 0 F 0 d560_l0 = true := checkDesubChildren_cons_of d564_ok d560_l1_ok
private def d560 : DesubTree := BP 0 d560_l0
private theorem d560_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 6) d560 = true := checkDesubTree_branchP_of rfl d560_l0_ok
private def d557_l6 : List DesubTree := d560 :: d557_l7
private theorem d557_l6_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 6 d557_l6 = true := checkDesubChildren_cons_of d560_ok d557_l7_ok
private def d565 : DesubTree := (DL 8)
private theorem d565_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 5) d565 = true := rfl
private def d557_l5 : List DesubTree := d565 :: d557_l6
private theorem d557_l5_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 5 d557_l5 = true := checkDesubChildren_cons_of d565_ok d557_l6_ok
private def d566 : DesubTree := (DL 8)
private theorem d566_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 4) d566 = true := rfl
private def d557_l4 : List DesubTree := d566 :: d557_l5
private theorem d557_l4_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 4 d557_l4 = true := checkDesubChildren_cons_of d566_ok d557_l5_ok
private def d567 : DesubTree := (DL 8)
private theorem d567_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 3) d567 = true := rfl
private def d557_l3 : List DesubTree := d567 :: d557_l4
private theorem d557_l3_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 3 d557_l3 = true := checkDesubChildren_cons_of d567_ok d557_l4_ok
private def d568 : DesubTree := (DL 8)
private theorem d568_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 2) d568 = true := rfl
private def d557_l2 : List DesubTree := d568 :: d557_l3
private theorem d557_l2_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 2 d557_l2 = true := checkDesubChildren_cons_of d568_ok d557_l3_ok
private def d569 : DesubTree := (DL 8)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 1) d569 = true := rfl
private def d557_l1 : List DesubTree := d569 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 1 d557_l1 = true := checkDesubChildren_cons_of d569_ok d557_l2_ok
private def d570 : DesubTree := (DL 8)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl h556_st (A0.setS 1 0) d570 = true := rfl
private def d557_l0 : List DesubTree := d570 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS10Tbl h556_st A0 1 T 0 d557_l0 = true := checkDesubChildren_cons_of d570_ok d557_l1_ok
private def d557 : DesubTree := BS 1 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS10Tbl h556_st A0 d557 = true := checkDesubTree_branchS_of rfl d557_l0_ok
private def h556 : HereWit := HD d557
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F] h556 = true := checkHereWit_deadDesub_of (st' := h556_st) rfl d557_ok
private def t571 : ShortTree := PF
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,F] t571 = true := rfl
private def h573_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T]] [] []),(SF [1] [] [T,F,F,T] [T,F,F,T]),(SF [2] [] [T,F,F,T] [T,F,F,T])] 7)
private def d574_tl : List DesubTree := [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8)]
private theorem d574_tl_ok : checkDesubChildren certSigmaS10Tbl h573_st A0 1 T 5 d574_tl = true := rfl
private def d575 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d575_ok : checkDesubTree certSigmaS10Tbl h573_st (A0.setS 1 4) d575 = true := rfl
private def d574_l4 : List DesubTree := d575 :: d574_tl
private theorem d574_l4_ok : checkDesubChildren certSigmaS10Tbl h573_st A0 1 T 4 d574_l4 = true := checkDesubChildren_cons_of d575_ok d574_tl_ok
private def d576 : DesubTree := (DL 8)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl h573_st (A0.setS 1 3) d576 = true := rfl
private def d574_l3 : List DesubTree := d576 :: d574_l4
private theorem d574_l3_ok : checkDesubChildren certSigmaS10Tbl h573_st A0 1 T 3 d574_l3 = true := checkDesubChildren_cons_of d576_ok d574_l4_ok
private def d577 : DesubTree := (DL 8)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl h573_st (A0.setS 1 2) d577 = true := rfl
private def d574_l2 : List DesubTree := d577 :: d574_l3
private theorem d574_l2_ok : checkDesubChildren certSigmaS10Tbl h573_st A0 1 T 2 d574_l2 = true := checkDesubChildren_cons_of d577_ok d574_l3_ok
private def d578 : DesubTree := (DL 8)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl h573_st (A0.setS 1 1) d578 = true := rfl
private def d574_l1 : List DesubTree := d578 :: d574_l2
private theorem d574_l1_ok : checkDesubChildren certSigmaS10Tbl h573_st A0 1 T 1 d574_l1 = true := checkDesubChildren_cons_of d578_ok d574_l2_ok
private def d579 : DesubTree := (BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d579_ok : checkDesubTree certSigmaS10Tbl h573_st (A0.setS 1 0) d579 = true := rfl
private def d574_l0 : List DesubTree := d579 :: d574_l1
private theorem d574_l0_ok : checkDesubChildren certSigmaS10Tbl h573_st A0 1 T 0 d574_l0 = true := checkDesubChildren_cons_of d579_ok d574_l1_ok
private def d574 : DesubTree := BS 1 d574_l0
private theorem d574_ok : checkDesubTree certSigmaS10Tbl h573_st A0 d574 = true := checkDesubTree_branchS_of rfl d574_l0_ok
private def h573 : HereWit := HD d574
private theorem h573_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T] h573 = true := checkHereWit_deadDesub_of (st' := h573_st) rfl d574_ok
private def h581_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [2] [] [T,F,F,T,F] [T,F,F,T,F])] 7)
private def d582_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]
private theorem d582_tl_ok : checkDesubChildren certSigmaS10Tbl h581_st A0 1 T 6 d582_tl = true := rfl
private def d583 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d583_ok : checkDesubTree certSigmaS10Tbl h581_st (A0.setS 1 5) d583 = true := rfl
private def d582_l5 : List DesubTree := d583 :: d582_tl
private theorem d582_l5_ok : checkDesubChildren certSigmaS10Tbl h581_st A0 1 T 5 d582_l5 = true := checkDesubChildren_cons_of d583_ok d582_tl_ok
private def d584 : DesubTree := (DL 8)
private theorem d584_ok : checkDesubTree certSigmaS10Tbl h581_st (A0.setS 1 4) d584 = true := rfl
private def d582_l4 : List DesubTree := d584 :: d582_l5
private theorem d582_l4_ok : checkDesubChildren certSigmaS10Tbl h581_st A0 1 T 4 d582_l4 = true := checkDesubChildren_cons_of d584_ok d582_l5_ok
private def d585 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d585_ok : checkDesubTree certSigmaS10Tbl h581_st (A0.setS 1 3) d585 = true := rfl
private def d582_l3 : List DesubTree := d585 :: d582_l4
private theorem d582_l3_ok : checkDesubChildren certSigmaS10Tbl h581_st A0 1 T 3 d582_l3 = true := checkDesubChildren_cons_of d585_ok d582_l4_ok
private def d586 : DesubTree := (DL 8)
private theorem d586_ok : checkDesubTree certSigmaS10Tbl h581_st (A0.setS 1 2) d586 = true := rfl
private def d582_l2 : List DesubTree := d586 :: d582_l3
private theorem d582_l2_ok : checkDesubChildren certSigmaS10Tbl h581_st A0 1 T 2 d582_l2 = true := checkDesubChildren_cons_of d586_ok d582_l3_ok
private def d587 : DesubTree := (DL 8)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl h581_st (A0.setS 1 1) d587 = true := rfl
private def d582_l1 : List DesubTree := d587 :: d582_l2
private theorem d582_l1_ok : checkDesubChildren certSigmaS10Tbl h581_st A0 1 T 1 d582_l1 = true := checkDesubChildren_cons_of d587_ok d582_l2_ok
private def d588 : DesubTree := (DL 8)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl h581_st (A0.setS 1 0) d588 = true := rfl
private def d582_l0 : List DesubTree := d588 :: d582_l1
private theorem d582_l0_ok : checkDesubChildren certSigmaS10Tbl h581_st A0 1 T 0 d582_l0 = true := checkDesubChildren_cons_of d588_ok d582_l1_ok
private def d582 : DesubTree := BS 1 d582_l0
private theorem d582_ok : checkDesubTree certSigmaS10Tbl h581_st A0 d582 = true := checkDesubTree_branchS_of rfl d582_l0_ok
private def h581 : HereWit := HD d582
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F] h581 = true := checkHereWit_deadDesub_of (st' := h581_st) rfl d582_ok
private def h590_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F]] [] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F,F])] 7)
private def d591_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d591_tl_ok : checkDesubChildren certSigmaS10Tbl h590_st A0 1 F 4 d591_tl = true := rfl
private def d592_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d592_tl_ok : checkDesubChildren certSigmaS10Tbl h590_st (A0.setP 1 3) 0 T 5 d592_tl = true := rfl
private def d593 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d593_ok : checkDesubTree certSigmaS10Tbl h590_st ((A0.setP 1 3).setS 0 4) d593 = true := rfl
private def d592_l4 : List DesubTree := d593 :: d592_tl
private theorem d592_l4_ok : checkDesubChildren certSigmaS10Tbl h590_st (A0.setP 1 3) 0 T 4 d592_l4 = true := checkDesubChildren_cons_of d593_ok d592_tl_ok
private def d594 : DesubTree := (DG 0 1)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl h590_st ((A0.setP 1 3).setS 0 3) d594 = true := rfl
private def d592_l3 : List DesubTree := d594 :: d592_l4
private theorem d592_l3_ok : checkDesubChildren certSigmaS10Tbl h590_st (A0.setP 1 3) 0 T 3 d592_l3 = true := checkDesubChildren_cons_of d594_ok d592_l4_ok
private def d595 : DesubTree := (DG 0 1)
private theorem d595_ok : checkDesubTree certSigmaS10Tbl h590_st ((A0.setP 1 3).setS 0 2) d595 = true := rfl
private def d592_l2 : List DesubTree := d595 :: d592_l3
private theorem d592_l2_ok : checkDesubChildren certSigmaS10Tbl h590_st (A0.setP 1 3) 0 T 2 d592_l2 = true := checkDesubChildren_cons_of d595_ok d592_l3_ok
private def d596 : DesubTree := (DG 0 1)
private theorem d596_ok : checkDesubTree certSigmaS10Tbl h590_st ((A0.setP 1 3).setS 0 1) d596 = true := rfl
private def d592_l1 : List DesubTree := d596 :: d592_l2
private theorem d592_l1_ok : checkDesubChildren certSigmaS10Tbl h590_st (A0.setP 1 3) 0 T 1 d592_l1 = true := checkDesubChildren_cons_of d596_ok d592_l2_ok
private def d597 : DesubTree := (DG 0 1)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl h590_st ((A0.setP 1 3).setS 0 0) d597 = true := rfl
private def d592_l0 : List DesubTree := d597 :: d592_l1
private theorem d592_l0_ok : checkDesubChildren certSigmaS10Tbl h590_st (A0.setP 1 3) 0 T 0 d592_l0 = true := checkDesubChildren_cons_of d597_ok d592_l1_ok
private def d592 : DesubTree := BS 0 d592_l0
private theorem d592_ok : checkDesubTree certSigmaS10Tbl h590_st (A0.setP 1 3) d592 = true := checkDesubTree_branchS_of rfl d592_l0_ok
private def d591_l3 : List DesubTree := d592 :: d591_tl
private theorem d591_l3_ok : checkDesubChildren certSigmaS10Tbl h590_st A0 1 F 3 d591_l3 = true := checkDesubChildren_cons_of d592_ok d591_tl_ok
private def d598 : DesubTree := (DR 8)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl h590_st (A0.setP 1 2) d598 = true := rfl
private def d591_l2 : List DesubTree := d598 :: d591_l3
private theorem d591_l2_ok : checkDesubChildren certSigmaS10Tbl h590_st A0 1 F 2 d591_l2 = true := checkDesubChildren_cons_of d598_ok d591_l3_ok
private def d599 : DesubTree := (DR 8)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl h590_st (A0.setP 1 1) d599 = true := rfl
private def d591_l1 : List DesubTree := d599 :: d591_l2
private theorem d591_l1_ok : checkDesubChildren certSigmaS10Tbl h590_st A0 1 F 1 d591_l1 = true := checkDesubChildren_cons_of d599_ok d591_l2_ok
private def d600 : DesubTree := (DR 8)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl h590_st (A0.setP 1 0) d600 = true := rfl
private def d591_l0 : List DesubTree := d600 :: d591_l1
private theorem d591_l0_ok : checkDesubChildren certSigmaS10Tbl h590_st A0 1 F 0 d591_l0 = true := checkDesubChildren_cons_of d600_ok d591_l1_ok
private def d591 : DesubTree := BP 1 d591_l0
private theorem d591_ok : checkDesubTree certSigmaS10Tbl h590_st A0 d591 = true := checkDesubTree_branchP_of rfl d591_l0_ok
private def h590 : HereWit := HD d591
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F] h590 = true := checkHereWit_deadDesub_of (st' := h590_st) rfl d591_ok
private def t601 : ShortTree := PF
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,F] t601 = true := rfl
private def h603 : HereWit := (HS (SW 514 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h603_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T] h603 = true := rfl
private def h605 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,F] h605 = true := rfl
private def t606 : ShortTree := PF
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,F] t606 = true := rfl
private def h608_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T])] 7)
private def d609_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d609_tl_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 7 d609_tl = true := rfl
private def d610_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d610_tl_ok : checkDesubChildren certSigmaS10Tbl h608_st (A0.setS 1 6) 0 F 4 d610_tl = true := rfl
private def d611 : DesubTree := (DG 0 0)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl h608_st ((A0.setS 1 6).setP 0 3) d611 = true := rfl
private def d610_l3 : List DesubTree := d611 :: d610_tl
private theorem d610_l3_ok : checkDesubChildren certSigmaS10Tbl h608_st (A0.setS 1 6) 0 F 3 d610_l3 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d612 : DesubTree := (DG 0 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl h608_st ((A0.setS 1 6).setP 0 2) d612 = true := rfl
private def d610_l2 : List DesubTree := d612 :: d610_l3
private theorem d610_l2_ok : checkDesubChildren certSigmaS10Tbl h608_st (A0.setS 1 6) 0 F 2 d610_l2 = true := checkDesubChildren_cons_of d612_ok d610_l3_ok
private def d613 : DesubTree := (DG 0 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl h608_st ((A0.setS 1 6).setP 0 1) d613 = true := rfl
private def d610_l1 : List DesubTree := d613 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS10Tbl h608_st (A0.setS 1 6) 0 F 1 d610_l1 = true := checkDesubChildren_cons_of d613_ok d610_l2_ok
private def d614 : DesubTree := (DG 0 0)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl h608_st ((A0.setS 1 6).setP 0 0) d614 = true := rfl
private def d610_l0 : List DesubTree := d614 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS10Tbl h608_st (A0.setS 1 6) 0 F 0 d610_l0 = true := checkDesubChildren_cons_of d614_ok d610_l1_ok
private def d610 : DesubTree := BP 0 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS10Tbl h608_st (A0.setS 1 6) d610 = true := checkDesubTree_branchP_of rfl d610_l0_ok
private def d609_l6 : List DesubTree := d610 :: d609_tl
private theorem d609_l6_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 6 d609_l6 = true := checkDesubChildren_cons_of d610_ok d609_tl_ok
private def d615 : DesubTree := (DL 8)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl h608_st (A0.setS 1 5) d615 = true := rfl
private def d609_l5 : List DesubTree := d615 :: d609_l6
private theorem d609_l5_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 5 d609_l5 = true := checkDesubChildren_cons_of d615_ok d609_l6_ok
private def d616 : DesubTree := (DL 8)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl h608_st (A0.setS 1 4) d616 = true := rfl
private def d609_l4 : List DesubTree := d616 :: d609_l5
private theorem d609_l4_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 4 d609_l4 = true := checkDesubChildren_cons_of d616_ok d609_l5_ok
private def d617 : DesubTree := (DL 8)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl h608_st (A0.setS 1 3) d617 = true := rfl
private def d609_l3 : List DesubTree := d617 :: d609_l4
private theorem d609_l3_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 3 d609_l3 = true := checkDesubChildren_cons_of d617_ok d609_l4_ok
private def d618 : DesubTree := (DL 8)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl h608_st (A0.setS 1 2) d618 = true := rfl
private def d609_l2 : List DesubTree := d618 :: d609_l3
private theorem d609_l2_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 2 d609_l2 = true := checkDesubChildren_cons_of d618_ok d609_l3_ok
private def d619 : DesubTree := (DL 8)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl h608_st (A0.setS 1 1) d619 = true := rfl
private def d609_l1 : List DesubTree := d619 :: d609_l2
private theorem d609_l1_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 1 d609_l1 = true := checkDesubChildren_cons_of d619_ok d609_l2_ok
private def d620 : DesubTree := (DL 8)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl h608_st (A0.setS 1 0) d620 = true := rfl
private def d609_l0 : List DesubTree := d620 :: d609_l1
private theorem d609_l0_ok : checkDesubChildren certSigmaS10Tbl h608_st A0 1 T 0 d609_l0 = true := checkDesubChildren_cons_of d620_ok d609_l1_ok
private def d609 : DesubTree := BS 1 d609_l0
private theorem d609_ok : checkDesubTree certSigmaS10Tbl h608_st A0 d609 = true := checkDesubTree_branchS_of rfl d609_l0_ok
private def h608 : HereWit := HD d609
private theorem h608_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,F,T] h608 = true := checkHereWit_deadDesub_of (st' := h608_st) rfl d609_ok
private def t621 : ShortTree := PF
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,F] t621 = true := rfl
private def h623 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,F,T,T] h623 = true := rfl
private def h625_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F])] 7)
private def d626_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d626_tl_ok : checkDesubChildren certSigmaS10Tbl h625_st A0 1 F 4 d626_tl = true := rfl
private def d627_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d627_tl_ok : checkDesubChildren certSigmaS10Tbl h625_st (A0.setP 1 3) 0 T 5 d627_tl = true := rfl
private def d628 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d628_ok : checkDesubTree certSigmaS10Tbl h625_st ((A0.setP 1 3).setS 0 4) d628 = true := rfl
private def d627_l4 : List DesubTree := d628 :: d627_tl
private theorem d627_l4_ok : checkDesubChildren certSigmaS10Tbl h625_st (A0.setP 1 3) 0 T 4 d627_l4 = true := checkDesubChildren_cons_of d628_ok d627_tl_ok
private def d629 : DesubTree := (DG 0 1)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl h625_st ((A0.setP 1 3).setS 0 3) d629 = true := rfl
private def d627_l3 : List DesubTree := d629 :: d627_l4
private theorem d627_l3_ok : checkDesubChildren certSigmaS10Tbl h625_st (A0.setP 1 3) 0 T 3 d627_l3 = true := checkDesubChildren_cons_of d629_ok d627_l4_ok
private def d630 : DesubTree := (DG 0 1)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl h625_st ((A0.setP 1 3).setS 0 2) d630 = true := rfl
private def d627_l2 : List DesubTree := d630 :: d627_l3
private theorem d627_l2_ok : checkDesubChildren certSigmaS10Tbl h625_st (A0.setP 1 3) 0 T 2 d627_l2 = true := checkDesubChildren_cons_of d630_ok d627_l3_ok
private def d631 : DesubTree := (DG 0 1)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl h625_st ((A0.setP 1 3).setS 0 1) d631 = true := rfl
private def d627_l1 : List DesubTree := d631 :: d627_l2
private theorem d627_l1_ok : checkDesubChildren certSigmaS10Tbl h625_st (A0.setP 1 3) 0 T 1 d627_l1 = true := checkDesubChildren_cons_of d631_ok d627_l2_ok
private def d632 : DesubTree := (DG 0 1)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl h625_st ((A0.setP 1 3).setS 0 0) d632 = true := rfl
private def d627_l0 : List DesubTree := d632 :: d627_l1
private theorem d627_l0_ok : checkDesubChildren certSigmaS10Tbl h625_st (A0.setP 1 3) 0 T 0 d627_l0 = true := checkDesubChildren_cons_of d632_ok d627_l1_ok
private def d627 : DesubTree := BS 0 d627_l0
private theorem d627_ok : checkDesubTree certSigmaS10Tbl h625_st (A0.setP 1 3) d627 = true := checkDesubTree_branchS_of rfl d627_l0_ok
private def d626_l3 : List DesubTree := d627 :: d626_tl
private theorem d626_l3_ok : checkDesubChildren certSigmaS10Tbl h625_st A0 1 F 3 d626_l3 = true := checkDesubChildren_cons_of d627_ok d626_tl_ok
private def d633 : DesubTree := (DR 8)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl h625_st (A0.setP 1 2) d633 = true := rfl
private def d626_l2 : List DesubTree := d633 :: d626_l3
private theorem d626_l2_ok : checkDesubChildren certSigmaS10Tbl h625_st A0 1 F 2 d626_l2 = true := checkDesubChildren_cons_of d633_ok d626_l3_ok
private def d634 : DesubTree := (DR 8)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl h625_st (A0.setP 1 1) d634 = true := rfl
private def d626_l1 : List DesubTree := d634 :: d626_l2
private theorem d626_l1_ok : checkDesubChildren certSigmaS10Tbl h625_st A0 1 F 1 d626_l1 = true := checkDesubChildren_cons_of d634_ok d626_l2_ok
private def d635 : DesubTree := (DR 8)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl h625_st (A0.setP 1 0) d635 = true := rfl
private def d626_l0 : List DesubTree := d635 :: d626_l1
private theorem d626_l0_ok : checkDesubChildren certSigmaS10Tbl h625_st A0 1 F 0 d626_l0 = true := checkDesubChildren_cons_of d635_ok d626_l1_ok
private def d626 : DesubTree := BP 1 d626_l0
private theorem d626_ok : checkDesubTree certSigmaS10Tbl h625_st A0 d626 = true := checkDesubTree_branchP_of rfl d626_l0_ok
private def h625 : HereWit := HD d626
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,F,T,T,F] h625 = true := checkHereWit_deadDesub_of (st' := h625_st) rfl d626_ok
private def h637_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F])] 7)
private def d638_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d638_tl_ok : checkDesubChildren certSigmaS10Tbl h637_st A0 1 F 4 d638_tl = true := rfl
private def d639_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d639_tl_ok : checkDesubChildren certSigmaS10Tbl h637_st (A0.setP 1 3) 0 T 5 d639_tl = true := rfl
private def d640 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d640_ok : checkDesubTree certSigmaS10Tbl h637_st ((A0.setP 1 3).setS 0 4) d640 = true := rfl
private def d639_l4 : List DesubTree := d640 :: d639_tl
private theorem d639_l4_ok : checkDesubChildren certSigmaS10Tbl h637_st (A0.setP 1 3) 0 T 4 d639_l4 = true := checkDesubChildren_cons_of d640_ok d639_tl_ok
private def d641 : DesubTree := (DG 0 1)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl h637_st ((A0.setP 1 3).setS 0 3) d641 = true := rfl
private def d639_l3 : List DesubTree := d641 :: d639_l4
private theorem d639_l3_ok : checkDesubChildren certSigmaS10Tbl h637_st (A0.setP 1 3) 0 T 3 d639_l3 = true := checkDesubChildren_cons_of d641_ok d639_l4_ok
private def d642 : DesubTree := (DG 0 1)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl h637_st ((A0.setP 1 3).setS 0 2) d642 = true := rfl
private def d639_l2 : List DesubTree := d642 :: d639_l3
private theorem d639_l2_ok : checkDesubChildren certSigmaS10Tbl h637_st (A0.setP 1 3) 0 T 2 d639_l2 = true := checkDesubChildren_cons_of d642_ok d639_l3_ok
private def d643 : DesubTree := (DG 0 1)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl h637_st ((A0.setP 1 3).setS 0 1) d643 = true := rfl
private def d639_l1 : List DesubTree := d643 :: d639_l2
private theorem d639_l1_ok : checkDesubChildren certSigmaS10Tbl h637_st (A0.setP 1 3) 0 T 1 d639_l1 = true := checkDesubChildren_cons_of d643_ok d639_l2_ok
private def d644 : DesubTree := (DG 0 1)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl h637_st ((A0.setP 1 3).setS 0 0) d644 = true := rfl
private def d639_l0 : List DesubTree := d644 :: d639_l1
private theorem d639_l0_ok : checkDesubChildren certSigmaS10Tbl h637_st (A0.setP 1 3) 0 T 0 d639_l0 = true := checkDesubChildren_cons_of d644_ok d639_l1_ok
private def d639 : DesubTree := BS 0 d639_l0
private theorem d639_ok : checkDesubTree certSigmaS10Tbl h637_st (A0.setP 1 3) d639 = true := checkDesubTree_branchS_of rfl d639_l0_ok
private def d638_l3 : List DesubTree := d639 :: d638_tl
private theorem d638_l3_ok : checkDesubChildren certSigmaS10Tbl h637_st A0 1 F 3 d638_l3 = true := checkDesubChildren_cons_of d639_ok d638_tl_ok
private def d645 : DesubTree := (DR 8)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl h637_st (A0.setP 1 2) d645 = true := rfl
private def d638_l2 : List DesubTree := d645 :: d638_l3
private theorem d638_l2_ok : checkDesubChildren certSigmaS10Tbl h637_st A0 1 F 2 d638_l2 = true := checkDesubChildren_cons_of d645_ok d638_l3_ok
private def d646 : DesubTree := (DR 8)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl h637_st (A0.setP 1 1) d646 = true := rfl
private def d638_l1 : List DesubTree := d646 :: d638_l2
private theorem d638_l1_ok : checkDesubChildren certSigmaS10Tbl h637_st A0 1 F 1 d638_l1 = true := checkDesubChildren_cons_of d646_ok d638_l2_ok
private def d647 : DesubTree := (DR 8)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl h637_st (A0.setP 1 0) d647 = true := rfl
private def d638_l0 : List DesubTree := d647 :: d638_l1
private theorem d638_l0_ok : checkDesubChildren certSigmaS10Tbl h637_st A0 1 F 0 d638_l0 = true := checkDesubChildren_cons_of d647_ok d638_l1_ok
private def d638 : DesubTree := BP 1 d638_l0
private theorem d638_ok : checkDesubTree certSigmaS10Tbl h637_st A0 d638 = true := checkDesubTree_branchP_of rfl d638_l0_ok
private def h637 : HereWit := HD d638
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,F,T,T,F,F] h637 = true := checkHereWit_deadDesub_of (st' := h637_st) rfl d638_ok
private def t636 : ShortTree := SL h637
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,F,F] t636 = true := checkShortTree_leaf_of rfl h637_ok
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,F,T] t648 = true := rfl
private def t624 : ShortTree := SN (some h625) t636 t648
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,F] t624 = true := checkShortTree_node_of h625_ok t636_ok t648_ok
private def t649 : ShortTree := PF
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,T] t649 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t649
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T] t622 = true := checkShortTree_node_of h623_ok t624_ok t649_ok
private def t607 : ShortTree := SN (some h608) t621 t622
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F,T] t607 = true := checkShortTree_node_of h608_ok t621_ok t622_ok
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,F] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def h651 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h651_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,T] h651 = true := rfl
private def h653 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,T,F] h653 = true := rfl
private def h655_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F])] 7)
private def d656_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 7 d656_tl = true := rfl
private def d657_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d657_tl_ok : checkDesubChildren certSigmaS10Tbl h655_st (A0.setS 1 6) 0 F 4 d657_tl = true := rfl
private def d658 : DesubTree := (DG 0 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl h655_st ((A0.setS 1 6).setP 0 3) d658 = true := rfl
private def d657_l3 : List DesubTree := d658 :: d657_tl
private theorem d657_l3_ok : checkDesubChildren certSigmaS10Tbl h655_st (A0.setS 1 6) 0 F 3 d657_l3 = true := checkDesubChildren_cons_of d658_ok d657_tl_ok
private def d659 : DesubTree := (DG 0 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl h655_st ((A0.setS 1 6).setP 0 2) d659 = true := rfl
private def d657_l2 : List DesubTree := d659 :: d657_l3
private theorem d657_l2_ok : checkDesubChildren certSigmaS10Tbl h655_st (A0.setS 1 6) 0 F 2 d657_l2 = true := checkDesubChildren_cons_of d659_ok d657_l3_ok
private def d660 : DesubTree := (DG 0 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl h655_st ((A0.setS 1 6).setP 0 1) d660 = true := rfl
private def d657_l1 : List DesubTree := d660 :: d657_l2
private theorem d657_l1_ok : checkDesubChildren certSigmaS10Tbl h655_st (A0.setS 1 6) 0 F 1 d657_l1 = true := checkDesubChildren_cons_of d660_ok d657_l2_ok
private def d661 : DesubTree := (DG 0 0)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl h655_st ((A0.setS 1 6).setP 0 0) d661 = true := rfl
private def d657_l0 : List DesubTree := d661 :: d657_l1
private theorem d657_l0_ok : checkDesubChildren certSigmaS10Tbl h655_st (A0.setS 1 6) 0 F 0 d657_l0 = true := checkDesubChildren_cons_of d661_ok d657_l1_ok
private def d657 : DesubTree := BP 0 d657_l0
private theorem d657_ok : checkDesubTree certSigmaS10Tbl h655_st (A0.setS 1 6) d657 = true := checkDesubTree_branchP_of rfl d657_l0_ok
private def d656_l6 : List DesubTree := d657 :: d656_tl
private theorem d656_l6_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 6 d656_l6 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d662 : DesubTree := (DL 8)
private theorem d662_ok : checkDesubTree certSigmaS10Tbl h655_st (A0.setS 1 5) d662 = true := rfl
private def d656_l5 : List DesubTree := d662 :: d656_l6
private theorem d656_l5_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 5 d656_l5 = true := checkDesubChildren_cons_of d662_ok d656_l6_ok
private def d663 : DesubTree := (DL 8)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl h655_st (A0.setS 1 4) d663 = true := rfl
private def d656_l4 : List DesubTree := d663 :: d656_l5
private theorem d656_l4_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 4 d656_l4 = true := checkDesubChildren_cons_of d663_ok d656_l5_ok
private def d664 : DesubTree := (DL 8)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl h655_st (A0.setS 1 3) d664 = true := rfl
private def d656_l3 : List DesubTree := d664 :: d656_l4
private theorem d656_l3_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 3 d656_l3 = true := checkDesubChildren_cons_of d664_ok d656_l4_ok
private def d665 : DesubTree := (DL 8)
private theorem d665_ok : checkDesubTree certSigmaS10Tbl h655_st (A0.setS 1 2) d665 = true := rfl
private def d656_l2 : List DesubTree := d665 :: d656_l3
private theorem d656_l2_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 2 d656_l2 = true := checkDesubChildren_cons_of d665_ok d656_l3_ok
private def d666 : DesubTree := (DL 8)
private theorem d666_ok : checkDesubTree certSigmaS10Tbl h655_st (A0.setS 1 1) d666 = true := rfl
private def d656_l1 : List DesubTree := d666 :: d656_l2
private theorem d656_l1_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 1 d656_l1 = true := checkDesubChildren_cons_of d666_ok d656_l2_ok
private def d667 : DesubTree := (DL 8)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl h655_st (A0.setS 1 0) d667 = true := rfl
private def d656_l0 : List DesubTree := d667 :: d656_l1
private theorem d656_l0_ok : checkDesubChildren certSigmaS10Tbl h655_st A0 1 T 0 d656_l0 = true := checkDesubChildren_cons_of d667_ok d656_l1_ok
private def d656 : DesubTree := BS 1 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS10Tbl h655_st A0 d656 = true := checkDesubTree_branchS_of rfl d656_l0_ok
private def h655 : HereWit := HD d656
private theorem h655_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,T,F,F] h655 = true := checkHereWit_deadDesub_of (st' := h655_st) rfl d656_ok
private def t668 : ShortTree := PF
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,F] t668 = true := rfl
private def h670 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h670_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,F,T,T,F,F,T] h670 = true := rfl
private def t671 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t671 = true := rfl
private def t672 : ShortTree := PF
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t672 = true := rfl
private def t669 : ShortTree := SN (some h670) t671 t672
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,T] t669 = true := checkShortTree_node_of h670_ok t671_ok t672_ok
private def t654 : ShortTree := SN (some h655) t668 t669
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F] t654 = true := checkShortTree_node_of h655_ok t668_ok t669_ok
private def t673 : ShortTree := PF
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,T] t673 = true := rfl
private def t652 : ShortTree := SN (some h653) t654 t673
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,F] t652 = true := checkShortTree_node_of h653_ok t654_ok t673_ok
private def t674 : ShortTree := PF
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T,T] t674 = true := rfl
private def t650 : ShortTree := SN (some h651) t652 t674
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T,T] t650 = true := checkShortTree_node_of h651_ok t652_ok t674_ok
private def t602 : ShortTree := SN (some h603) t604 t650
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F,T] t602 = true := checkShortTree_node_of h603_ok t604_ok t650_ok
private def t589 : ShortTree := SN (some h590) t601 t602
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,F] t589 = true := checkShortTree_node_of h590_ok t601_ok t602_ok
private def h676 : HereWit := (HS (SW 515 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,T] h676 = true := rfl
private def t677 : ShortTree := PF
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,F] t677 = true := rfl
private def h679 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,T,T] h679 = true := rfl
private def h681_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [2] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F])] 7)
private def d682_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d682_tl_ok : checkDesubChildren certSigmaS10Tbl h681_st A0 1 T 4 d682_tl = true := rfl
private def d683 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d683_ok : checkDesubTree certSigmaS10Tbl h681_st (A0.setS 1 3) d683 = true := rfl
private def d682_l3 : List DesubTree := d683 :: d682_tl
private theorem d682_l3_ok : checkDesubChildren certSigmaS10Tbl h681_st A0 1 T 3 d682_l3 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d684 : DesubTree := (DL 8)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl h681_st (A0.setS 1 2) d684 = true := rfl
private def d682_l2 : List DesubTree := d684 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS10Tbl h681_st A0 1 T 2 d682_l2 = true := checkDesubChildren_cons_of d684_ok d682_l3_ok
private def d685 : DesubTree := (DL 8)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl h681_st (A0.setS 1 1) d685 = true := rfl
private def d682_l1 : List DesubTree := d685 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS10Tbl h681_st A0 1 T 1 d682_l1 = true := checkDesubChildren_cons_of d685_ok d682_l2_ok
private def d686 : DesubTree := (DL 8)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl h681_st (A0.setS 1 0) d686 = true := rfl
private def d682_l0 : List DesubTree := d686 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS10Tbl h681_st A0 1 T 0 d682_l0 = true := checkDesubChildren_cons_of d686_ok d682_l1_ok
private def d682 : DesubTree := BS 1 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS10Tbl h681_st A0 d682 = true := checkDesubTree_branchS_of rfl d682_l0_ok
private def h681 : HereWit := HD d682
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,T,T,F] h681 = true := checkHereWit_deadDesub_of (st' := h681_st) rfl d682_ok
private def h688_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F])] 7)
private def d689_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d689_tl_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 9 d689_tl = true := rfl
private def d690 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d690_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 8) d690 = true := rfl
private def d689_l8 : List DesubTree := d690 :: d689_tl
private theorem d689_l8_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 8 d689_l8 = true := checkDesubChildren_cons_of d690_ok d689_tl_ok
private def d691 : DesubTree := (DL 8)
private theorem d691_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 7) d691 = true := rfl
private def d689_l7 : List DesubTree := d691 :: d689_l8
private theorem d689_l7_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 7 d689_l7 = true := checkDesubChildren_cons_of d691_ok d689_l8_ok
private def d692 : DesubTree := (DL 8)
private theorem d692_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 6) d692 = true := rfl
private def d689_l6 : List DesubTree := d692 :: d689_l7
private theorem d689_l6_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 6 d689_l6 = true := checkDesubChildren_cons_of d692_ok d689_l7_ok
private def d693 : DesubTree := (DL 8)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 5) d693 = true := rfl
private def d689_l5 : List DesubTree := d693 :: d689_l6
private theorem d689_l5_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 5 d689_l5 = true := checkDesubChildren_cons_of d693_ok d689_l6_ok
private def d694 : DesubTree := (DL 8)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 4) d694 = true := rfl
private def d689_l4 : List DesubTree := d694 :: d689_l5
private theorem d689_l4_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 4 d689_l4 = true := checkDesubChildren_cons_of d694_ok d689_l5_ok
private def d695 : DesubTree := (DL 8)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 3) d695 = true := rfl
private def d689_l3 : List DesubTree := d695 :: d689_l4
private theorem d689_l3_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 3 d689_l3 = true := checkDesubChildren_cons_of d695_ok d689_l4_ok
private def d696 : DesubTree := (DL 8)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 2) d696 = true := rfl
private def d689_l2 : List DesubTree := d696 :: d689_l3
private theorem d689_l2_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 2 d689_l2 = true := checkDesubChildren_cons_of d696_ok d689_l3_ok
private def d697 : DesubTree := (DL 8)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 1) d697 = true := rfl
private def d689_l1 : List DesubTree := d697 :: d689_l2
private theorem d689_l1_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 1 d689_l1 = true := checkDesubChildren_cons_of d697_ok d689_l2_ok
private def d698 : DesubTree := (DL 8)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl h688_st (A0.setS 1 0) d698 = true := rfl
private def d689_l0 : List DesubTree := d698 :: d689_l1
private theorem d689_l0_ok : checkDesubChildren certSigmaS10Tbl h688_st A0 1 T 0 d689_l0 = true := checkDesubChildren_cons_of d698_ok d689_l1_ok
private def d689 : DesubTree := BS 1 d689_l0
private theorem d689_ok : checkDesubTree certSigmaS10Tbl h688_st A0 d689 = true := checkDesubTree_branchS_of rfl d689_l0_ok
private def h688 : HereWit := HD d689
private theorem h688_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,T,T,F,F] h688 = true := checkHereWit_deadDesub_of (st' := h688_st) rfl d689_ok
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,F] t699 = true := rfl
private def h701_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T])] 7)
private def d702_tl : List DesubTree := [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8)]
private theorem d702_tl_ok : checkDesubChildren certSigmaS10Tbl h701_st A0 1 T 5 d702_tl = true := rfl
private def d703 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d703_ok : checkDesubTree certSigmaS10Tbl h701_st (A0.setS 1 4) d703 = true := rfl
private def d702_l4 : List DesubTree := d703 :: d702_tl
private theorem d702_l4_ok : checkDesubChildren certSigmaS10Tbl h701_st A0 1 T 4 d702_l4 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d704 : DesubTree := (DL 8)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl h701_st (A0.setS 1 3) d704 = true := rfl
private def d702_l3 : List DesubTree := d704 :: d702_l4
private theorem d702_l3_ok : checkDesubChildren certSigmaS10Tbl h701_st A0 1 T 3 d702_l3 = true := checkDesubChildren_cons_of d704_ok d702_l4_ok
private def d705 : DesubTree := (DL 8)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl h701_st (A0.setS 1 2) d705 = true := rfl
private def d702_l2 : List DesubTree := d705 :: d702_l3
private theorem d702_l2_ok : checkDesubChildren certSigmaS10Tbl h701_st A0 1 T 2 d702_l2 = true := checkDesubChildren_cons_of d705_ok d702_l3_ok
private def d706 : DesubTree := (DL 8)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl h701_st (A0.setS 1 1) d706 = true := rfl
private def d702_l1 : List DesubTree := d706 :: d702_l2
private theorem d702_l1_ok : checkDesubChildren certSigmaS10Tbl h701_st A0 1 T 1 d702_l1 = true := checkDesubChildren_cons_of d706_ok d702_l2_ok
private def d707 : DesubTree := (DL 8)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl h701_st (A0.setS 1 0) d707 = true := rfl
private def d702_l0 : List DesubTree := d707 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS10Tbl h701_st A0 1 T 0 d702_l0 = true := checkDesubChildren_cons_of d707_ok d702_l1_ok
private def d702 : DesubTree := BS 1 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS10Tbl h701_st A0 d702 = true := checkDesubTree_branchS_of rfl d702_l0_ok
private def h701 : HereWit := HD d702
private theorem h701_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,T,T,F,F,T] h701 = true := checkHereWit_deadDesub_of (st' := h701_st) rfl d702_ok
private def h709 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,T,T,F,F,T,F] h709 = true := rfl
private def t710 : ShortTree := PF
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,F,F] t710 = true := rfl
private def t711 : ShortTree := (SL (HS (SW 516 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,F,T] t711 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t711
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,F] t708 = true := checkShortTree_node_of h709_ok t710_ok t711_ok
private def h713 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h713_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,F,T,T,F,F,T,T] h713 = true := rfl
private def t714 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t714 = true := rfl
private def t715 : ShortTree := PF
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t715 = true := rfl
private def t712 : ShortTree := SN (some h713) t714 t715
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,T] t712 = true := checkShortTree_node_of h713_ok t714_ok t715_ok
private def t700 : ShortTree := SN (some h701) t708 t712
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T] t700 = true := checkShortTree_node_of h701_ok t708_ok t712_ok
private def t687 : ShortTree := SN (some h688) t699 t700
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,F] t687 = true := checkShortTree_node_of h688_ok t699_ok t700_ok
private def t716 : ShortTree := PF
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F,T] t716 = true := rfl
private def t680 : ShortTree := SN (some h681) t687 t716
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,F] t680 = true := checkShortTree_node_of h681_ok t687_ok t716_ok
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T,T] t717 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t717
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T,T] t678 = true := checkShortTree_node_of h679_ok t680_ok t717_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F,T] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t580 : ShortTree := SN (some h581) t589 t675
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,F] t580 = true := checkShortTree_node_of h581_ok t589_ok t675_ok
private def h719 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,T] h719 = true := rfl
private def h721 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,T,F] h721 = true := rfl
private def h723 : HereWit := (HS (SW 517 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,T,F,F] h723 = true := rfl
private def t724 : ShortTree := PF
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,F] t724 = true := rfl
private def h726 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,T,F,F,T] h726 = true := rfl
private def h728_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F])] 7)
private def d729_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d729_tl_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 1 T 4 d729_tl = true := rfl
private def d730 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d730_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setS 1 3) d730 = true := rfl
private def d729_l3 : List DesubTree := d730 :: d729_tl
private theorem d729_l3_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 1 T 3 d729_l3 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DL 8)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setS 1 2) d731 = true := rfl
private def d729_l2 : List DesubTree := d731 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 1 T 2 d729_l2 = true := checkDesubChildren_cons_of d731_ok d729_l3_ok
private def d732 : DesubTree := (DL 8)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setS 1 1) d732 = true := rfl
private def d729_l1 : List DesubTree := d732 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 1 T 1 d729_l1 = true := checkDesubChildren_cons_of d732_ok d729_l2_ok
private def d733 : DesubTree := (DL 8)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setS 1 0) d733 = true := rfl
private def d729_l0 : List DesubTree := d733 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 1 T 0 d729_l0 = true := checkDesubChildren_cons_of d733_ok d729_l1_ok
private def d729 : DesubTree := BS 1 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS10Tbl h728_st A0 d729 = true := checkDesubTree_branchS_of rfl d729_l0_ok
private def h728 : HereWit := HD d729
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,T,F,F,T,F] h728 = true := checkHereWit_deadDesub_of (st' := h728_st) rfl d729_ok
private def h735_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F])] 7)
private def d736_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d736_tl_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 9 d736_tl = true := rfl
private def d737 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d737_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 8) d737 = true := rfl
private def d736_l8 : List DesubTree := d737 :: d736_tl
private theorem d736_l8_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 8 d736_l8 = true := checkDesubChildren_cons_of d737_ok d736_tl_ok
private def d738 : DesubTree := (DL 8)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 7) d738 = true := rfl
private def d736_l7 : List DesubTree := d738 :: d736_l8
private theorem d736_l7_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 7 d736_l7 = true := checkDesubChildren_cons_of d738_ok d736_l8_ok
private def d739 : DesubTree := (DL 8)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 6) d739 = true := rfl
private def d736_l6 : List DesubTree := d739 :: d736_l7
private theorem d736_l6_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 6 d736_l6 = true := checkDesubChildren_cons_of d739_ok d736_l7_ok
private def d740 : DesubTree := (DL 8)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 5) d740 = true := rfl
private def d736_l5 : List DesubTree := d740 :: d736_l6
private theorem d736_l5_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 5 d736_l5 = true := checkDesubChildren_cons_of d740_ok d736_l6_ok
private def d741 : DesubTree := (DL 8)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 4) d741 = true := rfl
private def d736_l4 : List DesubTree := d741 :: d736_l5
private theorem d736_l4_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 4 d736_l4 = true := checkDesubChildren_cons_of d741_ok d736_l5_ok
private def d742 : DesubTree := (DL 8)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 3) d742 = true := rfl
private def d736_l3 : List DesubTree := d742 :: d736_l4
private theorem d736_l3_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 3 d736_l3 = true := checkDesubChildren_cons_of d742_ok d736_l4_ok
private def d743 : DesubTree := (DL 8)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 2) d743 = true := rfl
private def d736_l2 : List DesubTree := d743 :: d736_l3
private theorem d736_l2_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 2 d736_l2 = true := checkDesubChildren_cons_of d743_ok d736_l3_ok
private def d744 : DesubTree := (DL 8)
private theorem d744_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 1) d744 = true := rfl
private def d736_l1 : List DesubTree := d744 :: d736_l2
private theorem d736_l1_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 1 d736_l1 = true := checkDesubChildren_cons_of d744_ok d736_l2_ok
private def d745 : DesubTree := (DL 8)
private theorem d745_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 0) d745 = true := rfl
private def d736_l0 : List DesubTree := d745 :: d736_l1
private theorem d736_l0_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 0 d736_l0 = true := checkDesubChildren_cons_of d745_ok d736_l1_ok
private def d736 : DesubTree := BS 1 d736_l0
private theorem d736_ok : checkDesubTree certSigmaS10Tbl h735_st A0 d736 = true := checkDesubTree_branchS_of rfl d736_l0_ok
private def h735 : HereWit := HD d736
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,T,F,F,T,F,F] h735 = true := checkHereWit_deadDesub_of (st' := h735_st) rfl d736_ok
private def t746 : ShortTree := PF
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,F] t746 = true := rfl
private def h748_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T])] 7)
private def d749_tl : List DesubTree := [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8)]
private theorem d749_tl_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 1 T 5 d749_tl = true := rfl
private def d750 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d750_ok : checkDesubTree certSigmaS10Tbl h748_st (A0.setS 1 4) d750 = true := rfl
private def d749_l4 : List DesubTree := d750 :: d749_tl
private theorem d749_l4_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 1 T 4 d749_l4 = true := checkDesubChildren_cons_of d750_ok d749_tl_ok
private def d751 : DesubTree := (DL 8)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl h748_st (A0.setS 1 3) d751 = true := rfl
private def d749_l3 : List DesubTree := d751 :: d749_l4
private theorem d749_l3_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 1 T 3 d749_l3 = true := checkDesubChildren_cons_of d751_ok d749_l4_ok
private def d752 : DesubTree := (DL 8)
private theorem d752_ok : checkDesubTree certSigmaS10Tbl h748_st (A0.setS 1 2) d752 = true := rfl
private def d749_l2 : List DesubTree := d752 :: d749_l3
private theorem d749_l2_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 1 T 2 d749_l2 = true := checkDesubChildren_cons_of d752_ok d749_l3_ok
private def d753 : DesubTree := (DL 8)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl h748_st (A0.setS 1 1) d753 = true := rfl
private def d749_l1 : List DesubTree := d753 :: d749_l2
private theorem d749_l1_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 1 T 1 d749_l1 = true := checkDesubChildren_cons_of d753_ok d749_l2_ok
private def d754 : DesubTree := (DL 8)
private theorem d754_ok : checkDesubTree certSigmaS10Tbl h748_st (A0.setS 1 0) d754 = true := rfl
private def d749_l0 : List DesubTree := d754 :: d749_l1
private theorem d749_l0_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 1 T 0 d749_l0 = true := checkDesubChildren_cons_of d754_ok d749_l1_ok
private def d749 : DesubTree := BS 1 d749_l0
private theorem d749_ok : checkDesubTree certSigmaS10Tbl h748_st A0 d749 = true := checkDesubTree_branchS_of rfl d749_l0_ok
private def h748 : HereWit := HD d749
private theorem h748_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,F,T,T,F,F,T,F,F,T] h748 = true := checkHereWit_deadDesub_of (st' := h748_st) rfl d749_ok
private def t755 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)])))
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t755 = true := rfl
private def t756 : ShortTree := (SL (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t756 = true := rfl
private def t747 : ShortTree := SN (some h748) t755 t756
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,T] t747 = true := checkShortTree_node_of h748_ok t755_ok t756_ok
private def t734 : ShortTree := SN (some h735) t746 t747
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F] t734 = true := checkShortTree_node_of h735_ok t746_ok t747_ok
private def t757 : ShortTree := PF
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,T] t757 = true := rfl
private def t727 : ShortTree := SN (some h728) t734 t757
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,F] t727 = true := checkShortTree_node_of h728_ok t734_ok t757_ok
private def t758 : ShortTree := PF
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T,T] t758 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t758
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F,T] t725 = true := checkShortTree_node_of h726_ok t727_ok t758_ok
private def t722 : ShortTree := SN (some h723) t724 t725
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,F] t722 = true := checkShortTree_node_of h723_ok t724_ok t725_ok
private def t759 : ShortTree := PF
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F,T] t759 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t759
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,F] t720 = true := checkShortTree_node_of h721_ok t722_ok t759_ok
private def t760 : ShortTree := PF
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T,T] t760 = true := rfl
private def t718 : ShortTree := SN (some h719) t720 t760
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T,T] t718 = true := checkShortTree_node_of h719_ok t720_ok t760_ok
private def t572 : ShortTree := SN (some h573) t580 t718
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F,T] t572 = true := checkShortTree_node_of h573_ok t580_ok t718_ok
private def t555 : ShortTree := SN (some h556) t571 t572
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,F] t555 = true := checkShortTree_node_of h556_ok t571_ok t572_ok
private def h762_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T]] [] []),(SF [1] [] [T,F,T] [T,F,T]),(SF [2] [] [T,F,T] [T,F,T])] 7)
private def d763_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d763_tl_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 7 d763_tl = true := rfl
private def d764_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d764_tl_ok : checkDesubChildren certSigmaS10Tbl h762_st (A0.setS 1 6) 0 F 4 d764_tl = true := rfl
private def d765 : DesubTree := (DG 0 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl h762_st ((A0.setS 1 6).setP 0 3) d765 = true := rfl
private def d764_l3 : List DesubTree := d765 :: d764_tl
private theorem d764_l3_ok : checkDesubChildren certSigmaS10Tbl h762_st (A0.setS 1 6) 0 F 3 d764_l3 = true := checkDesubChildren_cons_of d765_ok d764_tl_ok
private def d766 : DesubTree := (DG 0 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl h762_st ((A0.setS 1 6).setP 0 2) d766 = true := rfl
private def d764_l2 : List DesubTree := d766 :: d764_l3
private theorem d764_l2_ok : checkDesubChildren certSigmaS10Tbl h762_st (A0.setS 1 6) 0 F 2 d764_l2 = true := checkDesubChildren_cons_of d766_ok d764_l3_ok
private def d767 : DesubTree := (DG 0 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl h762_st ((A0.setS 1 6).setP 0 1) d767 = true := rfl
private def d764_l1 : List DesubTree := d767 :: d764_l2
private theorem d764_l1_ok : checkDesubChildren certSigmaS10Tbl h762_st (A0.setS 1 6) 0 F 1 d764_l1 = true := checkDesubChildren_cons_of d767_ok d764_l2_ok
private def d768 : DesubTree := (DG 0 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl h762_st ((A0.setS 1 6).setP 0 0) d768 = true := rfl
private def d764_l0 : List DesubTree := d768 :: d764_l1
private theorem d764_l0_ok : checkDesubChildren certSigmaS10Tbl h762_st (A0.setS 1 6) 0 F 0 d764_l0 = true := checkDesubChildren_cons_of d768_ok d764_l1_ok
private def d764 : DesubTree := BP 0 d764_l0
private theorem d764_ok : checkDesubTree certSigmaS10Tbl h762_st (A0.setS 1 6) d764 = true := checkDesubTree_branchP_of rfl d764_l0_ok
private def d763_l6 : List DesubTree := d764 :: d763_tl
private theorem d763_l6_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 6 d763_l6 = true := checkDesubChildren_cons_of d764_ok d763_tl_ok
private def d769 : DesubTree := (DL 8)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl h762_st (A0.setS 1 5) d769 = true := rfl
private def d763_l5 : List DesubTree := d769 :: d763_l6
private theorem d763_l5_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 5 d763_l5 = true := checkDesubChildren_cons_of d769_ok d763_l6_ok
private def d770 : DesubTree := (DL 8)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl h762_st (A0.setS 1 4) d770 = true := rfl
private def d763_l4 : List DesubTree := d770 :: d763_l5
private theorem d763_l4_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 4 d763_l4 = true := checkDesubChildren_cons_of d770_ok d763_l5_ok
private def d771 : DesubTree := (DL 8)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl h762_st (A0.setS 1 3) d771 = true := rfl
private def d763_l3 : List DesubTree := d771 :: d763_l4
private theorem d763_l3_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 3 d763_l3 = true := checkDesubChildren_cons_of d771_ok d763_l4_ok
private def d772 : DesubTree := (DL 8)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl h762_st (A0.setS 1 2) d772 = true := rfl
private def d763_l2 : List DesubTree := d772 :: d763_l3
private theorem d763_l2_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 2 d763_l2 = true := checkDesubChildren_cons_of d772_ok d763_l3_ok
private def d773 : DesubTree := (DL 8)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl h762_st (A0.setS 1 1) d773 = true := rfl
private def d763_l1 : List DesubTree := d773 :: d763_l2
private theorem d763_l1_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 1 d763_l1 = true := checkDesubChildren_cons_of d773_ok d763_l2_ok
private def d774 : DesubTree := (DL 8)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl h762_st (A0.setS 1 0) d774 = true := rfl
private def d763_l0 : List DesubTree := d774 :: d763_l1
private theorem d763_l0_ok : checkDesubChildren certSigmaS10Tbl h762_st A0 1 T 0 d763_l0 = true := checkDesubChildren_cons_of d774_ok d763_l1_ok
private def d763 : DesubTree := BS 1 d763_l0
private theorem d763_ok : checkDesubTree certSigmaS10Tbl h762_st A0 d763 = true := checkDesubTree_branchS_of rfl d763_l0_ok
private def h762 : HereWit := HD d763
private theorem h762_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T] h762 = true := checkHereWit_deadDesub_of (st' := h762_st) rfl d763_ok
private def t775 : ShortTree := PF
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,F] t775 = true := rfl
private def h777 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T] h777 = true := rfl
private def h779_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F]] [] []),(SF [1] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [2] [] [T,F,T,T,F] [T,F,T,T,F])] 7)
private def d780_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d780_tl_ok : checkDesubChildren certSigmaS10Tbl h779_st A0 1 F 3 d780_tl = true := rfl
private def d781_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d781_tl_ok : checkDesubChildren certSigmaS10Tbl h779_st (A0.setP 1 2) 0 T 6 d781_tl = true := rfl
private def d782 : DesubTree := (DG 0 1)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl h779_st ((A0.setP 1 2).setS 0 5) d782 = true := rfl
private def d781_l5 : List DesubTree := d782 :: d781_tl
private theorem d781_l5_ok : checkDesubChildren certSigmaS10Tbl h779_st (A0.setP 1 2) 0 T 5 d781_l5 = true := checkDesubChildren_cons_of d782_ok d781_tl_ok
private def d783 : DesubTree := (DG 0 1)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl h779_st ((A0.setP 1 2).setS 0 4) d783 = true := rfl
private def d781_l4 : List DesubTree := d783 :: d781_l5
private theorem d781_l4_ok : checkDesubChildren certSigmaS10Tbl h779_st (A0.setP 1 2) 0 T 4 d781_l4 = true := checkDesubChildren_cons_of d783_ok d781_l5_ok
private def d784 : DesubTree := (DG 0 1)
private theorem d784_ok : checkDesubTree certSigmaS10Tbl h779_st ((A0.setP 1 2).setS 0 3) d784 = true := rfl
private def d781_l3 : List DesubTree := d784 :: d781_l4
private theorem d781_l3_ok : checkDesubChildren certSigmaS10Tbl h779_st (A0.setP 1 2) 0 T 3 d781_l3 = true := checkDesubChildren_cons_of d784_ok d781_l4_ok
private def d785 : DesubTree := (DG 0 1)
private theorem d785_ok : checkDesubTree certSigmaS10Tbl h779_st ((A0.setP 1 2).setS 0 2) d785 = true := rfl
private def d781_l2 : List DesubTree := d785 :: d781_l3
private theorem d781_l2_ok : checkDesubChildren certSigmaS10Tbl h779_st (A0.setP 1 2) 0 T 2 d781_l2 = true := checkDesubChildren_cons_of d785_ok d781_l3_ok
private def d786 : DesubTree := (DG 0 1)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl h779_st ((A0.setP 1 2).setS 0 1) d786 = true := rfl
private def d781_l1 : List DesubTree := d786 :: d781_l2
private theorem d781_l1_ok : checkDesubChildren certSigmaS10Tbl h779_st (A0.setP 1 2) 0 T 1 d781_l1 = true := checkDesubChildren_cons_of d786_ok d781_l2_ok
private def d787 : DesubTree := (DG 0 1)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl h779_st ((A0.setP 1 2).setS 0 0) d787 = true := rfl
private def d781_l0 : List DesubTree := d787 :: d781_l1
private theorem d781_l0_ok : checkDesubChildren certSigmaS10Tbl h779_st (A0.setP 1 2) 0 T 0 d781_l0 = true := checkDesubChildren_cons_of d787_ok d781_l1_ok
private def d781 : DesubTree := BS 0 d781_l0
private theorem d781_ok : checkDesubTree certSigmaS10Tbl h779_st (A0.setP 1 2) d781 = true := checkDesubTree_branchS_of rfl d781_l0_ok
private def d780_l2 : List DesubTree := d781 :: d780_tl
private theorem d780_l2_ok : checkDesubChildren certSigmaS10Tbl h779_st A0 1 F 2 d780_l2 = true := checkDesubChildren_cons_of d781_ok d780_tl_ok
private def d788 : DesubTree := (DR 8)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl h779_st (A0.setP 1 1) d788 = true := rfl
private def d780_l1 : List DesubTree := d788 :: d780_l2
private theorem d780_l1_ok : checkDesubChildren certSigmaS10Tbl h779_st A0 1 F 1 d780_l1 = true := checkDesubChildren_cons_of d788_ok d780_l2_ok
private def d789 : DesubTree := (DR 8)
private theorem d789_ok : checkDesubTree certSigmaS10Tbl h779_st (A0.setP 1 0) d789 = true := rfl
private def d780_l0 : List DesubTree := d789 :: d780_l1
private theorem d780_l0_ok : checkDesubChildren certSigmaS10Tbl h779_st A0 1 F 0 d780_l0 = true := checkDesubChildren_cons_of d789_ok d780_l1_ok
private def d780 : DesubTree := BP 1 d780_l0
private theorem d780_ok : checkDesubTree certSigmaS10Tbl h779_st A0 d780 = true := checkDesubTree_branchP_of rfl d780_l0_ok
private def h779 : HereWit := HD d780
private theorem h779_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F] h779 = true := checkHereWit_deadDesub_of (st' := h779_st) rfl d780_ok
private def h791 : HereWit := (HS (SW 518 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F] h791 = true := rfl
private def t792 : ShortTree := PF
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,F] t792 = true := rfl
private def h794_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T]] [] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T])] 7)
private def d795_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d795_tl_ok : checkDesubChildren certSigmaS10Tbl h794_st A0 1 F 3 d795_tl = true := rfl
private def d796_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d796_tl_ok : checkDesubChildren certSigmaS10Tbl h794_st (A0.setP 1 2) 0 T 6 d796_tl = true := rfl
private def d797 : DesubTree := (DG 0 1)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl h794_st ((A0.setP 1 2).setS 0 5) d797 = true := rfl
private def d796_l5 : List DesubTree := d797 :: d796_tl
private theorem d796_l5_ok : checkDesubChildren certSigmaS10Tbl h794_st (A0.setP 1 2) 0 T 5 d796_l5 = true := checkDesubChildren_cons_of d797_ok d796_tl_ok
private def d798 : DesubTree := (DG 0 1)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl h794_st ((A0.setP 1 2).setS 0 4) d798 = true := rfl
private def d796_l4 : List DesubTree := d798 :: d796_l5
private theorem d796_l4_ok : checkDesubChildren certSigmaS10Tbl h794_st (A0.setP 1 2) 0 T 4 d796_l4 = true := checkDesubChildren_cons_of d798_ok d796_l5_ok
private def d799 : DesubTree := (DG 0 1)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl h794_st ((A0.setP 1 2).setS 0 3) d799 = true := rfl
private def d796_l3 : List DesubTree := d799 :: d796_l4
private theorem d796_l3_ok : checkDesubChildren certSigmaS10Tbl h794_st (A0.setP 1 2) 0 T 3 d796_l3 = true := checkDesubChildren_cons_of d799_ok d796_l4_ok
private def d800 : DesubTree := (DG 0 1)
private theorem d800_ok : checkDesubTree certSigmaS10Tbl h794_st ((A0.setP 1 2).setS 0 2) d800 = true := rfl
private def d796_l2 : List DesubTree := d800 :: d796_l3
private theorem d796_l2_ok : checkDesubChildren certSigmaS10Tbl h794_st (A0.setP 1 2) 0 T 2 d796_l2 = true := checkDesubChildren_cons_of d800_ok d796_l3_ok
private def d801 : DesubTree := (DG 0 1)
private theorem d801_ok : checkDesubTree certSigmaS10Tbl h794_st ((A0.setP 1 2).setS 0 1) d801 = true := rfl
private def d796_l1 : List DesubTree := d801 :: d796_l2
private theorem d796_l1_ok : checkDesubChildren certSigmaS10Tbl h794_st (A0.setP 1 2) 0 T 1 d796_l1 = true := checkDesubChildren_cons_of d801_ok d796_l2_ok
private def d802 : DesubTree := (DG 0 1)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl h794_st ((A0.setP 1 2).setS 0 0) d802 = true := rfl
private def d796_l0 : List DesubTree := d802 :: d796_l1
private theorem d796_l0_ok : checkDesubChildren certSigmaS10Tbl h794_st (A0.setP 1 2) 0 T 0 d796_l0 = true := checkDesubChildren_cons_of d802_ok d796_l1_ok
private def d796 : DesubTree := BS 0 d796_l0
private theorem d796_ok : checkDesubTree certSigmaS10Tbl h794_st (A0.setP 1 2) d796 = true := checkDesubTree_branchS_of rfl d796_l0_ok
private def d795_l2 : List DesubTree := d796 :: d795_tl
private theorem d795_l2_ok : checkDesubChildren certSigmaS10Tbl h794_st A0 1 F 2 d795_l2 = true := checkDesubChildren_cons_of d796_ok d795_tl_ok
private def d803 : DesubTree := (DR 8)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl h794_st (A0.setP 1 1) d803 = true := rfl
private def d795_l1 : List DesubTree := d803 :: d795_l2
private theorem d795_l1_ok : checkDesubChildren certSigmaS10Tbl h794_st A0 1 F 1 d795_l1 = true := checkDesubChildren_cons_of d803_ok d795_l2_ok
private def d804 : DesubTree := (DR 8)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl h794_st (A0.setP 1 0) d804 = true := rfl
private def d795_l0 : List DesubTree := d804 :: d795_l1
private theorem d795_l0_ok : checkDesubChildren certSigmaS10Tbl h794_st A0 1 F 0 d795_l0 = true := checkDesubChildren_cons_of d804_ok d795_l1_ok
private def d795 : DesubTree := BP 1 d795_l0
private theorem d795_ok : checkDesubTree certSigmaS10Tbl h794_st A0 d795 = true := checkDesubTree_branchP_of rfl d795_l0_ok
private def h794 : HereWit := HD d795
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T] h794 = true := checkHereWit_deadDesub_of (st' := h794_st) rfl d795_ok
private def h806 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h806_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,F] h806 = true := rfl
private def t807 : ShortTree := PF
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,F] t807 = true := rfl
private def h809_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T])] 7)
private def d810_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d810_tl_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 7 d810_tl = true := rfl
private def d811_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d811_tl_ok : checkDesubChildren certSigmaS10Tbl h809_st (A0.setS 1 6) 0 F 4 d811_tl = true := rfl
private def d812 : DesubTree := (DG 0 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl h809_st ((A0.setS 1 6).setP 0 3) d812 = true := rfl
private def d811_l3 : List DesubTree := d812 :: d811_tl
private theorem d811_l3_ok : checkDesubChildren certSigmaS10Tbl h809_st (A0.setS 1 6) 0 F 3 d811_l3 = true := checkDesubChildren_cons_of d812_ok d811_tl_ok
private def d813 : DesubTree := (DG 0 0)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl h809_st ((A0.setS 1 6).setP 0 2) d813 = true := rfl
private def d811_l2 : List DesubTree := d813 :: d811_l3
private theorem d811_l2_ok : checkDesubChildren certSigmaS10Tbl h809_st (A0.setS 1 6) 0 F 2 d811_l2 = true := checkDesubChildren_cons_of d813_ok d811_l3_ok
private def d814 : DesubTree := (DG 0 0)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl h809_st ((A0.setS 1 6).setP 0 1) d814 = true := rfl
private def d811_l1 : List DesubTree := d814 :: d811_l2
private theorem d811_l1_ok : checkDesubChildren certSigmaS10Tbl h809_st (A0.setS 1 6) 0 F 1 d811_l1 = true := checkDesubChildren_cons_of d814_ok d811_l2_ok
private def d815 : DesubTree := (DG 0 0)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl h809_st ((A0.setS 1 6).setP 0 0) d815 = true := rfl
private def d811_l0 : List DesubTree := d815 :: d811_l1
private theorem d811_l0_ok : checkDesubChildren certSigmaS10Tbl h809_st (A0.setS 1 6) 0 F 0 d811_l0 = true := checkDesubChildren_cons_of d815_ok d811_l1_ok
private def d811 : DesubTree := BP 0 d811_l0
private theorem d811_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setS 1 6) d811 = true := checkDesubTree_branchP_of rfl d811_l0_ok
private def d810_l6 : List DesubTree := d811 :: d810_tl
private theorem d810_l6_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 6 d810_l6 = true := checkDesubChildren_cons_of d811_ok d810_tl_ok
private def d816 : DesubTree := (DL 8)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setS 1 5) d816 = true := rfl
private def d810_l5 : List DesubTree := d816 :: d810_l6
private theorem d810_l5_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 5 d810_l5 = true := checkDesubChildren_cons_of d816_ok d810_l6_ok
private def d817 : DesubTree := (DL 8)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setS 1 4) d817 = true := rfl
private def d810_l4 : List DesubTree := d817 :: d810_l5
private theorem d810_l4_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 4 d810_l4 = true := checkDesubChildren_cons_of d817_ok d810_l5_ok
private def d818 : DesubTree := (DL 8)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setS 1 3) d818 = true := rfl
private def d810_l3 : List DesubTree := d818 :: d810_l4
private theorem d810_l3_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 3 d810_l3 = true := checkDesubChildren_cons_of d818_ok d810_l4_ok
private def d819 : DesubTree := (DL 8)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setS 1 2) d819 = true := rfl
private def d810_l2 : List DesubTree := d819 :: d810_l3
private theorem d810_l2_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 2 d810_l2 = true := checkDesubChildren_cons_of d819_ok d810_l3_ok
private def d820 : DesubTree := (DL 8)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setS 1 1) d820 = true := rfl
private def d810_l1 : List DesubTree := d820 :: d810_l2
private theorem d810_l1_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 1 d810_l1 = true := checkDesubChildren_cons_of d820_ok d810_l2_ok
private def d821 : DesubTree := (DL 8)
private theorem d821_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setS 1 0) d821 = true := rfl
private def d810_l0 : List DesubTree := d821 :: d810_l1
private theorem d810_l0_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 1 T 0 d810_l0 = true := checkDesubChildren_cons_of d821_ok d810_l1_ok
private def d810 : DesubTree := BS 1 d810_l0
private theorem d810_ok : checkDesubTree certSigmaS10Tbl h809_st A0 d810 = true := checkDesubTree_branchS_of rfl d810_l0_ok
private def h809 : HereWit := HD d810
private theorem h809_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,F,T] h809 = true := checkHereWit_deadDesub_of (st' := h809_st) rfl d810_ok
private def t822 : ShortTree := PF
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,F] t822 = true := rfl
private def h824 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,F,T,T] h824 = true := rfl
private def h826 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,F,T,T,F] h826 = true := rfl
private def t827 : ShortTree := (SL (HS (SW 519 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,F,F] t827 = true := rfl
private def t828 : ShortTree := PF
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,F,T] t828 = true := rfl
private def t825 : ShortTree := SN (some h826) t827 t828
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,F] t825 = true := checkShortTree_node_of h826_ok t827_ok t828_ok
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,T] t829 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t829
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T] t823 = true := checkShortTree_node_of h824_ok t825_ok t829_ok
private def t808 : ShortTree := SN (some h809) t822 t823
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F,T] t808 = true := checkShortTree_node_of h809_ok t822_ok t823_ok
private def t805 : ShortTree := SN (some h806) t807 t808
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,F] t805 = true := checkShortTree_node_of h806_ok t807_ok t808_ok
private def h831 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h831_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,T] h831 = true := rfl
private def h833 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h833_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,T,F] h833 = true := rfl
private def h835_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F])] 7)
private def d836_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d836_tl_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 7 d836_tl = true := rfl
private def d837_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d837_tl_ok : checkDesubChildren certSigmaS10Tbl h835_st (A0.setS 1 6) 0 F 4 d837_tl = true := rfl
private def d838 : DesubTree := (DG 0 0)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl h835_st ((A0.setS 1 6).setP 0 3) d838 = true := rfl
private def d837_l3 : List DesubTree := d838 :: d837_tl
private theorem d837_l3_ok : checkDesubChildren certSigmaS10Tbl h835_st (A0.setS 1 6) 0 F 3 d837_l3 = true := checkDesubChildren_cons_of d838_ok d837_tl_ok
private def d839 : DesubTree := (DG 0 0)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl h835_st ((A0.setS 1 6).setP 0 2) d839 = true := rfl
private def d837_l2 : List DesubTree := d839 :: d837_l3
private theorem d837_l2_ok : checkDesubChildren certSigmaS10Tbl h835_st (A0.setS 1 6) 0 F 2 d837_l2 = true := checkDesubChildren_cons_of d839_ok d837_l3_ok
private def d840 : DesubTree := (DG 0 0)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl h835_st ((A0.setS 1 6).setP 0 1) d840 = true := rfl
private def d837_l1 : List DesubTree := d840 :: d837_l2
private theorem d837_l1_ok : checkDesubChildren certSigmaS10Tbl h835_st (A0.setS 1 6) 0 F 1 d837_l1 = true := checkDesubChildren_cons_of d840_ok d837_l2_ok
private def d841 : DesubTree := (DG 0 0)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl h835_st ((A0.setS 1 6).setP 0 0) d841 = true := rfl
private def d837_l0 : List DesubTree := d841 :: d837_l1
private theorem d837_l0_ok : checkDesubChildren certSigmaS10Tbl h835_st (A0.setS 1 6) 0 F 0 d837_l0 = true := checkDesubChildren_cons_of d841_ok d837_l1_ok
private def d837 : DesubTree := BP 0 d837_l0
private theorem d837_ok : checkDesubTree certSigmaS10Tbl h835_st (A0.setS 1 6) d837 = true := checkDesubTree_branchP_of rfl d837_l0_ok
private def d836_l6 : List DesubTree := d837 :: d836_tl
private theorem d836_l6_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 6 d836_l6 = true := checkDesubChildren_cons_of d837_ok d836_tl_ok
private def d842 : DesubTree := (DL 8)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl h835_st (A0.setS 1 5) d842 = true := rfl
private def d836_l5 : List DesubTree := d842 :: d836_l6
private theorem d836_l5_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 5 d836_l5 = true := checkDesubChildren_cons_of d842_ok d836_l6_ok
private def d843 : DesubTree := (DL 8)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl h835_st (A0.setS 1 4) d843 = true := rfl
private def d836_l4 : List DesubTree := d843 :: d836_l5
private theorem d836_l4_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 4 d836_l4 = true := checkDesubChildren_cons_of d843_ok d836_l5_ok
private def d844 : DesubTree := (DL 8)
private theorem d844_ok : checkDesubTree certSigmaS10Tbl h835_st (A0.setS 1 3) d844 = true := rfl
private def d836_l3 : List DesubTree := d844 :: d836_l4
private theorem d836_l3_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 3 d836_l3 = true := checkDesubChildren_cons_of d844_ok d836_l4_ok
private def d845 : DesubTree := (DL 8)
private theorem d845_ok : checkDesubTree certSigmaS10Tbl h835_st (A0.setS 1 2) d845 = true := rfl
private def d836_l2 : List DesubTree := d845 :: d836_l3
private theorem d836_l2_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 2 d836_l2 = true := checkDesubChildren_cons_of d845_ok d836_l3_ok
private def d846 : DesubTree := (DL 8)
private theorem d846_ok : checkDesubTree certSigmaS10Tbl h835_st (A0.setS 1 1) d846 = true := rfl
private def d836_l1 : List DesubTree := d846 :: d836_l2
private theorem d836_l1_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 1 d836_l1 = true := checkDesubChildren_cons_of d846_ok d836_l2_ok
private def d847 : DesubTree := (DL 8)
private theorem d847_ok : checkDesubTree certSigmaS10Tbl h835_st (A0.setS 1 0) d847 = true := rfl
private def d836_l0 : List DesubTree := d847 :: d836_l1
private theorem d836_l0_ok : checkDesubChildren certSigmaS10Tbl h835_st A0 1 T 0 d836_l0 = true := checkDesubChildren_cons_of d847_ok d836_l1_ok
private def d836 : DesubTree := BS 1 d836_l0
private theorem d836_ok : checkDesubTree certSigmaS10Tbl h835_st A0 d836 = true := checkDesubTree_branchS_of rfl d836_l0_ok
private def h835 : HereWit := HD d836
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,T,F,F] h835 = true := checkHereWit_deadDesub_of (st' := h835_st) rfl d836_ok
private def t848 : ShortTree := PF
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,F] t848 = true := rfl
private def h850 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h850_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,T,F,F,T] h850 = true := rfl
private def h852_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F])] 7)
private def d853_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d853_tl_ok : checkDesubChildren certSigmaS10Tbl h852_st A0 1 F 3 d853_tl = true := rfl
private def d854_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d854_tl_ok : checkDesubChildren certSigmaS10Tbl h852_st (A0.setP 1 2) 0 T 6 d854_tl = true := rfl
private def d855 : DesubTree := (DG 0 1)
private theorem d855_ok : checkDesubTree certSigmaS10Tbl h852_st ((A0.setP 1 2).setS 0 5) d855 = true := rfl
private def d854_l5 : List DesubTree := d855 :: d854_tl
private theorem d854_l5_ok : checkDesubChildren certSigmaS10Tbl h852_st (A0.setP 1 2) 0 T 5 d854_l5 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d856 : DesubTree := (DG 0 1)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl h852_st ((A0.setP 1 2).setS 0 4) d856 = true := rfl
private def d854_l4 : List DesubTree := d856 :: d854_l5
private theorem d854_l4_ok : checkDesubChildren certSigmaS10Tbl h852_st (A0.setP 1 2) 0 T 4 d854_l4 = true := checkDesubChildren_cons_of d856_ok d854_l5_ok
private def d857 : DesubTree := (DG 0 1)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl h852_st ((A0.setP 1 2).setS 0 3) d857 = true := rfl
private def d854_l3 : List DesubTree := d857 :: d854_l4
private theorem d854_l3_ok : checkDesubChildren certSigmaS10Tbl h852_st (A0.setP 1 2) 0 T 3 d854_l3 = true := checkDesubChildren_cons_of d857_ok d854_l4_ok
private def d858 : DesubTree := (DG 0 1)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl h852_st ((A0.setP 1 2).setS 0 2) d858 = true := rfl
private def d854_l2 : List DesubTree := d858 :: d854_l3
private theorem d854_l2_ok : checkDesubChildren certSigmaS10Tbl h852_st (A0.setP 1 2) 0 T 2 d854_l2 = true := checkDesubChildren_cons_of d858_ok d854_l3_ok
private def d859 : DesubTree := (DG 0 1)
private theorem d859_ok : checkDesubTree certSigmaS10Tbl h852_st ((A0.setP 1 2).setS 0 1) d859 = true := rfl
private def d854_l1 : List DesubTree := d859 :: d854_l2
private theorem d854_l1_ok : checkDesubChildren certSigmaS10Tbl h852_st (A0.setP 1 2) 0 T 1 d854_l1 = true := checkDesubChildren_cons_of d859_ok d854_l2_ok
private def d860 : DesubTree := (DG 0 1)
private theorem d860_ok : checkDesubTree certSigmaS10Tbl h852_st ((A0.setP 1 2).setS 0 0) d860 = true := rfl
private def d854_l0 : List DesubTree := d860 :: d854_l1
private theorem d854_l0_ok : checkDesubChildren certSigmaS10Tbl h852_st (A0.setP 1 2) 0 T 0 d854_l0 = true := checkDesubChildren_cons_of d860_ok d854_l1_ok
private def d854 : DesubTree := BS 0 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS10Tbl h852_st (A0.setP 1 2) d854 = true := checkDesubTree_branchS_of rfl d854_l0_ok
private def d853_l2 : List DesubTree := d854 :: d853_tl
private theorem d853_l2_ok : checkDesubChildren certSigmaS10Tbl h852_st A0 1 F 2 d853_l2 = true := checkDesubChildren_cons_of d854_ok d853_tl_ok
private def d861 : DesubTree := (DR 8)
private theorem d861_ok : checkDesubTree certSigmaS10Tbl h852_st (A0.setP 1 1) d861 = true := rfl
private def d853_l1 : List DesubTree := d861 :: d853_l2
private theorem d853_l1_ok : checkDesubChildren certSigmaS10Tbl h852_st A0 1 F 1 d853_l1 = true := checkDesubChildren_cons_of d861_ok d853_l2_ok
private def d862 : DesubTree := (DR 8)
private theorem d862_ok : checkDesubTree certSigmaS10Tbl h852_st (A0.setP 1 0) d862 = true := rfl
private def d853_l0 : List DesubTree := d862 :: d853_l1
private theorem d853_l0_ok : checkDesubChildren certSigmaS10Tbl h852_st A0 1 F 0 d853_l0 = true := checkDesubChildren_cons_of d862_ok d853_l1_ok
private def d853 : DesubTree := BP 1 d853_l0
private theorem d853_ok : checkDesubTree certSigmaS10Tbl h852_st A0 d853 = true := checkDesubTree_branchP_of rfl d853_l0_ok
private def h852 : HereWit := HD d853
private theorem h852_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,F,T,T,F,F,T,T,F,F,T,F] h852 = true := checkHereWit_deadDesub_of (st' := h852_st) rfl d853_ok
private def t851 : ShortTree := SL h852
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,T,F] t851 = true := checkShortTree_leaf_of rfl h852_ok
private def t863 : ShortTree := PF
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,T,T] t863 = true := rfl
private def t849 : ShortTree := SN (some h850) t851 t863
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,T] t849 = true := checkShortTree_node_of h850_ok t851_ok t863_ok
private def t834 : ShortTree := SN (some h835) t848 t849
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F] t834 = true := checkShortTree_node_of h835_ok t848_ok t849_ok
private def t864 : ShortTree := PF
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,T] t864 = true := rfl
private def t832 : ShortTree := SN (some h833) t834 t864
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,F] t832 = true := checkShortTree_node_of h833_ok t834_ok t864_ok
private def t865 : ShortTree := PF
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T,T] t865 = true := rfl
private def t830 : ShortTree := SN (some h831) t832 t865
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T,T] t830 = true := checkShortTree_node_of h831_ok t832_ok t865_ok
private def t793 : ShortTree := SN (some h794) t805 t830
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F,T] t793 = true := checkShortTree_node_of h794_ok t805_ok t830_ok
private def t790 : ShortTree := SN (some h791) t792 t793
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,F] t790 = true := checkShortTree_node_of h791_ok t792_ok t793_ok
private def t866 : ShortTree := PF
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F,T] t866 = true := rfl
private def t778 : ShortTree := SN (some h779) t790 t866
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,F] t778 = true := checkShortTree_node_of h779_ok t790_ok t866_ok
private def t867 : ShortTree := PF
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T,T] t867 = true := rfl
private def t776 : ShortTree := SN (some h777) t778 t867
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T,T] t776 = true := checkShortTree_node_of h777_ok t778_ok t867_ok
private def t761 : ShortTree := SN (some h762) t775 t776
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F,T] t761 = true := checkShortTree_node_of h762_ok t775_ok t776_ok
private def t546 : ShortTree := SN (some h547) t555 t761
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,F] t546 = true := checkShortTree_node_of h547_ok t555_ok t761_ok
private def h869_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T]] [] []),(SF [1] [] [T,T] [T,T]),(SF [2] [] [T,T] [T,T])] 7)
private def d870_tl : List DesubTree := [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d870_tl_ok : checkDesubChildren certSigmaS10Tbl h869_st A0 1 T 1 d870_tl = true := rfl
private def d871 : DesubTree := (BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d871_ok : checkDesubTree certSigmaS10Tbl h869_st (A0.setS 1 0) d871 = true := rfl
private def d870_l0 : List DesubTree := d871 :: d870_tl
private theorem d870_l0_ok : checkDesubChildren certSigmaS10Tbl h869_st A0 1 T 0 d870_l0 = true := checkDesubChildren_cons_of d871_ok d870_tl_ok
private def d870 : DesubTree := BS 1 d870_l0
private theorem d870_ok : checkDesubTree certSigmaS10Tbl h869_st A0 d870 = true := checkDesubTree_branchS_of rfl d870_l0_ok
private def h869 : HereWit := HD d870
private theorem h869_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T] h869 = true := checkHereWit_deadDesub_of (st' := h869_st) rfl d870_ok
private def h873_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F]] [] []),(SF [1] [] [T,T,F] [T,T,F]),(SF [2] [] [T,T,F] [T,T,F])] 7)
private def d874_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d874_tl_ok : checkDesubChildren certSigmaS10Tbl h873_st A0 1 F 3 d874_tl = true := rfl
private def d875_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d875_tl_ok : checkDesubChildren certSigmaS10Tbl h873_st (A0.setP 1 2) 0 T 6 d875_tl = true := rfl
private def d876 : DesubTree := (DG 0 1)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl h873_st ((A0.setP 1 2).setS 0 5) d876 = true := rfl
private def d875_l5 : List DesubTree := d876 :: d875_tl
private theorem d875_l5_ok : checkDesubChildren certSigmaS10Tbl h873_st (A0.setP 1 2) 0 T 5 d875_l5 = true := checkDesubChildren_cons_of d876_ok d875_tl_ok
private def d877 : DesubTree := (DG 0 1)
private theorem d877_ok : checkDesubTree certSigmaS10Tbl h873_st ((A0.setP 1 2).setS 0 4) d877 = true := rfl
private def d875_l4 : List DesubTree := d877 :: d875_l5
private theorem d875_l4_ok : checkDesubChildren certSigmaS10Tbl h873_st (A0.setP 1 2) 0 T 4 d875_l4 = true := checkDesubChildren_cons_of d877_ok d875_l5_ok
private def d878 : DesubTree := (DG 0 1)
private theorem d878_ok : checkDesubTree certSigmaS10Tbl h873_st ((A0.setP 1 2).setS 0 3) d878 = true := rfl
private def d875_l3 : List DesubTree := d878 :: d875_l4
private theorem d875_l3_ok : checkDesubChildren certSigmaS10Tbl h873_st (A0.setP 1 2) 0 T 3 d875_l3 = true := checkDesubChildren_cons_of d878_ok d875_l4_ok
private def d879 : DesubTree := (DG 0 1)
private theorem d879_ok : checkDesubTree certSigmaS10Tbl h873_st ((A0.setP 1 2).setS 0 2) d879 = true := rfl
private def d875_l2 : List DesubTree := d879 :: d875_l3
private theorem d875_l2_ok : checkDesubChildren certSigmaS10Tbl h873_st (A0.setP 1 2) 0 T 2 d875_l2 = true := checkDesubChildren_cons_of d879_ok d875_l3_ok
private def d880 : DesubTree := (DG 0 1)
private theorem d880_ok : checkDesubTree certSigmaS10Tbl h873_st ((A0.setP 1 2).setS 0 1) d880 = true := rfl
private def d875_l1 : List DesubTree := d880 :: d875_l2
private theorem d875_l1_ok : checkDesubChildren certSigmaS10Tbl h873_st (A0.setP 1 2) 0 T 1 d875_l1 = true := checkDesubChildren_cons_of d880_ok d875_l2_ok
private def d881 : DesubTree := (DG 0 1)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl h873_st ((A0.setP 1 2).setS 0 0) d881 = true := rfl
private def d875_l0 : List DesubTree := d881 :: d875_l1
private theorem d875_l0_ok : checkDesubChildren certSigmaS10Tbl h873_st (A0.setP 1 2) 0 T 0 d875_l0 = true := checkDesubChildren_cons_of d881_ok d875_l1_ok
private def d875 : DesubTree := BS 0 d875_l0
private theorem d875_ok : checkDesubTree certSigmaS10Tbl h873_st (A0.setP 1 2) d875 = true := checkDesubTree_branchS_of rfl d875_l0_ok
private def d874_l2 : List DesubTree := d875 :: d874_tl
private theorem d874_l2_ok : checkDesubChildren certSigmaS10Tbl h873_st A0 1 F 2 d874_l2 = true := checkDesubChildren_cons_of d875_ok d874_tl_ok
private def d882 : DesubTree := (DR 8)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl h873_st (A0.setP 1 1) d882 = true := rfl
private def d874_l1 : List DesubTree := d882 :: d874_l2
private theorem d874_l1_ok : checkDesubChildren certSigmaS10Tbl h873_st A0 1 F 1 d874_l1 = true := checkDesubChildren_cons_of d882_ok d874_l2_ok
private def d883 : DesubTree := (DR 8)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl h873_st (A0.setP 1 0) d883 = true := rfl
private def d874_l0 : List DesubTree := d883 :: d874_l1
private theorem d874_l0_ok : checkDesubChildren certSigmaS10Tbl h873_st A0 1 F 0 d874_l0 = true := checkDesubChildren_cons_of d883_ok d874_l1_ok
private def d874 : DesubTree := BP 1 d874_l0
private theorem d874_ok : checkDesubTree certSigmaS10Tbl h873_st A0 d874 = true := checkDesubTree_branchP_of rfl d874_l0_ok
private def h873 : HereWit := HD d874
private theorem h873_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F] h873 = true := checkHereWit_deadDesub_of (st' := h873_st) rfl d874_ok
private def h885_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F]] [] []),(SF [1] [] [T,T,F,F] [T,T,F,F]),(SF [2] [] [T,T,F,F] [T,T,F,F])] 7)
private def d886_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d886_tl_ok : checkDesubChildren certSigmaS10Tbl h885_st A0 1 F 3 d886_tl = true := rfl
private def d887_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d887_tl_ok : checkDesubChildren certSigmaS10Tbl h885_st (A0.setP 1 2) 0 T 6 d887_tl = true := rfl
private def d888 : DesubTree := (DG 0 1)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl h885_st ((A0.setP 1 2).setS 0 5) d888 = true := rfl
private def d887_l5 : List DesubTree := d888 :: d887_tl
private theorem d887_l5_ok : checkDesubChildren certSigmaS10Tbl h885_st (A0.setP 1 2) 0 T 5 d887_l5 = true := checkDesubChildren_cons_of d888_ok d887_tl_ok
private def d889 : DesubTree := (DG 0 1)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl h885_st ((A0.setP 1 2).setS 0 4) d889 = true := rfl
private def d887_l4 : List DesubTree := d889 :: d887_l5
private theorem d887_l4_ok : checkDesubChildren certSigmaS10Tbl h885_st (A0.setP 1 2) 0 T 4 d887_l4 = true := checkDesubChildren_cons_of d889_ok d887_l5_ok
private def d890 : DesubTree := (DG 0 1)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl h885_st ((A0.setP 1 2).setS 0 3) d890 = true := rfl
private def d887_l3 : List DesubTree := d890 :: d887_l4
private theorem d887_l3_ok : checkDesubChildren certSigmaS10Tbl h885_st (A0.setP 1 2) 0 T 3 d887_l3 = true := checkDesubChildren_cons_of d890_ok d887_l4_ok
private def d891 : DesubTree := (DG 0 1)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl h885_st ((A0.setP 1 2).setS 0 2) d891 = true := rfl
private def d887_l2 : List DesubTree := d891 :: d887_l3
private theorem d887_l2_ok : checkDesubChildren certSigmaS10Tbl h885_st (A0.setP 1 2) 0 T 2 d887_l2 = true := checkDesubChildren_cons_of d891_ok d887_l3_ok
private def d892 : DesubTree := (DG 0 1)
private theorem d892_ok : checkDesubTree certSigmaS10Tbl h885_st ((A0.setP 1 2).setS 0 1) d892 = true := rfl
private def d887_l1 : List DesubTree := d892 :: d887_l2
private theorem d887_l1_ok : checkDesubChildren certSigmaS10Tbl h885_st (A0.setP 1 2) 0 T 1 d887_l1 = true := checkDesubChildren_cons_of d892_ok d887_l2_ok
private def d893 : DesubTree := (DG 0 1)
private theorem d893_ok : checkDesubTree certSigmaS10Tbl h885_st ((A0.setP 1 2).setS 0 0) d893 = true := rfl
private def d887_l0 : List DesubTree := d893 :: d887_l1
private theorem d887_l0_ok : checkDesubChildren certSigmaS10Tbl h885_st (A0.setP 1 2) 0 T 0 d887_l0 = true := checkDesubChildren_cons_of d893_ok d887_l1_ok
private def d887 : DesubTree := BS 0 d887_l0
private theorem d887_ok : checkDesubTree certSigmaS10Tbl h885_st (A0.setP 1 2) d887 = true := checkDesubTree_branchS_of rfl d887_l0_ok
private def d886_l2 : List DesubTree := d887 :: d886_tl
private theorem d886_l2_ok : checkDesubChildren certSigmaS10Tbl h885_st A0 1 F 2 d886_l2 = true := checkDesubChildren_cons_of d887_ok d886_tl_ok
private def d894 : DesubTree := (DR 8)
private theorem d894_ok : checkDesubTree certSigmaS10Tbl h885_st (A0.setP 1 1) d894 = true := rfl
private def d886_l1 : List DesubTree := d894 :: d886_l2
private theorem d886_l1_ok : checkDesubChildren certSigmaS10Tbl h885_st A0 1 F 1 d886_l1 = true := checkDesubChildren_cons_of d894_ok d886_l2_ok
private def d895 : DesubTree := (DR 8)
private theorem d895_ok : checkDesubTree certSigmaS10Tbl h885_st (A0.setP 1 0) d895 = true := rfl
private def d886_l0 : List DesubTree := d895 :: d886_l1
private theorem d886_l0_ok : checkDesubChildren certSigmaS10Tbl h885_st A0 1 F 0 d886_l0 = true := checkDesubChildren_cons_of d895_ok d886_l1_ok
private def d886 : DesubTree := BP 1 d886_l0
private theorem d886_ok : checkDesubTree certSigmaS10Tbl h885_st A0 d886 = true := checkDesubTree_branchP_of rfl d886_l0_ok
private def h885 : HereWit := HD d886
private theorem h885_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F] h885 = true := checkHereWit_deadDesub_of (st' := h885_st) rfl d886_ok
private def t896 : ShortTree := PF
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,F] t896 = true := rfl
private def h898_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T]] [] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [2] [] [T,T,F,F,T] [T,T,F,F,T])] 7)
private def d899_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d899_tl_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 1 F 3 d899_tl = true := rfl
private def d900_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d900_tl_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 1 2) 0 T 6 d900_tl = true := rfl
private def d901 : DesubTree := (DG 0 1)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 1 2).setS 0 5) d901 = true := rfl
private def d900_l5 : List DesubTree := d901 :: d900_tl
private theorem d900_l5_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 1 2) 0 T 5 d900_l5 = true := checkDesubChildren_cons_of d901_ok d900_tl_ok
private def d902 : DesubTree := (DG 0 1)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 1 2).setS 0 4) d902 = true := rfl
private def d900_l4 : List DesubTree := d902 :: d900_l5
private theorem d900_l4_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 1 2) 0 T 4 d900_l4 = true := checkDesubChildren_cons_of d902_ok d900_l5_ok
private def d903 : DesubTree := (DG 0 1)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 1 2).setS 0 3) d903 = true := rfl
private def d900_l3 : List DesubTree := d903 :: d900_l4
private theorem d900_l3_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 1 2) 0 T 3 d900_l3 = true := checkDesubChildren_cons_of d903_ok d900_l4_ok
private def d904 : DesubTree := (DG 0 1)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 1 2).setS 0 2) d904 = true := rfl
private def d900_l2 : List DesubTree := d904 :: d900_l3
private theorem d900_l2_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 1 2) 0 T 2 d900_l2 = true := checkDesubChildren_cons_of d904_ok d900_l3_ok
private def d905 : DesubTree := (DG 0 1)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 1 2).setS 0 1) d905 = true := rfl
private def d900_l1 : List DesubTree := d905 :: d900_l2
private theorem d900_l1_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 1 2) 0 T 1 d900_l1 = true := checkDesubChildren_cons_of d905_ok d900_l2_ok
private def d906 : DesubTree := (DG 0 1)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 1 2).setS 0 0) d906 = true := rfl
private def d900_l0 : List DesubTree := d906 :: d900_l1
private theorem d900_l0_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 1 2) 0 T 0 d900_l0 = true := checkDesubChildren_cons_of d906_ok d900_l1_ok
private def d900 : DesubTree := BS 0 d900_l0
private theorem d900_ok : checkDesubTree certSigmaS10Tbl h898_st (A0.setP 1 2) d900 = true := checkDesubTree_branchS_of rfl d900_l0_ok
private def d899_l2 : List DesubTree := d900 :: d899_tl
private theorem d899_l2_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 1 F 2 d899_l2 = true := checkDesubChildren_cons_of d900_ok d899_tl_ok
private def d907 : DesubTree := (DR 8)
private theorem d907_ok : checkDesubTree certSigmaS10Tbl h898_st (A0.setP 1 1) d907 = true := rfl
private def d899_l1 : List DesubTree := d907 :: d899_l2
private theorem d899_l1_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 1 F 1 d899_l1 = true := checkDesubChildren_cons_of d907_ok d899_l2_ok
private def d908 : DesubTree := (DR 8)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl h898_st (A0.setP 1 0) d908 = true := rfl
private def d899_l0 : List DesubTree := d908 :: d899_l1
private theorem d899_l0_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 1 F 0 d899_l0 = true := checkDesubChildren_cons_of d908_ok d899_l1_ok
private def d899 : DesubTree := BP 1 d899_l0
private theorem d899_ok : checkDesubTree certSigmaS10Tbl h898_st A0 d899 = true := checkDesubTree_branchP_of rfl d899_l0_ok
private def h898 : HereWit := HD d899
private theorem h898_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T] h898 = true := checkHereWit_deadDesub_of (st' := h898_st) rfl d899_ok
private def h910 : HereWit := (HS (SW 520 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h910_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F] h910 = true := rfl
private def h912 : HereWit := (HS (SW 521 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h912_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F] h912 = true := rfl
private def t913 : ShortTree := PF
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,F] t913 = true := rfl
private def h915_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 7)
private def d916_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d916_tl_ok : checkDesubChildren certSigmaS10Tbl h915_st A0 1 F 3 d916_tl = true := rfl
private def d917_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d917_tl_ok : checkDesubChildren certSigmaS10Tbl h915_st (A0.setP 1 2) 0 T 6 d917_tl = true := rfl
private def d918 : DesubTree := (DG 0 1)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl h915_st ((A0.setP 1 2).setS 0 5) d918 = true := rfl
private def d917_l5 : List DesubTree := d918 :: d917_tl
private theorem d917_l5_ok : checkDesubChildren certSigmaS10Tbl h915_st (A0.setP 1 2) 0 T 5 d917_l5 = true := checkDesubChildren_cons_of d918_ok d917_tl_ok
private def d919 : DesubTree := (DG 0 1)
private theorem d919_ok : checkDesubTree certSigmaS10Tbl h915_st ((A0.setP 1 2).setS 0 4) d919 = true := rfl
private def d917_l4 : List DesubTree := d919 :: d917_l5
private theorem d917_l4_ok : checkDesubChildren certSigmaS10Tbl h915_st (A0.setP 1 2) 0 T 4 d917_l4 = true := checkDesubChildren_cons_of d919_ok d917_l5_ok
private def d920 : DesubTree := (DG 0 1)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl h915_st ((A0.setP 1 2).setS 0 3) d920 = true := rfl
private def d917_l3 : List DesubTree := d920 :: d917_l4
private theorem d917_l3_ok : checkDesubChildren certSigmaS10Tbl h915_st (A0.setP 1 2) 0 T 3 d917_l3 = true := checkDesubChildren_cons_of d920_ok d917_l4_ok
private def d921 : DesubTree := (DG 0 1)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl h915_st ((A0.setP 1 2).setS 0 2) d921 = true := rfl
private def d917_l2 : List DesubTree := d921 :: d917_l3
private theorem d917_l2_ok : checkDesubChildren certSigmaS10Tbl h915_st (A0.setP 1 2) 0 T 2 d917_l2 = true := checkDesubChildren_cons_of d921_ok d917_l3_ok
private def d922 : DesubTree := (DG 0 1)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl h915_st ((A0.setP 1 2).setS 0 1) d922 = true := rfl
private def d917_l1 : List DesubTree := d922 :: d917_l2
private theorem d917_l1_ok : checkDesubChildren certSigmaS10Tbl h915_st (A0.setP 1 2) 0 T 1 d917_l1 = true := checkDesubChildren_cons_of d922_ok d917_l2_ok
private def d923 : DesubTree := (DG 0 1)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl h915_st ((A0.setP 1 2).setS 0 0) d923 = true := rfl
private def d917_l0 : List DesubTree := d923 :: d917_l1
private theorem d917_l0_ok : checkDesubChildren certSigmaS10Tbl h915_st (A0.setP 1 2) 0 T 0 d917_l0 = true := checkDesubChildren_cons_of d923_ok d917_l1_ok
private def d917 : DesubTree := BS 0 d917_l0
private theorem d917_ok : checkDesubTree certSigmaS10Tbl h915_st (A0.setP 1 2) d917 = true := checkDesubTree_branchS_of rfl d917_l0_ok
private def d916_l2 : List DesubTree := d917 :: d916_tl
private theorem d916_l2_ok : checkDesubChildren certSigmaS10Tbl h915_st A0 1 F 2 d916_l2 = true := checkDesubChildren_cons_of d917_ok d916_tl_ok
private def d924 : DesubTree := (DR 8)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl h915_st (A0.setP 1 1) d924 = true := rfl
private def d916_l1 : List DesubTree := d924 :: d916_l2
private theorem d916_l1_ok : checkDesubChildren certSigmaS10Tbl h915_st A0 1 F 1 d916_l1 = true := checkDesubChildren_cons_of d924_ok d916_l2_ok
private def d925 : DesubTree := (DR 8)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl h915_st (A0.setP 1 0) d925 = true := rfl
private def d916_l0 : List DesubTree := d925 :: d916_l1
private theorem d916_l0_ok : checkDesubChildren certSigmaS10Tbl h915_st A0 1 F 0 d916_l0 = true := checkDesubChildren_cons_of d925_ok d916_l1_ok
private def d916 : DesubTree := BP 1 d916_l0
private theorem d916_ok : checkDesubTree certSigmaS10Tbl h915_st A0 d916 = true := checkDesubTree_branchP_of rfl d916_l0_ok
private def h915 : HereWit := HD d916
private theorem h915_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T] h915 = true := checkHereWit_deadDesub_of (st' := h915_st) rfl d916_ok
private def h927 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h927_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T,F] h927 = true := rfl
private def t928 : ShortTree := PF
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,F] t928 = true := rfl
private def h930_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T])] 7)
private def d931_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d931_tl_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 7 d931_tl = true := rfl
private def d932_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d932_tl_ok : checkDesubChildren certSigmaS10Tbl h930_st (A0.setS 1 6) 0 F 4 d932_tl = true := rfl
private def d933 : DesubTree := (DG 0 0)
private theorem d933_ok : checkDesubTree certSigmaS10Tbl h930_st ((A0.setS 1 6).setP 0 3) d933 = true := rfl
private def d932_l3 : List DesubTree := d933 :: d932_tl
private theorem d932_l3_ok : checkDesubChildren certSigmaS10Tbl h930_st (A0.setS 1 6) 0 F 3 d932_l3 = true := checkDesubChildren_cons_of d933_ok d932_tl_ok
private def d934 : DesubTree := (DG 0 0)
private theorem d934_ok : checkDesubTree certSigmaS10Tbl h930_st ((A0.setS 1 6).setP 0 2) d934 = true := rfl
private def d932_l2 : List DesubTree := d934 :: d932_l3
private theorem d932_l2_ok : checkDesubChildren certSigmaS10Tbl h930_st (A0.setS 1 6) 0 F 2 d932_l2 = true := checkDesubChildren_cons_of d934_ok d932_l3_ok
private def d935 : DesubTree := (DG 0 0)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl h930_st ((A0.setS 1 6).setP 0 1) d935 = true := rfl
private def d932_l1 : List DesubTree := d935 :: d932_l2
private theorem d932_l1_ok : checkDesubChildren certSigmaS10Tbl h930_st (A0.setS 1 6) 0 F 1 d932_l1 = true := checkDesubChildren_cons_of d935_ok d932_l2_ok
private def d936 : DesubTree := (DG 0 0)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl h930_st ((A0.setS 1 6).setP 0 0) d936 = true := rfl
private def d932_l0 : List DesubTree := d936 :: d932_l1
private theorem d932_l0_ok : checkDesubChildren certSigmaS10Tbl h930_st (A0.setS 1 6) 0 F 0 d932_l0 = true := checkDesubChildren_cons_of d936_ok d932_l1_ok
private def d932 : DesubTree := BP 0 d932_l0
private theorem d932_ok : checkDesubTree certSigmaS10Tbl h930_st (A0.setS 1 6) d932 = true := checkDesubTree_branchP_of rfl d932_l0_ok
private def d931_l6 : List DesubTree := d932 :: d931_tl
private theorem d931_l6_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 6 d931_l6 = true := checkDesubChildren_cons_of d932_ok d931_tl_ok
private def d937 : DesubTree := (DL 8)
private theorem d937_ok : checkDesubTree certSigmaS10Tbl h930_st (A0.setS 1 5) d937 = true := rfl
private def d931_l5 : List DesubTree := d937 :: d931_l6
private theorem d931_l5_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 5 d931_l5 = true := checkDesubChildren_cons_of d937_ok d931_l6_ok
private def d938 : DesubTree := (DL 8)
private theorem d938_ok : checkDesubTree certSigmaS10Tbl h930_st (A0.setS 1 4) d938 = true := rfl
private def d931_l4 : List DesubTree := d938 :: d931_l5
private theorem d931_l4_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 4 d931_l4 = true := checkDesubChildren_cons_of d938_ok d931_l5_ok
private def d939 : DesubTree := (DL 8)
private theorem d939_ok : checkDesubTree certSigmaS10Tbl h930_st (A0.setS 1 3) d939 = true := rfl
private def d931_l3 : List DesubTree := d939 :: d931_l4
private theorem d931_l3_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 3 d931_l3 = true := checkDesubChildren_cons_of d939_ok d931_l4_ok
private def d940 : DesubTree := (DL 8)
private theorem d940_ok : checkDesubTree certSigmaS10Tbl h930_st (A0.setS 1 2) d940 = true := rfl
private def d931_l2 : List DesubTree := d940 :: d931_l3
private theorem d931_l2_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 2 d931_l2 = true := checkDesubChildren_cons_of d940_ok d931_l3_ok
private def d941 : DesubTree := (DL 8)
private theorem d941_ok : checkDesubTree certSigmaS10Tbl h930_st (A0.setS 1 1) d941 = true := rfl
private def d931_l1 : List DesubTree := d941 :: d931_l2
private theorem d931_l1_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 1 d931_l1 = true := checkDesubChildren_cons_of d941_ok d931_l2_ok
private def d942 : DesubTree := (DL 8)
private theorem d942_ok : checkDesubTree certSigmaS10Tbl h930_st (A0.setS 1 0) d942 = true := rfl
private def d931_l0 : List DesubTree := d942 :: d931_l1
private theorem d931_l0_ok : checkDesubChildren certSigmaS10Tbl h930_st A0 1 T 0 d931_l0 = true := checkDesubChildren_cons_of d942_ok d931_l1_ok
private def d931 : DesubTree := BS 1 d931_l0
private theorem d931_ok : checkDesubTree certSigmaS10Tbl h930_st A0 d931 = true := checkDesubTree_branchS_of rfl d931_l0_ok
private def h930 : HereWit := HD d931
private theorem h930_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T,F,T] h930 = true := checkHereWit_deadDesub_of (st' := h930_st) rfl d931_ok
private def t943 : ShortTree := PF
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,F] t943 = true := rfl
private def h945 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h945_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T,F,T,T] h945 = true := rfl
private def h947_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F])] 7)
private def d948_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d948_tl_ok : checkDesubChildren certSigmaS10Tbl h947_st A0 1 F 3 d948_tl = true := rfl
private def d949_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d949_tl_ok : checkDesubChildren certSigmaS10Tbl h947_st (A0.setP 1 2) 0 T 6 d949_tl = true := rfl
private def d950 : DesubTree := (DG 0 1)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl h947_st ((A0.setP 1 2).setS 0 5) d950 = true := rfl
private def d949_l5 : List DesubTree := d950 :: d949_tl
private theorem d949_l5_ok : checkDesubChildren certSigmaS10Tbl h947_st (A0.setP 1 2) 0 T 5 d949_l5 = true := checkDesubChildren_cons_of d950_ok d949_tl_ok
private def d951 : DesubTree := (DG 0 1)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl h947_st ((A0.setP 1 2).setS 0 4) d951 = true := rfl
private def d949_l4 : List DesubTree := d951 :: d949_l5
private theorem d949_l4_ok : checkDesubChildren certSigmaS10Tbl h947_st (A0.setP 1 2) 0 T 4 d949_l4 = true := checkDesubChildren_cons_of d951_ok d949_l5_ok
private def d952 : DesubTree := (DG 0 1)
private theorem d952_ok : checkDesubTree certSigmaS10Tbl h947_st ((A0.setP 1 2).setS 0 3) d952 = true := rfl
private def d949_l3 : List DesubTree := d952 :: d949_l4
private theorem d949_l3_ok : checkDesubChildren certSigmaS10Tbl h947_st (A0.setP 1 2) 0 T 3 d949_l3 = true := checkDesubChildren_cons_of d952_ok d949_l4_ok
private def d953 : DesubTree := (DG 0 1)
private theorem d953_ok : checkDesubTree certSigmaS10Tbl h947_st ((A0.setP 1 2).setS 0 2) d953 = true := rfl
private def d949_l2 : List DesubTree := d953 :: d949_l3
private theorem d949_l2_ok : checkDesubChildren certSigmaS10Tbl h947_st (A0.setP 1 2) 0 T 2 d949_l2 = true := checkDesubChildren_cons_of d953_ok d949_l3_ok
private def d954 : DesubTree := (DG 0 1)
private theorem d954_ok : checkDesubTree certSigmaS10Tbl h947_st ((A0.setP 1 2).setS 0 1) d954 = true := rfl
private def d949_l1 : List DesubTree := d954 :: d949_l2
private theorem d949_l1_ok : checkDesubChildren certSigmaS10Tbl h947_st (A0.setP 1 2) 0 T 1 d949_l1 = true := checkDesubChildren_cons_of d954_ok d949_l2_ok
private def d955 : DesubTree := (DG 0 1)
private theorem d955_ok : checkDesubTree certSigmaS10Tbl h947_st ((A0.setP 1 2).setS 0 0) d955 = true := rfl
private def d949_l0 : List DesubTree := d955 :: d949_l1
private theorem d949_l0_ok : checkDesubChildren certSigmaS10Tbl h947_st (A0.setP 1 2) 0 T 0 d949_l0 = true := checkDesubChildren_cons_of d955_ok d949_l1_ok
private def d949 : DesubTree := BS 0 d949_l0
private theorem d949_ok : checkDesubTree certSigmaS10Tbl h947_st (A0.setP 1 2) d949 = true := checkDesubTree_branchS_of rfl d949_l0_ok
private def d948_l2 : List DesubTree := d949 :: d948_tl
private theorem d948_l2_ok : checkDesubChildren certSigmaS10Tbl h947_st A0 1 F 2 d948_l2 = true := checkDesubChildren_cons_of d949_ok d948_tl_ok
private def d956 : DesubTree := (DR 8)
private theorem d956_ok : checkDesubTree certSigmaS10Tbl h947_st (A0.setP 1 1) d956 = true := rfl
private def d948_l1 : List DesubTree := d956 :: d948_l2
private theorem d948_l1_ok : checkDesubChildren certSigmaS10Tbl h947_st A0 1 F 1 d948_l1 = true := checkDesubChildren_cons_of d956_ok d948_l2_ok
private def d957 : DesubTree := (DR 8)
private theorem d957_ok : checkDesubTree certSigmaS10Tbl h947_st (A0.setP 1 0) d957 = true := rfl
private def d948_l0 : List DesubTree := d957 :: d948_l1
private theorem d948_l0_ok : checkDesubChildren certSigmaS10Tbl h947_st A0 1 F 0 d948_l0 = true := checkDesubChildren_cons_of d957_ok d948_l1_ok
private def d948 : DesubTree := BP 1 d948_l0
private theorem d948_ok : checkDesubTree certSigmaS10Tbl h947_st A0 d948 = true := checkDesubTree_branchP_of rfl d948_l0_ok
private def h947 : HereWit := HD d948
private theorem h947_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T,F,T,T,F] h947 = true := checkHereWit_deadDesub_of (st' := h947_st) rfl d948_ok
private def t946 : ShortTree := SL h947
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,T,F] t946 = true := checkShortTree_leaf_of rfl h947_ok
private def t958 : ShortTree := PF
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,T,T] t958 = true := rfl
private def t944 : ShortTree := SN (some h945) t946 t958
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,T] t944 = true := checkShortTree_node_of h945_ok t946_ok t958_ok
private def t929 : ShortTree := SN (some h930) t943 t944
private theorem t929_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T] t929 = true := checkShortTree_node_of h930_ok t943_ok t944_ok
private def t926 : ShortTree := SN (some h927) t928 t929
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,F] t926 = true := checkShortTree_node_of h927_ok t928_ok t929_ok
private def h960 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h960_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T,T] h960 = true := rfl
private def h962 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h962_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T,T,F] h962 = true := rfl
private def h964_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F])] 7)
private def d965_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d965_tl_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 7 d965_tl = true := rfl
private def d966_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d966_tl_ok : checkDesubChildren certSigmaS10Tbl h964_st (A0.setS 1 6) 0 F 4 d966_tl = true := rfl
private def d967 : DesubTree := (DG 0 0)
private theorem d967_ok : checkDesubTree certSigmaS10Tbl h964_st ((A0.setS 1 6).setP 0 3) d967 = true := rfl
private def d966_l3 : List DesubTree := d967 :: d966_tl
private theorem d966_l3_ok : checkDesubChildren certSigmaS10Tbl h964_st (A0.setS 1 6) 0 F 3 d966_l3 = true := checkDesubChildren_cons_of d967_ok d966_tl_ok
private def d968 : DesubTree := (DG 0 0)
private theorem d968_ok : checkDesubTree certSigmaS10Tbl h964_st ((A0.setS 1 6).setP 0 2) d968 = true := rfl
private def d966_l2 : List DesubTree := d968 :: d966_l3
private theorem d966_l2_ok : checkDesubChildren certSigmaS10Tbl h964_st (A0.setS 1 6) 0 F 2 d966_l2 = true := checkDesubChildren_cons_of d968_ok d966_l3_ok
private def d969 : DesubTree := (DG 0 0)
private theorem d969_ok : checkDesubTree certSigmaS10Tbl h964_st ((A0.setS 1 6).setP 0 1) d969 = true := rfl
private def d966_l1 : List DesubTree := d969 :: d966_l2
private theorem d966_l1_ok : checkDesubChildren certSigmaS10Tbl h964_st (A0.setS 1 6) 0 F 1 d966_l1 = true := checkDesubChildren_cons_of d969_ok d966_l2_ok
private def d970 : DesubTree := (DG 0 0)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl h964_st ((A0.setS 1 6).setP 0 0) d970 = true := rfl
private def d966_l0 : List DesubTree := d970 :: d966_l1
private theorem d966_l0_ok : checkDesubChildren certSigmaS10Tbl h964_st (A0.setS 1 6) 0 F 0 d966_l0 = true := checkDesubChildren_cons_of d970_ok d966_l1_ok
private def d966 : DesubTree := BP 0 d966_l0
private theorem d966_ok : checkDesubTree certSigmaS10Tbl h964_st (A0.setS 1 6) d966 = true := checkDesubTree_branchP_of rfl d966_l0_ok
private def d965_l6 : List DesubTree := d966 :: d965_tl
private theorem d965_l6_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 6 d965_l6 = true := checkDesubChildren_cons_of d966_ok d965_tl_ok
private def d971 : DesubTree := (DL 8)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl h964_st (A0.setS 1 5) d971 = true := rfl
private def d965_l5 : List DesubTree := d971 :: d965_l6
private theorem d965_l5_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 5 d965_l5 = true := checkDesubChildren_cons_of d971_ok d965_l6_ok
private def d972 : DesubTree := (DL 8)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl h964_st (A0.setS 1 4) d972 = true := rfl
private def d965_l4 : List DesubTree := d972 :: d965_l5
private theorem d965_l4_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 4 d965_l4 = true := checkDesubChildren_cons_of d972_ok d965_l5_ok
private def d973 : DesubTree := (DL 8)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl h964_st (A0.setS 1 3) d973 = true := rfl
private def d965_l3 : List DesubTree := d973 :: d965_l4
private theorem d965_l3_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 3 d965_l3 = true := checkDesubChildren_cons_of d973_ok d965_l4_ok
private def d974 : DesubTree := (DL 8)
private theorem d974_ok : checkDesubTree certSigmaS10Tbl h964_st (A0.setS 1 2) d974 = true := rfl
private def d965_l2 : List DesubTree := d974 :: d965_l3
private theorem d965_l2_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 2 d965_l2 = true := checkDesubChildren_cons_of d974_ok d965_l3_ok
private def d975 : DesubTree := (DL 8)
private theorem d975_ok : checkDesubTree certSigmaS10Tbl h964_st (A0.setS 1 1) d975 = true := rfl
private def d965_l1 : List DesubTree := d975 :: d965_l2
private theorem d965_l1_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 1 d965_l1 = true := checkDesubChildren_cons_of d975_ok d965_l2_ok
private def d976 : DesubTree := (DL 8)
private theorem d976_ok : checkDesubTree certSigmaS10Tbl h964_st (A0.setS 1 0) d976 = true := rfl
private def d965_l0 : List DesubTree := d976 :: d965_l1
private theorem d965_l0_ok : checkDesubChildren certSigmaS10Tbl h964_st A0 1 T 0 d965_l0 = true := checkDesubChildren_cons_of d976_ok d965_l1_ok
private def d965 : DesubTree := BS 1 d965_l0
private theorem d965_ok : checkDesubTree certSigmaS10Tbl h964_st A0 d965 = true := checkDesubTree_branchS_of rfl d965_l0_ok
private def h964 : HereWit := HD d965
private theorem h964_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,F,T,T,F,F] h964 = true := checkHereWit_deadDesub_of (st' := h964_st) rfl d965_ok
private def t977 : ShortTree := PF
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,F,F] t977 = true := rfl
private def t978 : ShortTree := (SL (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t978_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,F,T] t978 = true := rfl
private def t963 : ShortTree := SN (some h964) t977 t978
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,F] t963 = true := checkShortTree_node_of h964_ok t977_ok t978_ok
private def t979 : ShortTree := PF
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,T] t979 = true := rfl
private def t961 : ShortTree := SN (some h962) t963 t979
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F] t961 = true := checkShortTree_node_of h962_ok t963_ok t979_ok
private def t980 : ShortTree := PF
private theorem t980_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,T] t980 = true := rfl
private def t959 : ShortTree := SN (some h960) t961 t980
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T,T] t959 = true := checkShortTree_node_of h960_ok t961_ok t980_ok
private def t914 : ShortTree := SN (some h915) t926 t959
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F,T] t914 = true := checkShortTree_node_of h915_ok t926_ok t959_ok
private def t911 : ShortTree := SN (some h912) t913 t914
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,F] t911 = true := checkShortTree_node_of h912_ok t913_ok t914_ok
private def h982_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T]] [] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T])] 7)
private def d983_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d983_tl_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 7 d983_tl = true := rfl
private def d984_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d984_tl_ok : checkDesubChildren certSigmaS10Tbl h982_st (A0.setS 1 6) 0 F 4 d984_tl = true := rfl
private def d985 : DesubTree := (DG 0 0)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl h982_st ((A0.setS 1 6).setP 0 3) d985 = true := rfl
private def d984_l3 : List DesubTree := d985 :: d984_tl
private theorem d984_l3_ok : checkDesubChildren certSigmaS10Tbl h982_st (A0.setS 1 6) 0 F 3 d984_l3 = true := checkDesubChildren_cons_of d985_ok d984_tl_ok
private def d986 : DesubTree := (DG 0 0)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl h982_st ((A0.setS 1 6).setP 0 2) d986 = true := rfl
private def d984_l2 : List DesubTree := d986 :: d984_l3
private theorem d984_l2_ok : checkDesubChildren certSigmaS10Tbl h982_st (A0.setS 1 6) 0 F 2 d984_l2 = true := checkDesubChildren_cons_of d986_ok d984_l3_ok
private def d987 : DesubTree := (DG 0 0)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl h982_st ((A0.setS 1 6).setP 0 1) d987 = true := rfl
private def d984_l1 : List DesubTree := d987 :: d984_l2
private theorem d984_l1_ok : checkDesubChildren certSigmaS10Tbl h982_st (A0.setS 1 6) 0 F 1 d984_l1 = true := checkDesubChildren_cons_of d987_ok d984_l2_ok
private def d988 : DesubTree := (DG 0 0)
private theorem d988_ok : checkDesubTree certSigmaS10Tbl h982_st ((A0.setS 1 6).setP 0 0) d988 = true := rfl
private def d984_l0 : List DesubTree := d988 :: d984_l1
private theorem d984_l0_ok : checkDesubChildren certSigmaS10Tbl h982_st (A0.setS 1 6) 0 F 0 d984_l0 = true := checkDesubChildren_cons_of d988_ok d984_l1_ok
private def d984 : DesubTree := BP 0 d984_l0
private theorem d984_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 1 6) d984 = true := checkDesubTree_branchP_of rfl d984_l0_ok
private def d983_l6 : List DesubTree := d984 :: d983_tl
private theorem d983_l6_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 6 d983_l6 = true := checkDesubChildren_cons_of d984_ok d983_tl_ok
private def d989 : DesubTree := (DL 8)
private theorem d989_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 1 5) d989 = true := rfl
private def d983_l5 : List DesubTree := d989 :: d983_l6
private theorem d983_l5_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 5 d983_l5 = true := checkDesubChildren_cons_of d989_ok d983_l6_ok
private def d990 : DesubTree := (DL 8)
private theorem d990_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 1 4) d990 = true := rfl
private def d983_l4 : List DesubTree := d990 :: d983_l5
private theorem d983_l4_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 4 d983_l4 = true := checkDesubChildren_cons_of d990_ok d983_l5_ok
private def d991 : DesubTree := (DL 8)
private theorem d991_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 1 3) d991 = true := rfl
private def d983_l3 : List DesubTree := d991 :: d983_l4
private theorem d983_l3_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 3 d983_l3 = true := checkDesubChildren_cons_of d991_ok d983_l4_ok
private def d992 : DesubTree := (DL 8)
private theorem d992_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 1 2) d992 = true := rfl
private def d983_l2 : List DesubTree := d992 :: d983_l3
private theorem d983_l2_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 2 d983_l2 = true := checkDesubChildren_cons_of d992_ok d983_l3_ok
private def d993 : DesubTree := (DL 8)
private theorem d993_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 1 1) d993 = true := rfl
private def d983_l1 : List DesubTree := d993 :: d983_l2
private theorem d983_l1_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 1 d983_l1 = true := checkDesubChildren_cons_of d993_ok d983_l2_ok
private def d994 : DesubTree := (DL 8)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 1 0) d994 = true := rfl
private def d983_l0 : List DesubTree := d994 :: d983_l1
private theorem d983_l0_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 1 T 0 d983_l0 = true := checkDesubChildren_cons_of d994_ok d983_l1_ok
private def d983 : DesubTree := BS 1 d983_l0
private theorem d983_ok : checkDesubTree certSigmaS10Tbl h982_st A0 d983 = true := checkDesubTree_branchS_of rfl d983_l0_ok
private def h982 : HereWit := HD d983
private theorem h982_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,T] h982 = true := checkHereWit_deadDesub_of (st' := h982_st) rfl d983_ok
private def t995 : ShortTree := PF
private theorem t995_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,F] t995 = true := rfl
private def h997 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h997_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,T,T] h997 = true := rfl
private def h999 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h999_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,T,T,F] h999 = true := rfl
private def h1001 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))
private theorem h1001_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,T,T,F,F] h1001 = true := rfl
private def t1002 : ShortTree := PF
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,F] t1002 = true := rfl
private def h1004 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8)]))
private theorem h1004_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,F,T,T,F,F,T] h1004 = true := rfl
private def t1005 : ShortTree := PF
private theorem t1005_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,T,F] t1005 = true := rfl
private def t1006 : ShortTree := (SL (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,T,T] t1006 = true := rfl
private def t1003 : ShortTree := SN (some h1004) t1005 t1006
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,T] t1003 = true := checkShortTree_node_of h1004_ok t1005_ok t1006_ok
private def t1000 : ShortTree := SN (some h1001) t1002 t1003
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F] t1000 = true := checkShortTree_node_of h1001_ok t1002_ok t1003_ok
private def t1007 : ShortTree := PF
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,T] t1007 = true := rfl
private def t998 : ShortTree := SN (some h999) t1000 t1007
private theorem t998_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,F] t998 = true := checkShortTree_node_of h999_ok t1000_ok t1007_ok
private def t1008 : ShortTree := PF
private theorem t1008_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T,T] t1008 = true := rfl
private def t996 : ShortTree := SN (some h997) t998 t1008
private theorem t996_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T,T] t996 = true := checkShortTree_node_of h997_ok t998_ok t1008_ok
private def t981 : ShortTree := SN (some h982) t995 t996
private theorem t981_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F,T] t981 = true := checkShortTree_node_of h982_ok t995_ok t996_ok
private def t909 : ShortTree := SN (some h910) t911 t981
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,F] t909 = true := checkShortTree_node_of h910_ok t911_ok t981_ok
private def h1010 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1010_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,T] h1010 = true := rfl
private def h1012 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1012_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,T,F] h1012 = true := rfl
private def h1014_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 7)
private def d1015_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d1015_tl_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 7 d1015_tl = true := rfl
private def d1016_tl : List DesubTree := [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1016_tl_ok : checkDesubChildren certSigmaS10Tbl h1014_st (A0.setS 1 6) 0 F 4 d1016_tl = true := rfl
private def d1017 : DesubTree := (DG 0 0)
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl h1014_st ((A0.setS 1 6).setP 0 3) d1017 = true := rfl
private def d1016_l3 : List DesubTree := d1017 :: d1016_tl
private theorem d1016_l3_ok : checkDesubChildren certSigmaS10Tbl h1014_st (A0.setS 1 6) 0 F 3 d1016_l3 = true := checkDesubChildren_cons_of d1017_ok d1016_tl_ok
private def d1018 : DesubTree := (DG 0 0)
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl h1014_st ((A0.setS 1 6).setP 0 2) d1018 = true := rfl
private def d1016_l2 : List DesubTree := d1018 :: d1016_l3
private theorem d1016_l2_ok : checkDesubChildren certSigmaS10Tbl h1014_st (A0.setS 1 6) 0 F 2 d1016_l2 = true := checkDesubChildren_cons_of d1018_ok d1016_l3_ok
private def d1019 : DesubTree := (DG 0 0)
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl h1014_st ((A0.setS 1 6).setP 0 1) d1019 = true := rfl
private def d1016_l1 : List DesubTree := d1019 :: d1016_l2
private theorem d1016_l1_ok : checkDesubChildren certSigmaS10Tbl h1014_st (A0.setS 1 6) 0 F 1 d1016_l1 = true := checkDesubChildren_cons_of d1019_ok d1016_l2_ok
private def d1020 : DesubTree := (DG 0 0)
private theorem d1020_ok : checkDesubTree certSigmaS10Tbl h1014_st ((A0.setS 1 6).setP 0 0) d1020 = true := rfl
private def d1016_l0 : List DesubTree := d1020 :: d1016_l1
private theorem d1016_l0_ok : checkDesubChildren certSigmaS10Tbl h1014_st (A0.setS 1 6) 0 F 0 d1016_l0 = true := checkDesubChildren_cons_of d1020_ok d1016_l1_ok
private def d1016 : DesubTree := BP 0 d1016_l0
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl h1014_st (A0.setS 1 6) d1016 = true := checkDesubTree_branchP_of rfl d1016_l0_ok
private def d1015_l6 : List DesubTree := d1016 :: d1015_tl
private theorem d1015_l6_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 6 d1015_l6 = true := checkDesubChildren_cons_of d1016_ok d1015_tl_ok
private def d1021 : DesubTree := (DL 8)
private theorem d1021_ok : checkDesubTree certSigmaS10Tbl h1014_st (A0.setS 1 5) d1021 = true := rfl
private def d1015_l5 : List DesubTree := d1021 :: d1015_l6
private theorem d1015_l5_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 5 d1015_l5 = true := checkDesubChildren_cons_of d1021_ok d1015_l6_ok
private def d1022 : DesubTree := (DL 8)
private theorem d1022_ok : checkDesubTree certSigmaS10Tbl h1014_st (A0.setS 1 4) d1022 = true := rfl
private def d1015_l4 : List DesubTree := d1022 :: d1015_l5
private theorem d1015_l4_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 4 d1015_l4 = true := checkDesubChildren_cons_of d1022_ok d1015_l5_ok
private def d1023 : DesubTree := (DL 8)
private theorem d1023_ok : checkDesubTree certSigmaS10Tbl h1014_st (A0.setS 1 3) d1023 = true := rfl
private def d1015_l3 : List DesubTree := d1023 :: d1015_l4
private theorem d1015_l3_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 3 d1015_l3 = true := checkDesubChildren_cons_of d1023_ok d1015_l4_ok
private def d1024 : DesubTree := (DL 8)
private theorem d1024_ok : checkDesubTree certSigmaS10Tbl h1014_st (A0.setS 1 2) d1024 = true := rfl
private def d1015_l2 : List DesubTree := d1024 :: d1015_l3
private theorem d1015_l2_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 2 d1015_l2 = true := checkDesubChildren_cons_of d1024_ok d1015_l3_ok
private def d1025 : DesubTree := (DL 8)
private theorem d1025_ok : checkDesubTree certSigmaS10Tbl h1014_st (A0.setS 1 1) d1025 = true := rfl
private def d1015_l1 : List DesubTree := d1025 :: d1015_l2
private theorem d1015_l1_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 1 d1015_l1 = true := checkDesubChildren_cons_of d1025_ok d1015_l2_ok
private def d1026 : DesubTree := (DL 8)
private theorem d1026_ok : checkDesubTree certSigmaS10Tbl h1014_st (A0.setS 1 0) d1026 = true := rfl
private def d1015_l0 : List DesubTree := d1026 :: d1015_l1
private theorem d1015_l0_ok : checkDesubChildren certSigmaS10Tbl h1014_st A0 1 T 0 d1015_l0 = true := checkDesubChildren_cons_of d1026_ok d1015_l1_ok
private def d1015 : DesubTree := BS 1 d1015_l0
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl h1014_st A0 d1015 = true := checkDesubTree_branchS_of rfl d1015_l0_ok
private def h1014 : HereWit := HD d1015
private theorem h1014_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,T,F,F] h1014 = true := checkHereWit_deadDesub_of (st' := h1014_st) rfl d1015_ok
private def t1027 : ShortTree := PF
private theorem t1027_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,F] t1027 = true := rfl
private def h1029 : HereWit := (HD (BS 1 [(BP 0 [(BS 2 [(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1029_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,T,F,F,T] h1029 = true := rfl
private def h1031 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h1031_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,T,F,F,T,F] h1031 = true := rfl
private def h1033 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h1033_ok : checkHereWit certSigmaS10Tbl st_503 3 [T,T,F,F,T,T,F,F,T,F,F] h1033 = true := rfl
private def t1034 : ShortTree := PF
private theorem t1034_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,F,F] t1034 = true := rfl
private def t1035 : ShortTree := (SL (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)])))
private theorem t1035_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,F,T] t1035 = true := rfl
private def t1032 : ShortTree := SN (some h1033) t1034 t1035
private theorem t1032_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,F] t1032 = true := checkShortTree_node_of h1033_ok t1034_ok t1035_ok
private def t1036 : ShortTree := PF
private theorem t1036_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,T] t1036 = true := rfl
private def t1030 : ShortTree := SN (some h1031) t1032 t1036
private theorem t1030_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F] t1030 = true := checkShortTree_node_of h1031_ok t1032_ok t1036_ok
private def t1037 : ShortTree := PF
private theorem t1037_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,T] t1037 = true := rfl
private def t1028 : ShortTree := SN (some h1029) t1030 t1037
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F,T] t1028 = true := checkShortTree_node_of h1029_ok t1030_ok t1037_ok
private def t1013 : ShortTree := SN (some h1014) t1027 t1028
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,F] t1013 = true := checkShortTree_node_of h1014_ok t1027_ok t1028_ok
private def t1038 : ShortTree := PF
private theorem t1038_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F,T] t1038 = true := rfl
private def t1011 : ShortTree := SN (some h1012) t1013 t1038
private theorem t1011_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,F] t1011 = true := checkShortTree_node_of h1012_ok t1013_ok t1038_ok
private def t1039 : ShortTree := PF
private theorem t1039_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T,T] t1039 = true := rfl
private def t1009 : ShortTree := SN (some h1010) t1011 t1039
private theorem t1009_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T,T] t1009 = true := checkShortTree_node_of h1010_ok t1011_ok t1039_ok
private def t897 : ShortTree := SN (some h898) t909 t1009
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F,T] t897 = true := checkShortTree_node_of h898_ok t909_ok t1009_ok
private def t884 : ShortTree := SN (some h885) t896 t897
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,F] t884 = true := checkShortTree_node_of h885_ok t896_ok t897_ok
private def t1040 : ShortTree := PF
private theorem t1040_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F,T] t1040 = true := rfl
private def t872 : ShortTree := SN (some h873) t884 t1040
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,F] t872 = true := checkShortTree_node_of h873_ok t884_ok t1040_ok
private def t1041 : ShortTree := PF
private theorem t1041_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T,T] t1041 = true := rfl
private def t868 : ShortTree := SN (some h869) t872 t1041
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T,T] t868 = true := checkShortTree_node_of h869_ok t872_ok t1041_ok
private def t544 : ShortTree := SN (some h545) t546 t868
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_503 3 T [T] t544 = true := checkShortTree_node_of h545_ok t546_ok t868_ok
private def t0 : ShortTree := SN none t1 t544
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_503 3 T [] t0 = true := checkShortTree_node_of rfl t1_ok t544_ok
private theorem st_503_ok : ∃ st mv, certSigmaS10Tbl.get 503 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_503) (mv := MF 3 T (LS (SW 573 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS10P7_ok :
    ∀ i, 503 ≤ i → i < 504 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 503 = i) ▸ st_503_ok

end SigmaS10P7

end XYXAvoid
