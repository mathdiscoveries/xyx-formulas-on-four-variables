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
# Pure-Kernel `W_sigma` Verification Part 30 for `S10` (states 2663..2726)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P30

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

private def st_2663 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 7)
private def h2 : HereWit := (HS (SW 3726 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F] h2 = true := rfl
private def h4 : HereWit := (DF 2)
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F] t5 = true := rfl
private def h7 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F] h7 = true := rfl
private def h9 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3)]))
private theorem h9_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,F] h9 = true := rfl
private def h11 : HereWit := (DF 2)
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,F] h11 = true := rfl
private def t12 : ShortTree := PF
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,F] t12 = true := rfl
private def h14 : HereWit := (DF 2)
private theorem h14_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,F] h14 = true := rfl
private def t15 : ShortTree := PF
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,F] t15 = true := rfl
private def h17_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [2] [] [T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T])] 7)
private def d18_tl : List DesubTree := [(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 F 2 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 1) 0 T 6 d19_tl = true := rfl
private def d20 : DesubTree := (DG 0 1)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 1).setS 0 5) d20 = true := rfl
private def d19_l5 : List DesubTree := d20 :: d19_tl
private theorem d19_l5_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 1) 0 T 5 d19_l5 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DG 0 1)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 1).setS 0 4) d21 = true := rfl
private def d19_l4 : List DesubTree := d21 :: d19_l5
private theorem d19_l4_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 1) 0 T 4 d19_l4 = true := checkDesubChildren_cons_of d21_ok d19_l5_ok
private def d22 : DesubTree := (DG 0 1)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 1).setS 0 3) d22 = true := rfl
private def d19_l3 : List DesubTree := d22 :: d19_l4
private theorem d19_l3_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 1) 0 T 3 d19_l3 = true := checkDesubChildren_cons_of d22_ok d19_l4_ok
private def d23 : DesubTree := (DG 0 1)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 1).setS 0 2) d23 = true := rfl
private def d19_l2 : List DesubTree := d23 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 1) 0 T 2 d19_l2 = true := checkDesubChildren_cons_of d23_ok d19_l3_ok
private def d24 : DesubTree := (DG 0 1)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 1).setS 0 1) d24 = true := rfl
private def d19_l1 : List DesubTree := d24 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 1) 0 T 1 d19_l1 = true := checkDesubChildren_cons_of d24_ok d19_l2_ok
private def d25 : DesubTree := (DG 0 1)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 1).setS 0 0) d25 = true := rfl
private def d19_l0 : List DesubTree := d25 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 1) 0 T 0 d19_l0 = true := checkDesubChildren_cons_of d25_ok d19_l1_ok
private def d19 : DesubTree := BS 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setP 1 1) d19 = true := checkDesubTree_branchS_of rfl d19_l0_ok
private def d18_l1 : List DesubTree := d19 :: d18_tl
private theorem d18_l1_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 F 1 d18_l1 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d26 : DesubTree := (DR 8)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setP 1 0) d26 = true := rfl
private def d18_l0 : List DesubTree := d26 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 F 0 d18_l0 = true := checkDesubChildren_cons_of d26_ok d18_l1_ok
private def d18 : DesubTree := BP 1 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl h17_st A0 d18 = true := checkDesubTree_branchP_of rfl d18_l0_ok
private def h17 : HereWit := HD d18
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F,F] h17 = true := checkHereWit_deadDesub_of (st' := h17_st) rfl d18_ok
private def h28_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T])] 7)
private def d29_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d29_tl_ok : checkDesubChildren certSigmaS10Tbl h28_st A0 1 F 1 d29_tl = true := rfl
private def d30_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d30_tl_ok : checkDesubChildren certSigmaS10Tbl h28_st (A0.setP 1 0) 0 T 4 d30_tl = true := rfl
private def d31 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h28_st ((A0.setP 1 0).setS 0 3) d31 = true := rfl
private def d30_l3 : List DesubTree := d31 :: d30_tl
private theorem d30_l3_ok : checkDesubChildren certSigmaS10Tbl h28_st (A0.setP 1 0) 0 T 3 d30_l3 = true := checkDesubChildren_cons_of d31_ok d30_tl_ok
private def d32 : DesubTree := (DG 0 1)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl h28_st ((A0.setP 1 0).setS 0 2) d32 = true := rfl
private def d30_l2 : List DesubTree := d32 :: d30_l3
private theorem d30_l2_ok : checkDesubChildren certSigmaS10Tbl h28_st (A0.setP 1 0) 0 T 2 d30_l2 = true := checkDesubChildren_cons_of d32_ok d30_l3_ok
private def d33 : DesubTree := (DG 0 1)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl h28_st ((A0.setP 1 0).setS 0 1) d33 = true := rfl
private def d30_l1 : List DesubTree := d33 :: d30_l2
private theorem d30_l1_ok : checkDesubChildren certSigmaS10Tbl h28_st (A0.setP 1 0) 0 T 1 d30_l1 = true := checkDesubChildren_cons_of d33_ok d30_l2_ok
private def d34 : DesubTree := (DG 0 1)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl h28_st ((A0.setP 1 0).setS 0 0) d34 = true := rfl
private def d30_l0 : List DesubTree := d34 :: d30_l1
private theorem d30_l0_ok : checkDesubChildren certSigmaS10Tbl h28_st (A0.setP 1 0) 0 T 0 d30_l0 = true := checkDesubChildren_cons_of d34_ok d30_l1_ok
private def d30 : DesubTree := BS 0 d30_l0
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h28_st (A0.setP 1 0) d30 = true := checkDesubTree_branchS_of rfl d30_l0_ok
private def d29_l0 : List DesubTree := d30 :: d29_tl
private theorem d29_l0_ok : checkDesubChildren certSigmaS10Tbl h28_st A0 1 F 0 d29_l0 = true := checkDesubChildren_cons_of d30_ok d29_tl_ok
private def d29 : DesubTree := BP 1 d29_l0
private theorem d29_ok : checkDesubTree certSigmaS10Tbl h28_st A0 d29 = true := checkDesubTree_branchP_of rfl d29_l0_ok
private def h28 : HereWit := HD d29
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F,T,F,F] h28 = true := checkHereWit_deadDesub_of (st' := h28_st) rfl d29_ok
private def h36 : HereWit := (DF 2)
private theorem h36_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,T,F,F,T,F,F] h36 = true := rfl
private def t37 : ShortTree := PF
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,T,F,F,T,F,F] t37 = true := rfl
private def h39 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,T,F,F,T,F,F] h39 = true := rfl
private def t40 : ShortTree := (SN (some (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))) (SL (DF 2)) PF)
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,T,F,F,T,F,F] t40 = true := rfl
private def h42 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]))
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,T,F,F,T,F,F] h42 = true := rfl
private def t43 : ShortTree := (SL (DF 2))
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,T,F,F,T,F,F] t43 = true := rfl
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,T,F,F,T,F,F] t44 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,T,F,F,T,F,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,T,F,F,T,F,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t35 : ShortTree := SN (some h36) t37 t38
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F,T,F,F] t35 = true := checkShortTree_node_of h36_ok t37_ok t38_ok
private def t45 : ShortTree := PF
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F,T,F,F] t45 = true := rfl
private def t27 : ShortTree := SN (some h28) t35 t45
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F,F] t27 = true := checkShortTree_node_of h28_ok t35_ok t45_ok
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F,F] t46 = true := rfl
private def t16 : ShortTree := SN (some h17) t27 t46
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,F] t16 = true := checkShortTree_node_of h17_ok t27_ok t46_ok
private def t13 : ShortTree := SN (some h14) t15 t16
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,F] t13 = true := checkShortTree_node_of h14_ok t15_ok t16_ok
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,F] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,F] t47 = true := rfl
private def t8 : ShortTree := SN (some h9) t10 t47
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F] t8 = true := checkShortTree_node_of h9_ok t10_ok t47_ok
private def h49_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T]] [] [F]),(SF [1] [] [T,T,F,F,T] [F,T,T,F,F,T]),(SF [2] [] [T,T,F,F,T] [F,T,T,F,F,T])] 7)
private def d50_tl : List DesubTree := [(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d50_tl_ok : checkDesubChildren certSigmaS10Tbl h49_st A0 1 F 2 d50_tl = true := rfl
private def d51_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d51_tl_ok : checkDesubChildren certSigmaS10Tbl h49_st (A0.setP 1 1) 0 T 6 d51_tl = true := rfl
private def d52 : DesubTree := (DG 0 1)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl h49_st ((A0.setP 1 1).setS 0 5) d52 = true := rfl
private def d51_l5 : List DesubTree := d52 :: d51_tl
private theorem d51_l5_ok : checkDesubChildren certSigmaS10Tbl h49_st (A0.setP 1 1) 0 T 5 d51_l5 = true := checkDesubChildren_cons_of d52_ok d51_tl_ok
private def d53 : DesubTree := (DG 0 1)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl h49_st ((A0.setP 1 1).setS 0 4) d53 = true := rfl
private def d51_l4 : List DesubTree := d53 :: d51_l5
private theorem d51_l4_ok : checkDesubChildren certSigmaS10Tbl h49_st (A0.setP 1 1) 0 T 4 d51_l4 = true := checkDesubChildren_cons_of d53_ok d51_l5_ok
private def d54 : DesubTree := (DG 0 1)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl h49_st ((A0.setP 1 1).setS 0 3) d54 = true := rfl
private def d51_l3 : List DesubTree := d54 :: d51_l4
private theorem d51_l3_ok : checkDesubChildren certSigmaS10Tbl h49_st (A0.setP 1 1) 0 T 3 d51_l3 = true := checkDesubChildren_cons_of d54_ok d51_l4_ok
private def d55 : DesubTree := (DG 0 1)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl h49_st ((A0.setP 1 1).setS 0 2) d55 = true := rfl
private def d51_l2 : List DesubTree := d55 :: d51_l3
private theorem d51_l2_ok : checkDesubChildren certSigmaS10Tbl h49_st (A0.setP 1 1) 0 T 2 d51_l2 = true := checkDesubChildren_cons_of d55_ok d51_l3_ok
private def d56 : DesubTree := (DG 0 1)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl h49_st ((A0.setP 1 1).setS 0 1) d56 = true := rfl
private def d51_l1 : List DesubTree := d56 :: d51_l2
private theorem d51_l1_ok : checkDesubChildren certSigmaS10Tbl h49_st (A0.setP 1 1) 0 T 1 d51_l1 = true := checkDesubChildren_cons_of d56_ok d51_l2_ok
private def d57 : DesubTree := (DG 0 1)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl h49_st ((A0.setP 1 1).setS 0 0) d57 = true := rfl
private def d51_l0 : List DesubTree := d57 :: d51_l1
private theorem d51_l0_ok : checkDesubChildren certSigmaS10Tbl h49_st (A0.setP 1 1) 0 T 0 d51_l0 = true := checkDesubChildren_cons_of d57_ok d51_l1_ok
private def d51 : DesubTree := BS 0 d51_l0
private theorem d51_ok : checkDesubTree certSigmaS10Tbl h49_st (A0.setP 1 1) d51 = true := checkDesubTree_branchS_of rfl d51_l0_ok
private def d50_l1 : List DesubTree := d51 :: d50_tl
private theorem d50_l1_ok : checkDesubChildren certSigmaS10Tbl h49_st A0 1 F 1 d50_l1 = true := checkDesubChildren_cons_of d51_ok d50_tl_ok
private def d58 : DesubTree := (DR 8)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl h49_st (A0.setP 1 0) d58 = true := rfl
private def d50_l0 : List DesubTree := d58 :: d50_l1
private theorem d50_l0_ok : checkDesubChildren certSigmaS10Tbl h49_st A0 1 F 0 d50_l0 = true := checkDesubChildren_cons_of d58_ok d50_l1_ok
private def d50 : DesubTree := BP 1 d50_l0
private theorem d50_ok : checkDesubTree certSigmaS10Tbl h49_st A0 d50 = true := checkDesubTree_branchP_of rfl d50_l0_ok
private def h49 : HereWit := HD d50
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F] h49 = true := checkHereWit_deadDesub_of (st' := h49_st) rfl d50_ok
private def h60_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F]),(SF [1] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T])] 7)
private def d61_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS10Tbl h60_st A0 1 F 1 d61_tl = true := rfl
private def d62_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl h60_st (A0.setP 1 0) 0 T 4 d62_tl = true := rfl
private def d63 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d63_ok : checkDesubTree certSigmaS10Tbl h60_st ((A0.setP 1 0).setS 0 3) d63 = true := rfl
private def d62_l3 : List DesubTree := d63 :: d62_tl
private theorem d62_l3_ok : checkDesubChildren certSigmaS10Tbl h60_st (A0.setP 1 0) 0 T 3 d62_l3 = true := checkDesubChildren_cons_of d63_ok d62_tl_ok
private def d64 : DesubTree := (DG 0 1)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl h60_st ((A0.setP 1 0).setS 0 2) d64 = true := rfl
private def d62_l2 : List DesubTree := d64 :: d62_l3
private theorem d62_l2_ok : checkDesubChildren certSigmaS10Tbl h60_st (A0.setP 1 0) 0 T 2 d62_l2 = true := checkDesubChildren_cons_of d64_ok d62_l3_ok
private def d65 : DesubTree := (DG 0 1)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl h60_st ((A0.setP 1 0).setS 0 1) d65 = true := rfl
private def d62_l1 : List DesubTree := d65 :: d62_l2
private theorem d62_l1_ok : checkDesubChildren certSigmaS10Tbl h60_st (A0.setP 1 0) 0 T 1 d62_l1 = true := checkDesubChildren_cons_of d65_ok d62_l2_ok
private def d66 : DesubTree := (DG 0 1)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl h60_st ((A0.setP 1 0).setS 0 0) d66 = true := rfl
private def d62_l0 : List DesubTree := d66 :: d62_l1
private theorem d62_l0_ok : checkDesubChildren certSigmaS10Tbl h60_st (A0.setP 1 0) 0 T 0 d62_l0 = true := checkDesubChildren_cons_of d66_ok d62_l1_ok
private def d62 : DesubTree := BS 0 d62_l0
private theorem d62_ok : checkDesubTree certSigmaS10Tbl h60_st (A0.setP 1 0) d62 = true := checkDesubTree_branchS_of rfl d62_l0_ok
private def d61_l0 : List DesubTree := d62 :: d61_tl
private theorem d61_l0_ok : checkDesubChildren certSigmaS10Tbl h60_st A0 1 F 0 d61_l0 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d61 : DesubTree := BP 1 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS10Tbl h60_st A0 d61 = true := checkDesubTree_branchP_of rfl d61_l0_ok
private def h60 : HereWit := HD d61
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F] h60 = true := checkHereWit_deadDesub_of (st' := h60_st) rfl d61_ok
private def h68 : HereWit := (DF 2)
private theorem h68_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,T,F,F] h68 = true := rfl
private def t69 : ShortTree := PF
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,T,F,F] t69 = true := rfl
private def h71 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h71_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,T,F,F] h71 = true := rfl
private def h73 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,F,T,T,F,F] h73 = true := rfl
private def h75 : HereWit := (DF 2)
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,F,T,T,F,F] h75 = true := rfl
private def t76 : ShortTree := PF
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,F,T,T,F,F] t76 = true := rfl
private def h78 : HereWit := (DF 2)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,F,T,T,F,F] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,F,T,T,F,F] t79 = true := rfl
private def h81 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h81_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F,F,T,T,F,F] h81 = true := rfl
private def t82 : ShortTree := (SL (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t82 = true := rfl
private def t83 : ShortTree := PF
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t83 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,F,T,T,F,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,F,T,T,F,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,F,T,T,F,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,F,T,T,F,F] t84 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t84
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,T,F,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t84_ok
private def h86 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,T,F,F] h86 = true := rfl
private def h88 : HereWit := (DF 2)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F,T,T,F,F] h88 = true := rfl
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F,T,T,F,F] t89 = true := rfl
private def h91 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,T,T,F,F,T,T,F,F] h91 = true := rfl
private def t92 : ShortTree := (SN (some (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))) (SL (DF 2)) PF)
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,T,T,F,F,T,T,F,F] t92 = true := rfl
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,T,T,F,F,T,T,F,F] t93 = true := rfl
private def t90 : ShortTree := SN (some h91) t92 t93
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F,T,T,F,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t93_ok
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,T,F,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,T,F,F] t94 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t94
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,T,F,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t94_ok
private def t70 : ShortTree := SN (some h71) t72 t85
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,T,F,F] t70 = true := checkShortTree_node_of h71_ok t72_ok t85_ok
private def t67 : ShortTree := SN (some h68) t69 t70
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F] t67 = true := checkShortTree_node_of h68_ok t69_ok t70_ok
private def h96_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T])] 7)
private def d97_tl : List DesubTree := [(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d97_tl_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 2 d97_tl = true := rfl
private def d98_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d98_tl_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 1) 0 T 6 d98_tl = true := rfl
private def d99 : DesubTree := (DG 0 1)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 1).setS 0 5) d99 = true := rfl
private def d98_l5 : List DesubTree := d99 :: d98_tl
private theorem d98_l5_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 1) 0 T 5 d98_l5 = true := checkDesubChildren_cons_of d99_ok d98_tl_ok
private def d100 : DesubTree := (DG 0 1)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 1).setS 0 4) d100 = true := rfl
private def d98_l4 : List DesubTree := d100 :: d98_l5
private theorem d98_l4_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 1) 0 T 4 d98_l4 = true := checkDesubChildren_cons_of d100_ok d98_l5_ok
private def d101 : DesubTree := (DG 0 1)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 1).setS 0 3) d101 = true := rfl
private def d98_l3 : List DesubTree := d101 :: d98_l4
private theorem d98_l3_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 1) 0 T 3 d98_l3 = true := checkDesubChildren_cons_of d101_ok d98_l4_ok
private def d102 : DesubTree := (DG 0 1)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 1).setS 0 2) d102 = true := rfl
private def d98_l2 : List DesubTree := d102 :: d98_l3
private theorem d98_l2_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 1) 0 T 2 d98_l2 = true := checkDesubChildren_cons_of d102_ok d98_l3_ok
private def d103 : DesubTree := (DG 0 1)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 1).setS 0 1) d103 = true := rfl
private def d98_l1 : List DesubTree := d103 :: d98_l2
private theorem d98_l1_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 1) 0 T 1 d98_l1 = true := checkDesubChildren_cons_of d103_ok d98_l2_ok
private def d104 : DesubTree := (DG 0 1)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 1).setS 0 0) d104 = true := rfl
private def d98_l0 : List DesubTree := d104 :: d98_l1
private theorem d98_l0_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 1) 0 T 0 d98_l0 = true := checkDesubChildren_cons_of d104_ok d98_l1_ok
private def d98 : DesubTree := BS 0 d98_l0
private theorem d98_ok : checkDesubTree certSigmaS10Tbl h96_st (A0.setP 1 1) d98 = true := checkDesubTree_branchS_of rfl d98_l0_ok
private def d97_l1 : List DesubTree := d98 :: d97_tl
private theorem d97_l1_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 1 d97_l1 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d105 : DesubTree := (DR 8)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl h96_st (A0.setP 1 0) d105 = true := rfl
private def d97_l0 : List DesubTree := d105 :: d97_l1
private theorem d97_l0_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 0 d97_l0 = true := checkDesubChildren_cons_of d105_ok d97_l1_ok
private def d97 : DesubTree := BP 1 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS10Tbl h96_st A0 d97 = true := checkDesubTree_branchP_of rfl d97_l0_ok
private def h96 : HereWit := HD d97
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,T,T,F,F] h96 = true := checkHereWit_deadDesub_of (st' := h96_st) rfl d97_ok
private def h107_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [2] [] [F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T])] 7)
private def d108_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d108_tl_ok : checkDesubChildren certSigmaS10Tbl h107_st A0 1 F 1 d108_tl = true := rfl
private def d109_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d109_tl_ok : checkDesubChildren certSigmaS10Tbl h107_st (A0.setP 1 0) 0 T 4 d109_tl = true := rfl
private def d110 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d110_ok : checkDesubTree certSigmaS10Tbl h107_st ((A0.setP 1 0).setS 0 3) d110 = true := rfl
private def d109_l3 : List DesubTree := d110 :: d109_tl
private theorem d109_l3_ok : checkDesubChildren certSigmaS10Tbl h107_st (A0.setP 1 0) 0 T 3 d109_l3 = true := checkDesubChildren_cons_of d110_ok d109_tl_ok
private def d111 : DesubTree := (DG 0 1)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl h107_st ((A0.setP 1 0).setS 0 2) d111 = true := rfl
private def d109_l2 : List DesubTree := d111 :: d109_l3
private theorem d109_l2_ok : checkDesubChildren certSigmaS10Tbl h107_st (A0.setP 1 0) 0 T 2 d109_l2 = true := checkDesubChildren_cons_of d111_ok d109_l3_ok
private def d112 : DesubTree := (DG 0 1)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl h107_st ((A0.setP 1 0).setS 0 1) d112 = true := rfl
private def d109_l1 : List DesubTree := d112 :: d109_l2
private theorem d109_l1_ok : checkDesubChildren certSigmaS10Tbl h107_st (A0.setP 1 0) 0 T 1 d109_l1 = true := checkDesubChildren_cons_of d112_ok d109_l2_ok
private def d113 : DesubTree := (DG 0 1)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl h107_st ((A0.setP 1 0).setS 0 0) d113 = true := rfl
private def d109_l0 : List DesubTree := d113 :: d109_l1
private theorem d109_l0_ok : checkDesubChildren certSigmaS10Tbl h107_st (A0.setP 1 0) 0 T 0 d109_l0 = true := checkDesubChildren_cons_of d113_ok d109_l1_ok
private def d109 : DesubTree := BS 0 d109_l0
private theorem d109_ok : checkDesubTree certSigmaS10Tbl h107_st (A0.setP 1 0) d109 = true := checkDesubTree_branchS_of rfl d109_l0_ok
private def d108_l0 : List DesubTree := d109 :: d108_tl
private theorem d108_l0_ok : checkDesubChildren certSigmaS10Tbl h107_st A0 1 F 0 d108_l0 = true := checkDesubChildren_cons_of d109_ok d108_tl_ok
private def d108 : DesubTree := BP 1 d108_l0
private theorem d108_ok : checkDesubTree certSigmaS10Tbl h107_st A0 d108 = true := checkDesubTree_branchP_of rfl d108_l0_ok
private def h107 : HereWit := HD d108
private theorem h107_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,T,T,F,F] h107 = true := checkHereWit_deadDesub_of (st' := h107_st) rfl d108_ok
private def h115 : HereWit := (DF 2)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,T,T,F,F] h115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,T,T,F,F] t116 = true := rfl
private def h118 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h118_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,T,T,F,F] h118 = true := rfl
private def h120 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3)]))
private theorem h120_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,F,T,F,T,T,F,F] h120 = true := rfl
private def t121 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,F,T,F,T,T,F,F] t121 = true := rfl
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,F,T,F,T,T,F,F] t122 = true := rfl
private def t119 : ShortTree := SN (some h120) t121 t122
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,T,T,F,F] t119 = true := checkShortTree_node_of h120_ok t121_ok t122_ok
private def h124 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8)]))
private theorem h124_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F,T,T,F,F] h124 = true := rfl
private def t125 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8)]))))
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F,T,T,F,F] t125 = true := rfl
private def t126 : ShortTree := PF
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F,T,T,F,F] t126 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,T,T,F,F] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t117 : ShortTree := SN (some h118) t119 t123
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,T,T,F,F] t117 = true := checkShortTree_node_of h118_ok t119_ok t123_ok
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,T,T,F,F] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t127 : ShortTree := PF
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,T,T,F,F] t127 = true := rfl
private def t106 : ShortTree := SN (some h107) t114 t127
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,T,T,F,F] t106 = true := checkShortTree_node_of h107_ok t114_ok t127_ok
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,T,T,F,F] t128 = true := rfl
private def t95 : ShortTree := SN (some h96) t106 t128
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F] t95 = true := checkShortTree_node_of h96_ok t106_ok t128_ok
private def t59 : ShortTree := SN (some h60) t67 t95
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F] t59 = true := checkShortTree_node_of h60_ok t67_ok t95_ok
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F] t129 = true := rfl
private def t48 : ShortTree := SN (some h49) t59 t129
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F] t48 = true := checkShortTree_node_of h49_ok t59_ok t129_ok
private def t6 : ShortTree := SN (some h7) t8 t48
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t48_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h131 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F] h131 = true := rfl
private def h133 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h133_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F] h133 = true := rfl
private def h135 : HereWit := (DF 2)
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F] h135 = true := rfl
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F] t136 = true := rfl
private def h138 : HereWit := (HS (SW 3342 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F] h138 = true := rfl
private def h140 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h140_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,F,T,F] h140 = true := rfl
private def h142 : HereWit := (DF 2)
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,F,T,F] h142 = true := rfl
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,F,T,F] t143 = true := rfl
private def h145 : HereWit := (DF 2)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,F,T,F] h145 = true := rfl
private def t146 : ShortTree := PF
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,F,T,F] t146 = true := rfl
private def h148 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h148_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F,F,T,F] h148 = true := rfl
private def h150 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F,T,F,F,T,F] h150 = true := rfl
private def t151 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 3343 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))))
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F,T,F,F,T,F] t151 = true := rfl
private def t152 : ShortTree := PF
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F,T,F,F,T,F] t152 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F,F,T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t153 : ShortTree := PF
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F,F,T,F] t153 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t153
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,F,T,F] t147 = true := checkShortTree_node_of h148_ok t149_ok t153_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,F,T,F] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t141 : ShortTree := SN (some h142) t143 t144
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,F,T,F] t141 = true := checkShortTree_node_of h142_ok t143_ok t144_ok
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,F,T,F] t154 = true := rfl
private def t139 : ShortTree := SN (some h140) t141 t154
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F] t139 = true := checkShortTree_node_of h140_ok t141_ok t154_ok
private def h156 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F] h156 = true := rfl
private def h158 : HereWit := (DF 2)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F,T,F] h158 = true := rfl
private def t159 : ShortTree := (PR 2 2)
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F,T,F] t159 = true := rfl
private def h161 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,T,T,F,F,T,F] h161 = true := rfl
private def h163 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,T,T,F,F,T,F] h163 = true := rfl
private def h165 : HereWit := (DF 2)
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,T,T,F,F,T,F] h165 = true := rfl
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,T,T,F,F,T,F] t166 = true := rfl
private def h168 : HereWit := (HS (SW 3344 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,T,T,F,F,T,F] h168 = true := rfl
private def t169 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,T,T,F,F,T,F] t169 = true := rfl
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,T,T,F,F,T,F] t170 = true := rfl
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,T,T,F,F,T,F] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,T,T,F,F,T,F] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t171 : ShortTree := PF
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,T,T,F,F,T,F] t171 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t171
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,T,T,F,F,T,F] t162 = true := checkShortTree_node_of h163_ok t164_ok t171_ok
private def t172 : ShortTree := PF
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,T,T,F,F,T,F] t172 = true := rfl
private def t160 : ShortTree := SN (some h161) t162 t172
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F,T,F] t160 = true := checkShortTree_node_of h161_ok t162_ok t172_ok
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F] t173 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t173
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F] t155 = true := checkShortTree_node_of h156_ok t157_ok t173_ok
private def t137 : ShortTree := SN (some h138) t139 t155
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F] t137 = true := checkShortTree_node_of h138_ok t139_ok t155_ok
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F] t174 = true := rfl
private def t132 : ShortTree := SN (some h133) t134 t174
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F] t132 = true := checkShortTree_node_of h133_ok t134_ok t174_ok
private def t175 : ShortTree := (PR 2 2)
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F] t175 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t175
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t175_ok
private def t1 : ShortTree := SN (some h2) t3 t130
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t130_ok
private def h177 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T] h177 = true := rfl
private def h179_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T]] [] [F]),(SF [1] [] [F,T,T] [F,F,T,T]),(SF [2] [] [F,T,T] [F,F,T,T])] 7)
private def d180_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d180_tl_ok : checkDesubChildren certSigmaS10Tbl h179_st A0 1 F 1 d180_tl = true := rfl
private def d181_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d181_tl_ok : checkDesubChildren certSigmaS10Tbl h179_st (A0.setP 1 0) 0 T 4 d181_tl = true := rfl
private def d182 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d182_ok : checkDesubTree certSigmaS10Tbl h179_st ((A0.setP 1 0).setS 0 3) d182 = true := rfl
private def d181_l3 : List DesubTree := d182 :: d181_tl
private theorem d181_l3_ok : checkDesubChildren certSigmaS10Tbl h179_st (A0.setP 1 0) 0 T 3 d181_l3 = true := checkDesubChildren_cons_of d182_ok d181_tl_ok
private def d183 : DesubTree := (DG 0 1)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl h179_st ((A0.setP 1 0).setS 0 2) d183 = true := rfl
private def d181_l2 : List DesubTree := d183 :: d181_l3
private theorem d181_l2_ok : checkDesubChildren certSigmaS10Tbl h179_st (A0.setP 1 0) 0 T 2 d181_l2 = true := checkDesubChildren_cons_of d183_ok d181_l3_ok
private def d184 : DesubTree := (DG 0 1)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl h179_st ((A0.setP 1 0).setS 0 1) d184 = true := rfl
private def d181_l1 : List DesubTree := d184 :: d181_l2
private theorem d181_l1_ok : checkDesubChildren certSigmaS10Tbl h179_st (A0.setP 1 0) 0 T 1 d181_l1 = true := checkDesubChildren_cons_of d184_ok d181_l2_ok
private def d185 : DesubTree := (DG 0 1)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl h179_st ((A0.setP 1 0).setS 0 0) d185 = true := rfl
private def d181_l0 : List DesubTree := d185 :: d181_l1
private theorem d181_l0_ok : checkDesubChildren certSigmaS10Tbl h179_st (A0.setP 1 0) 0 T 0 d181_l0 = true := checkDesubChildren_cons_of d185_ok d181_l1_ok
private def d181 : DesubTree := BS 0 d181_l0
private theorem d181_ok : checkDesubTree certSigmaS10Tbl h179_st (A0.setP 1 0) d181 = true := checkDesubTree_branchS_of rfl d181_l0_ok
private def d180_l0 : List DesubTree := d181 :: d180_tl
private theorem d180_l0_ok : checkDesubChildren certSigmaS10Tbl h179_st A0 1 F 0 d180_l0 = true := checkDesubChildren_cons_of d181_ok d180_tl_ok
private def d180 : DesubTree := BP 1 d180_l0
private theorem d180_ok : checkDesubTree certSigmaS10Tbl h179_st A0 d180 = true := checkDesubTree_branchP_of rfl d180_l0_ok
private def h179 : HereWit := HD d180
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T] h179 = true := checkHereWit_deadDesub_of (st' := h179_st) rfl d180_ok
private def h187 : HereWit := (DF 2)
private theorem h187_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T] h187 = true := rfl
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T] t188 = true := rfl
private def h190 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T] h190 = true := rfl
private def h192 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h192_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,F,T] h192 = true := rfl
private def h194 : HereWit := (DF 2)
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,F,T] h194 = true := rfl
private def t195 : ShortTree := PF
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,F,T] t195 = true := rfl
private def h197 : HereWit := (DF 2)
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,F,T] h197 = true := rfl
private def t198 : ShortTree := PF
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,F,T] t198 = true := rfl
private def h200 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h200_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F,F,T] h200 = true := rfl
private def h202 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h202_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F,T,F,F,T] h202 = true := rfl
private def t203 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))))
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F,T,F,F,T] t203 = true := rfl
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F,T,F,F,T] t204 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F,F,T] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t205 : ShortTree := PF
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F,F,T] t205 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t205
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,F,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t205_ok
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,F,T] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def t193 : ShortTree := SN (some h194) t195 t196
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,F,T] t193 = true := checkShortTree_node_of h194_ok t195_ok t196_ok
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,F,T] t206 = true := rfl
private def t191 : ShortTree := SN (some h192) t193 t206
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T] t191 = true := checkShortTree_node_of h192_ok t193_ok t206_ok
private def h208 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T] h208 = true := rfl
private def h210 : HereWit := (DF 2)
private theorem h210_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F,T] h210 = true := rfl
private def t211 : ShortTree := (PR 2 2)
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F,T] t211 = true := rfl
private def h213 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,T,T,F,F,T] h213 = true := rfl
private def h215 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,T,T,F,F,T] h215 = true := rfl
private def h217 : HereWit := (DF 2)
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,T,T,F,F,T] h217 = true := rfl
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,T,T,F,F,T] t218 = true := rfl
private def h220 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h220_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,T,T,F,F,T] h220 = true := rfl
private def t221 : ShortTree := (SN (some (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))) (SL (DF 2)) PF)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,T,T,F,F,T] t221 = true := rfl
private def t222 : ShortTree := (SN (some (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))) (SL (DF 2)) PF)
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,T,T,F,F,T] t222 = true := rfl
private def t219 : ShortTree := SN (some h220) t221 t222
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,T,T,F,F,T] t219 = true := checkShortTree_node_of h220_ok t221_ok t222_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,T,T,F,F,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,T,T,F,F,T] t223 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t223
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,T,T,F,F,T] t214 = true := checkShortTree_node_of h215_ok t216_ok t223_ok
private def t224 : ShortTree := PF
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,T,T,F,F,T] t224 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t224
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F,T] t212 = true := checkShortTree_node_of h213_ok t214_ok t224_ok
private def t209 : ShortTree := SN (some h210) t211 t212
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T] t209 = true := checkShortTree_node_of h210_ok t211_ok t212_ok
private def t225 : ShortTree := PF
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T] t225 = true := rfl
private def t207 : ShortTree := SN (some h208) t209 t225
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T] t207 = true := checkShortTree_node_of h208_ok t209_ok t225_ok
private def t189 : ShortTree := SN (some h190) t191 t207
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T] t189 = true := checkShortTree_node_of h190_ok t191_ok t207_ok
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def h227 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,T] h227 = true := rfl
private def h229 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,T] h229 = true := rfl
private def h231 : HereWit := (DF 2)
private theorem h231_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,T] h231 = true := rfl
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,T] t232 = true := rfl
private def h234 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,T] h234 = true := rfl
private def h236 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,F,T,F,T] h236 = true := rfl
private def h238 : HereWit := (DF 2)
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,F,T,F,F,T,F,T] h238 = true := rfl
private def t239 : ShortTree := PF
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,F,T,F,F,T,F,T] t239 = true := rfl
private def h241 : HereWit := (DF 2)
private theorem h241_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,F,T,F,F,T,F,T] h241 = true := rfl
private def t242 : ShortTree := PF
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,F,T,F,T] t242 = true := rfl
private def h244 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F,F,T,F,T] h244 = true := rfl
private def t245 : ShortTree := (SN (some (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))) (SL (DF 2)) PF)
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F,F,T,F,T] t245 = true := rfl
private def t246 : ShortTree := PF
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F,F,T,F,T] t246 = true := rfl
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,F,T,F,T] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,F,T,F,T] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,F,T,F,T] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,F,T,F,T] t247 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t247
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,F,T,F,T] t235 = true := checkShortTree_node_of h236_ok t237_ok t247_ok
private def h249 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,T,F,F,T,F,T] h249 = true := rfl
private def h251 : HereWit := (DF 2)
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,T,F,F,T,F,T] h251 = true := rfl
private def t252 : ShortTree := PF
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,T,F,F,T,F,T] t252 = true := rfl
private def h254 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h254_ok : checkHereWit certSigmaS10Tbl st_2663 3 [T,F,T,T,F,F,T,F,T] h254 = true := rfl
private def h256 : HereWit := (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h256_ok : checkHereWit certSigmaS10Tbl st_2663 3 [F,T,F,T,T,F,F,T,F,T] h256 = true := rfl
private def t257 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))))
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,T,T,F,F,T,F,T] t257 = true := rfl
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,T,T,F,F,T,F,T] t258 = true := rfl
private def t255 : ShortTree := SN (some h256) t257 t258
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,T,T,F,F,T,F,T] t255 = true := checkShortTree_node_of h256_ok t257_ok t258_ok
private def t259 : ShortTree := PF
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,T,T,F,F,T,F,T] t259 = true := rfl
private def t253 : ShortTree := SN (some h254) t255 t259
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,T,F,F,T,F,T] t253 = true := checkShortTree_node_of h254_ok t255_ok t259_ok
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,T,F,F,T,F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t260 : ShortTree := PF
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,T,F,F,T,F,T] t260 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t260
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,F,T,F,T] t248 = true := checkShortTree_node_of h249_ok t250_ok t260_ok
private def t233 : ShortTree := SN (some h234) t235 t248
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,F,T,F,T] t233 = true := checkShortTree_node_of h234_ok t235_ok t248_ok
private def t230 : ShortTree := SN (some h231) t232 t233
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,F,T,F,T] t230 = true := checkShortTree_node_of h231_ok t232_ok t233_ok
private def t261 : ShortTree := PF
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T,F,T] t261 = true := rfl
private def t228 : ShortTree := SN (some h229) t230 t261
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T,F,T] t228 = true := checkShortTree_node_of h229_ok t230_ok t261_ok
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T,F,T] t262 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t262
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,F,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t262_ok
private def t178 : ShortTree := SN (some h179) t186 t226
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [F,T] t178 = true := checkShortTree_node_of h179_ok t186_ok t226_ok
private def t263 : ShortTree := (PR 2 2)
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T,T] t263 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t263
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [T] t176 = true := checkShortTree_node_of h177_ok t178_ok t263_ok
private def t0 : ShortTree := SN none t1 t176
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2663 3 F [] t0 = true := checkShortTree_node_of rfl t1_ok t176_ok
private theorem st_2663_ok : ∃ st mv, certSigmaS10Tbl.get 2663 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2663) (mv := MF 3 F (LS (SW 3341 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2664 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 3)
private def t265 : ShortTree := (PL 9 1)
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [F] t265 = true := rfl
private def h267 : HereWit := (DF 7)
private theorem h267_ok : checkHereWit certSigmaS10Tbl st_2664 2 [T] h267 = true := rfl
private def t268 : ShortTree := (PL 7 0)
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,F] t268 = true := rfl
private def h270 : HereWit := (DF 3)
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_2664 2 [T,T] h270 = true := rfl
private def h272 : HereWit := (DF 3)
private theorem h272_ok : checkHereWit certSigmaS10Tbl st_2664 2 [T,T,F] h272 = true := rfl
private def h274 : HereWit := (DF 7)
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_2664 2 [T,T,F,F] h274 = true := rfl
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,F,F,F] t275 = true := rfl
private def h277 : HereWit := (DF 7)
private theorem h277_ok : checkHereWit certSigmaS10Tbl st_2664 2 [T,T,F,F,T] h277 = true := rfl
private def t278 : ShortTree := (PL 7 0)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,F,F,T,F] t278 = true := rfl
private def t279 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 7),(DG 2 0),(DL 7),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,F,F,T,T] t279 = true := rfl
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,F,F,T] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t273 : ShortTree := SN (some h274) t275 t276
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,F,F] t273 = true := checkShortTree_node_of h274_ok t275_ok t276_ok
private def t280 : ShortTree := PF
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,F,T] t280 = true := rfl
private def t271 : ShortTree := SN (some h272) t273 t280
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,F] t271 = true := checkShortTree_node_of h272_ok t273_ok t280_ok
private def t281 : ShortTree := PF
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T,T] t281 = true := rfl
private def t269 : ShortTree := SN (some h270) t271 t281
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T,T] t269 = true := checkShortTree_node_of h270_ok t271_ok t281_ok
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [T] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t264 : ShortTree := SN none t265 t266
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_2664 2 T [] t264 = true := checkShortTree_node_of rfl t265_ok t266_ok
private theorem st_2664_ok : ∃ st mv, certSigmaS10Tbl.get 2664 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2664) (mv := MF 2 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t264) rfl (checkSigmaMove_freeze_of rfl rfl t264_ok)

private def st_2665 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def t282 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3346 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3347 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF))) PF) (PR 7 0))) PF) (PR 3 2))) (PR 7 0))
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_2665 2 F [] t282 = true := rfl
private theorem st_2665_ok : ∃ st mv, certSigmaS10Tbl.get 2665 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2665) (mv := MF 2 F (LS (SW 3345 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t282) rfl (checkSigmaMove_freeze_of rfl rfl t282_ok)

private def st_2666 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def h285 : HereWit := (DF 7)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_2666 2 [F] h285 = true := rfl
private def t286 : ShortTree := (PR 7 0)
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [F,F] t286 = true := rfl
private def h288 : HereWit := (DF 7)
private theorem h288_ok : checkHereWit certSigmaS10Tbl st_2666 2 [T,F] h288 = true := rfl
private def h290 : HereWit := (DF 7)
private theorem h290_ok : checkHereWit certSigmaS10Tbl st_2666 2 [F,T,F] h290 = true := rfl
private def h292 : HereWit := (DF 3)
private theorem h292_ok : checkHereWit certSigmaS10Tbl st_2666 2 [F,F,T,F] h292 = true := rfl
private def t293 : ShortTree := PF
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [F,F,F,T,F] t293 = true := rfl
private def h295 : HereWit := (HS (SW 3349 1 0 0 0 [7,6,5,4,0,2,3,1]))
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_2666 2 [T,F,F,T,F] h295 = true := rfl
private def t296 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [F,T,F,F,T,F] t296 = true := rfl
private def t297 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3350 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SL (DF 7)) PF)) PF) PF)) PF)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [T,T,F,F,T,F] t297 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [T,F,F,T,F] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [F,F,T,F] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [T,F,T,F] t298 = true := rfl
private def t289 : ShortTree := SN (some h290) t291 t298
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [F,T,F] t289 = true := checkShortTree_node_of h290_ok t291_ok t298_ok
private def t299 : ShortTree := (PR 3 2)
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [T,T,F] t299 = true := rfl
private def t287 : ShortTree := SN (some h288) t289 t299
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [T,F] t287 = true := checkShortTree_node_of h288_ok t289_ok t299_ok
private def t284 : ShortTree := SN (some h285) t286 t287
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [F] t284 = true := checkShortTree_node_of h285_ok t286_ok t287_ok
private def t300 : ShortTree := (PR 7 0)
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [T] t300 = true := rfl
private def t283 : ShortTree := SN none t284 t300
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_2666 2 F [] t283 = true := checkShortTree_node_of rfl t284_ok t300_ok
private theorem st_2666_ok : ∃ st mv, certSigmaS10Tbl.get 2666 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2666) (mv := MF 2 F (LS (SW 3348 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t283) rfl (checkSigmaMove_freeze_of rfl rfl t283_ok)

private def st_2667 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 3)
private def t302 : ShortTree := (PL 9 1)
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_2667 2 T [F] t302 = true := rfl
private def h304 : HereWit := (DF 7)
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_2667 2 [T] h304 = true := rfl
private def t305 : ShortTree := (PL 7 0)
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_2667 2 T [T,F] t305 = true := rfl
private def h307 : HereWit := (DF 3)
private theorem h307_ok : checkHereWit certSigmaS10Tbl st_2667 2 [T,T] h307 = true := rfl
private def t308 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 7),(DL 4),(DL 7),(DL 4),(DL 4),(DL 4),(DL 7),(DL 4)]))) PF (SL (DF 7))) PF) PF)) PF) PF))) PF)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2667 2 T [T,T,F] t308 = true := rfl
private def t309 : ShortTree := PF
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_2667 2 T [T,T,T] t309 = true := rfl
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_2667 2 T [T,T] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t303 : ShortTree := SN (some h304) t305 t306
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_2667 2 T [T] t303 = true := checkShortTree_node_of h304_ok t305_ok t306_ok
private def t301 : ShortTree := SN none t302 t303
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_2667 2 T [] t301 = true := checkShortTree_node_of rfl t302_ok t303_ok
private theorem st_2667_ok : ∃ st mv, certSigmaS10Tbl.get 2667 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2667) (mv := MF 2 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t301) rfl (checkSigmaMove_freeze_of rfl rfl t301_ok)

private def st_2668 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def t310 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3352 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3353 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF) PF))) PF) (PR 7 0))) PF) (PR 3 2))) (PR 7 0))
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2668 2 F [] t310 = true := rfl
private theorem st_2668_ok : ∃ st mv, certSigmaS10Tbl.get 2668 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2668) (mv := MF 2 F (LS (SW 3351 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t310) rfl (checkSigmaMove_freeze_of rfl rfl t310_ok)

private def st_2669 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def h313 : HereWit := (DF 7)
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_2669 2 [F] h313 = true := rfl
private def t314 : ShortTree := (PR 7 0)
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [F,F] t314 = true := rfl
private def h316 : HereWit := (DF 7)
private theorem h316_ok : checkHereWit certSigmaS10Tbl st_2669 2 [T,F] h316 = true := rfl
private def h318 : HereWit := (DF 7)
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_2669 2 [F,T,F] h318 = true := rfl
private def h320 : HereWit := (DF 3)
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_2669 2 [F,F,T,F] h320 = true := rfl
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [F,F,F,T,F] t321 = true := rfl
private def h323 : HereWit := (HS (SW 3355 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_2669 2 [T,F,F,T,F] h323 = true := rfl
private def t324 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [F,T,F,F,T,F] t324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3356 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SL (DF 7)) PF)) PF) PF)) PF)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [T,T,F,F,T,F] t325 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t325
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [T,F,F,T,F] t322 = true := checkShortTree_node_of h323_ok t324_ok t325_ok
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [F,F,T,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t326 : ShortTree := PF
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [T,F,T,F] t326 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t326
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [F,T,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t326_ok
private def t327 : ShortTree := (PR 3 2)
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [T,T,F] t327 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t327
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [T,F] t315 = true := checkShortTree_node_of h316_ok t317_ok t327_ok
private def t312 : ShortTree := SN (some h313) t314 t315
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [F] t312 = true := checkShortTree_node_of h313_ok t314_ok t315_ok
private def t328 : ShortTree := (PR 7 0)
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [T] t328 = true := rfl
private def t311 : ShortTree := SN none t312 t328
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2669 2 F [] t311 = true := checkShortTree_node_of rfl t312_ok t328_ok
private theorem st_2669_ok : ∃ st mv, certSigmaS10Tbl.get 2669 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2669) (mv := MF 2 F (LS (SW 3354 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t311) rfl (checkSigmaMove_freeze_of rfl rfl t311_ok)

private def st_2670 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 1)
private def t329 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (HS (SW 3358 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) (PR 5 0))) PF) (PR 4 2))) (PR 5 0))
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2670 1 F [] t329 = true := rfl
private theorem st_2670_ok : ∃ st mv, certSigmaS10Tbl.get 2670 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2670) (mv := MF 1 F (LS (SW 3357 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def st_2671 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 3)
private def lst_2671 : SState := ⟨st_2671.frags, setBit4 st_2671.lmask 2⟩
private def d330_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d330_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2671 A0 0 F 1 d330_tl = true := rfl
private def d331_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2671 (A0.setP 0 0) 2 T 4 d331_tl = true := rfl
private def d332 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d332_ok : checkDesubTree certSigmaS10Tbl lst_2671 ((A0.setP 0 0).setS 2 3) d332 = true := rfl
private def d331_l3 : List DesubTree := d332 :: d331_tl
private theorem d331_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2671 (A0.setP 0 0) 2 T 3 d331_l3 = true := checkDesubChildren_cons_of d332_ok d331_tl_ok
private def d333 : DesubTree := (DG 3 0)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl lst_2671 ((A0.setP 0 0).setS 2 2) d333 = true := rfl
private def d331_l2 : List DesubTree := d333 :: d331_l3
private theorem d331_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2671 (A0.setP 0 0) 2 T 2 d331_l2 = true := checkDesubChildren_cons_of d333_ok d331_l3_ok
private def d334 : DesubTree := (DG 3 0)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl lst_2671 ((A0.setP 0 0).setS 2 1) d334 = true := rfl
private def d331_l1 : List DesubTree := d334 :: d331_l2
private theorem d331_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2671 (A0.setP 0 0) 2 T 1 d331_l1 = true := checkDesubChildren_cons_of d334_ok d331_l2_ok
private def d335 : DesubTree := (DG 3 0)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl lst_2671 ((A0.setP 0 0).setS 2 0) d335 = true := rfl
private def d331_l0 : List DesubTree := d335 :: d331_l1
private theorem d331_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2671 (A0.setP 0 0) 2 T 0 d331_l0 = true := checkDesubChildren_cons_of d335_ok d331_l1_ok
private def d331 : DesubTree := BS 2 d331_l0
private theorem d331_ok : checkDesubTree certSigmaS10Tbl lst_2671 (A0.setP 0 0) d331 = true := checkDesubTree_branchS_of rfl d331_l0_ok
private def d330_l0 : List DesubTree := d331 :: d330_tl
private theorem d330_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2671 A0 0 F 0 d330_l0 = true := checkDesubChildren_cons_of d331_ok d330_tl_ok
private def d330 : DesubTree := BP 0 d330_l0
private theorem d330_ok : checkDesubTree certSigmaS10Tbl lst_2671 A0 d330 = true := checkDesubTree_branchP_of rfl d330_l0_ok
private def h338 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h338_ok : checkHereWit certSigmaS10Tbl st_2671 2 [F] h338 = true := rfl
private def h340 : HereWit := (DF 3)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_2671 2 [F,F] h340 = true := rfl
private def t341 : ShortTree := PF
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,F,F] t341 = true := rfl
private def h343 : HereWit := (DF 7)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_2671 2 [T,F,F] h343 = true := rfl
private def h345 : HereWit := (DF 7)
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_2671 2 [F,T,F,F] h345 = true := rfl
private def h347 : HereWit := (DF 3)
private theorem h347_ok : checkHereWit certSigmaS10Tbl st_2671 2 [F,F,T,F,F] h347 = true := rfl
private def t348 : ShortTree := PF
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,F,F,T,F,F] t348 = true := rfl
private def h350 : HereWit := (DF 3)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_2671 2 [T,F,F,T,F,F] h350 = true := rfl
private def t351 : ShortTree := PF
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,T,F,F,T,F,F] t351 = true := rfl
private def h353 : HereWit := (DF 7)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_2671 2 [T,T,F,F,T,F,F] h353 = true := rfl
private def h355 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_2671 2 [F,T,T,F,F,T,F,F] h355 = true := rfl
private def t356 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) (SL (DF 3)) PF)))
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,F,T,T,F,F,T,F,F] t356 = true := rfl
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,F,T,T,F,F,T,F,F] t357 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,T,T,F,F,T,F,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,T,T,F,F,T,F,F] t358 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t358
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,T,F,F,T,F,F] t352 = true := checkShortTree_node_of h353_ok t354_ok t358_ok
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,F,F,T,F,F] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,F,T,F,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,F,T,F,F] t359 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t359
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,T,F,F] t344 = true := checkShortTree_node_of h345_ok t346_ok t359_ok
private def t360 : ShortTree := (PR 7 0)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,T,F,F] t360 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t360
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,F,F] t342 = true := checkShortTree_node_of h343_ok t344_ok t360_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F,F] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t361 : ShortTree := (PR 7 0)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T,F] t361 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t361
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [F] t337 = true := checkShortTree_node_of h338_ok t339_ok t361_ok
private def t362 : ShortTree := (PR 7 0)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [T] t362 = true := rfl
private def t336 : ShortTree := SN none t337 t362
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2671 2 F [] t336 = true := checkShortTree_node_of rfl t337_ok t362_ok
private theorem st_2671_ok : ∃ st mv, certSigmaS10Tbl.get 2671 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2671) (mv := MF 2 F (LD d330) t336) rfl (checkSigmaMove_freeze_of rfl d330_ok t336_ok)

private def st_2672 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 3)
private def t363 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3360 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3361 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) PF) (PR 7 0))) PF) (PR 3 2))) (PR 7 0))
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2672 2 F [] t363 = true := rfl
private theorem st_2672_ok : ∃ st mv, certSigmaS10Tbl.get 2672 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2672) (mv := MF 2 F (LS (SW 3359 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t363) rfl (checkSigmaMove_freeze_of rfl rfl t363_ok)

private def st_2673 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 3)
private def h366 : HereWit := (DF 7)
private theorem h366_ok : checkHereWit certSigmaS10Tbl st_2673 2 [F] h366 = true := rfl
private def t367 : ShortTree := (PR 7 0)
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [F,F] t367 = true := rfl
private def h369 : HereWit := (DF 7)
private theorem h369_ok : checkHereWit certSigmaS10Tbl st_2673 2 [T,F] h369 = true := rfl
private def h371 : HereWit := (DF 7)
private theorem h371_ok : checkHereWit certSigmaS10Tbl st_2673 2 [F,T,F] h371 = true := rfl
private def h373 : HereWit := (DF 3)
private theorem h373_ok : checkHereWit certSigmaS10Tbl st_2673 2 [F,F,T,F] h373 = true := rfl
private def t374 : ShortTree := PF
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [F,F,F,T,F] t374 = true := rfl
private def h376 : HereWit := (HS (SW 3363 0 1 0 0 [7,0,3,1,2,8,4,6,5]))
private theorem h376_ok : checkHereWit certSigmaS10Tbl st_2673 2 [T,F,F,T,F] h376 = true := rfl
private def t377 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [F,T,F,F,T,F] t377 = true := rfl
private def t378 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3364 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SL (DF 7)) PF)) PF) PF)) PF)
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [T,T,F,F,T,F] t378 = true := rfl
private def t375 : ShortTree := SN (some h376) t377 t378
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [T,F,F,T,F] t375 = true := checkShortTree_node_of h376_ok t377_ok t378_ok
private def t372 : ShortTree := SN (some h373) t374 t375
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [F,F,T,F] t372 = true := checkShortTree_node_of h373_ok t374_ok t375_ok
private def t379 : ShortTree := PF
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [T,F,T,F] t379 = true := rfl
private def t370 : ShortTree := SN (some h371) t372 t379
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [F,T,F] t370 = true := checkShortTree_node_of h371_ok t372_ok t379_ok
private def t380 : ShortTree := (PR 3 2)
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [T,T,F] t380 = true := rfl
private def t368 : ShortTree := SN (some h369) t370 t380
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [T,F] t368 = true := checkShortTree_node_of h369_ok t370_ok t380_ok
private def t365 : ShortTree := SN (some h366) t367 t368
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [F] t365 = true := checkShortTree_node_of h366_ok t367_ok t368_ok
private def t381 : ShortTree := (PR 7 0)
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [T] t381 = true := rfl
private def t364 : ShortTree := SN none t365 t381
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2673 2 F [] t364 = true := checkShortTree_node_of rfl t365_ok t381_ok
private theorem st_2673_ok : ∃ st mv, certSigmaS10Tbl.get 2673 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2673) (mv := MF 2 F (LS (SW 3362 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t364) rfl (checkSigmaMove_freeze_of rfl rfl t364_ok)

private def st_2674 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 7)
private def h384 : HereWit := (HS (SW 3770 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h384_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F] h384 = true := rfl
private def h386 : HereWit := (DF 2)
private theorem h386_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F] h386 = true := rfl
private def t387 : ShortTree := PF
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F] t387 = true := rfl
private def h389 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F] h389 = true := rfl
private def h391 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0)]))
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,F] h391 = true := rfl
private def h393 : HereWit := (DF 2)
private theorem h393_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,F] h393 = true := rfl
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,F] t394 = true := rfl
private def h396 : HereWit := (DF 2)
private theorem h396_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,F] h396 = true := rfl
private def t397 : ShortTree := PF
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,F] t397 = true := rfl
private def h399 : HereWit := (HD (BP 0 [(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8)]),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h399_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F,F] h399 = true := rfl
private def h401 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h401_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,T,F,F,T,F,F] h401 = true := rfl
private def h403 : HereWit := (DF 2)
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,T,F,F,T,F,F] h403 = true := rfl
private def t404 : ShortTree := PF
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,T,F,F,T,F,F] t404 = true := rfl
private def h406 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h406_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,T,F,F,T,F,F] h406 = true := rfl
private def t407 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,T,F,F,T,F,F] t407 = true := rfl
private def t408 : ShortTree := (SN (some (HD (BP 0 [(DR 7),(DR 7),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0)]),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))) (SL (DF 2)) PF)
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,T,F,F,T,F,F] t408 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t408
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,T,F,F,T,F,F] t405 = true := checkShortTree_node_of h406_ok t407_ok t408_ok
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,T,F,F,T,F,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t409 : ShortTree := PF
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,T,F,F,T,F,F] t409 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t409
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F,F] t400 = true := checkShortTree_node_of h401_ok t402_ok t409_ok
private def t410 : ShortTree := PF
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F,F] t410 = true := rfl
private def t398 : ShortTree := SN (some h399) t400 t410
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,F] t398 = true := checkShortTree_node_of h399_ok t400_ok t410_ok
private def t395 : ShortTree := SN (some h396) t397 t398
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,F] t395 = true := checkShortTree_node_of h396_ok t397_ok t398_ok
private def t392 : ShortTree := SN (some h393) t394 t395
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,F] t392 = true := checkShortTree_node_of h393_ok t394_ok t395_ok
private def t411 : ShortTree := PF
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,F] t411 = true := rfl
private def t390 : ShortTree := SN (some h391) t392 t411
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F] t390 = true := checkShortTree_node_of h391_ok t392_ok t411_ok
private def h413 : HereWit := (HD (BP 0 [(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8)]),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0)]),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F] h413 = true := rfl
private def h415 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h415_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,T,F,F] h415 = true := rfl
private def h417 : HereWit := (DF 2)
private theorem h417_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,T,F,F] h417 = true := rfl
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,T,F,F] t418 = true := rfl
private def h420 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,T,F,F] h420 = true := rfl
private def h422 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,F,T,T,F,F] h422 = true := rfl
private def h424 : HereWit := (DF 2)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,F,T,T,F,F] h424 = true := rfl
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,F,T,T,F,F] t425 = true := rfl
private def h427 : HereWit := (DF 2)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,F,T,T,F,F] h427 = true := rfl
private def t428 : ShortTree := PF
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,F,T,T,F,F] t428 = true := rfl
private def h430 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F,F,T,T,F,F] h430 = true := rfl
private def t431 : ShortTree := (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)])))
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t431 = true := rfl
private def t432 : ShortTree := PF
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t432 = true := rfl
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,F,T,T,F,F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,F,T,T,F,F] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,F,T,T,F,F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t433 : ShortTree := PF
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,F,T,T,F,F] t433 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t433
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,T,F,F] t421 = true := checkShortTree_node_of h422_ok t423_ok t433_ok
private def h435 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,T,F,F] h435 = true := rfl
private def h437 : HereWit := (DF 2)
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,T,F,F,T,T,F,F] h437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,T,F,F,T,T,F,F] t438 = true := rfl
private def h440 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,T,T,F,F,T,T,F,F] h440 = true := rfl
private def t441 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,T,T,F,F,T,T,F,F] t441 = true := rfl
private def t442 : ShortTree := PF
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,T,T,F,F,T,T,F,F] t442 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,T,F,F,T,T,F,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,T,F,F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t443 : ShortTree := PF
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,T,F,F] t443 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t443
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,T,F,F] t434 = true := checkShortTree_node_of h435_ok t436_ok t443_ok
private def t419 : ShortTree := SN (some h420) t421 t434
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,T,F,F] t419 = true := checkShortTree_node_of h420_ok t421_ok t434_ok
private def t416 : ShortTree := SN (some h417) t418 t419
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,T,F,F] t416 = true := checkShortTree_node_of h417_ok t418_ok t419_ok
private def h445 : HereWit := (HD (BP 0 [(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8)]),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h445_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,T,T,F,F] h445 = true := rfl
private def h447 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,T,T,F,F] h447 = true := rfl
private def h449 : HereWit := (DF 2)
private theorem h449_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,T,T,F,F] h449 = true := rfl
private def t450 : ShortTree := PF
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,T,T,F,F] t450 = true := rfl
private def h452 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,T,T,F,F] h452 = true := rfl
private def t453 : ShortTree := (SN (some (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0)]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,T,T,F,F] t453 = true := rfl
private def h455 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7)]))
private theorem h455_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F,T,T,F,F] h455 = true := rfl
private def t456 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7)]))))
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F,T,T,F,F] t456 = true := rfl
private def t457 : ShortTree := PF
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F,T,T,F,F] t457 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t457
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,T,T,F,F] t454 = true := checkShortTree_node_of h455_ok t456_ok t457_ok
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,T,T,F,F] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t448 : ShortTree := SN (some h449) t450 t451
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,T,T,F,F] t448 = true := checkShortTree_node_of h449_ok t450_ok t451_ok
private def t458 : ShortTree := PF
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,T,T,F,F] t458 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t458
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,T,T,F,F] t446 = true := checkShortTree_node_of h447_ok t448_ok t458_ok
private def t459 : ShortTree := PF
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,T,T,F,F] t459 = true := rfl
private def t444 : ShortTree := SN (some h445) t446 t459
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,T,F,F] t444 = true := checkShortTree_node_of h445_ok t446_ok t459_ok
private def t414 : ShortTree := SN (some h415) t416 t444
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F] t414 = true := checkShortTree_node_of h415_ok t416_ok t444_ok
private def t460 : ShortTree := PF
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F] t460 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t460
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F] t412 = true := checkShortTree_node_of h413_ok t414_ok t460_ok
private def t388 : ShortTree := SN (some h389) t390 t412
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F] t388 = true := checkShortTree_node_of h389_ok t390_ok t412_ok
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def h462 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h462_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F] h462 = true := rfl
private def h464 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h464_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F] h464 = true := rfl
private def h466 : HereWit := (DF 2)
private theorem h466_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F] t467 = true := rfl
private def h469 : HereWit := (HS (SW 3366 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F] h469 = true := rfl
private def h471 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h471_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,F,T,F] h471 = true := rfl
private def h473 : HereWit := (DF 2)
private theorem h473_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,F,T,F] h473 = true := rfl
private def t474 : ShortTree := PF
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,F,T,F] t474 = true := rfl
private def h476 : HereWit := (DF 2)
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,F,T,F] h476 = true := rfl
private def t477 : ShortTree := PF
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,F,T,F] t477 = true := rfl
private def h479 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F,F,T,F] h479 = true := rfl
private def t480 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SN (some (DF 2)) PF (SL (HS (SW 3367 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])))) PF)
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F,F,T,F] t480 = true := rfl
private def t481 : ShortTree := PF
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F,F,T,F] t481 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t481
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,F,T,F] t478 = true := checkShortTree_node_of h479_ok t480_ok t481_ok
private def t475 : ShortTree := SN (some h476) t477 t478
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,F,T,F] t475 = true := checkShortTree_node_of h476_ok t477_ok t478_ok
private def t472 : ShortTree := SN (some h473) t474 t475
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,F,T,F] t472 = true := checkShortTree_node_of h473_ok t474_ok t475_ok
private def t482 : ShortTree := PF
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,F,T,F] t482 = true := rfl
private def t470 : ShortTree := SN (some h471) t472 t482
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F] t470 = true := checkShortTree_node_of h471_ok t472_ok t482_ok
private def h484 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F] h484 = true := rfl
private def h486 : HereWit := (DF 2)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,T,F,F,T,F] h486 = true := rfl
private def t487 : ShortTree := (PR 2 2)
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,T,F,F,T,F] t487 = true := rfl
private def h489 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h489_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,T,T,F,F,T,F] h489 = true := rfl
private def h491 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h491_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,T,T,F,F,T,F] h491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 2)) PF (SN (some (HS (SW 3368 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) (SL (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))) PF))
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,T,T,F,F,T,F] t492 = true := rfl
private def t493 : ShortTree := PF
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,T,T,F,F,T,F] t493 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,T,T,F,F,T,F] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t494 : ShortTree := PF
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,T,T,F,F,T,F] t494 = true := rfl
private def t488 : ShortTree := SN (some h489) t490 t494
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,T,F,F,T,F] t488 = true := checkShortTree_node_of h489_ok t490_ok t494_ok
private def t485 : ShortTree := SN (some h486) t487 t488
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F] t485 = true := checkShortTree_node_of h486_ok t487_ok t488_ok
private def t495 : ShortTree := PF
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F] t495 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t495
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F] t483 = true := checkShortTree_node_of h484_ok t485_ok t495_ok
private def t468 : ShortTree := SN (some h469) t470 t483
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F] t468 = true := checkShortTree_node_of h469_ok t470_ok t483_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t496 : ShortTree := PF
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F] t496 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t496
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F] t463 = true := checkShortTree_node_of h464_ok t465_ok t496_ok
private def t497 : ShortTree := (PR 2 2)
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F] t497 = true := rfl
private def t461 : ShortTree := SN (some h462) t463 t497
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F] t461 = true := checkShortTree_node_of h462_ok t463_ok t497_ok
private def t383 : ShortTree := SN (some h384) t385 t461
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F] t383 = true := checkShortTree_node_of h384_ok t385_ok t461_ok
private def h499 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T] h499 = true := rfl
private def h501 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T] h501 = true := rfl
private def h503 : HereWit := (DF 2)
private theorem h503_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T] h503 = true := rfl
private def t504 : ShortTree := PF
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T] t504 = true := rfl
private def h506 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T] h506 = true := rfl
private def h508 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h508_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,F,T] h508 = true := rfl
private def h510 : HereWit := (DF 2)
private theorem h510_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,F,T] h510 = true := rfl
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,F,T] t511 = true := rfl
private def h513 : HereWit := (DF 2)
private theorem h513_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,F,T] h513 = true := rfl
private def t514 : ShortTree := PF
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,F,T] t514 = true := rfl
private def h516 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F,F,T] h516 = true := rfl
private def h518 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,T,F,F,T,F,F,T] h518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)])))))
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,T,F,F,T,F,F,T] t519 = true := rfl
private def t520 : ShortTree := PF
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,T,F,F,T,F,F,T] t520 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F,F,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t521 : ShortTree := PF
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F,F,T] t521 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t521
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,F,T] t515 = true := checkShortTree_node_of h516_ok t517_ok t521_ok
private def t512 : ShortTree := SN (some h513) t514 t515
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,F,T] t512 = true := checkShortTree_node_of h513_ok t514_ok t515_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,F,T] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t522 : ShortTree := PF
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,F,T] t522 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t522
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T] t507 = true := checkShortTree_node_of h508_ok t509_ok t522_ok
private def h524 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h524_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T] h524 = true := rfl
private def h526 : HereWit := (DF 2)
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,T,F,F,T] h526 = true := rfl
private def t527 : ShortTree := (PR 2 2)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,T,F,F,T] t527 = true := rfl
private def h529 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h529_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,T,T,F,F,T] h529 = true := rfl
private def h531 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h531_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,T,T,F,F,T] h531 = true := rfl
private def h533 : HereWit := (DF 2)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,T,T,F,F,T] h533 = true := rfl
private def t534 : ShortTree := PF
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,T,T,F,F,T] t534 = true := rfl
private def h536 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h536_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,T,T,F,F,T] h536 = true := rfl
private def t537 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,T,T,F,F,T] t537 = true := rfl
private def t538 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,T,T,F,F,T] t538 = true := rfl
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,T,T,F,F,T] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def t532 : ShortTree := SN (some h533) t534 t535
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,T,T,F,F,T] t532 = true := checkShortTree_node_of h533_ok t534_ok t535_ok
private def t539 : ShortTree := PF
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,T,T,F,F,T] t539 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t539
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,T,T,F,F,T] t530 = true := checkShortTree_node_of h531_ok t532_ok t539_ok
private def t540 : ShortTree := PF
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,T,T,F,F,T] t540 = true := rfl
private def t528 : ShortTree := SN (some h529) t530 t540
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,T,F,F,T] t528 = true := checkShortTree_node_of h529_ok t530_ok t540_ok
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t541 : ShortTree := PF
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T] t541 = true := rfl
private def t523 : ShortTree := SN (some h524) t525 t541
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T] t523 = true := checkShortTree_node_of h524_ok t525_ok t541_ok
private def t505 : ShortTree := SN (some h506) t507 t523
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T] t505 = true := checkShortTree_node_of h506_ok t507_ok t523_ok
private def t502 : ShortTree := SN (some h503) t504 t505
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T] t502 = true := checkShortTree_node_of h503_ok t504_ok t505_ok
private def h543 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h543_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,T] h543 = true := rfl
private def h545 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,T] h545 = true := rfl
private def h547 : HereWit := (DF 2)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,T] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,T] t548 = true := rfl
private def h550 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,T] h550 = true := rfl
private def h552 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h552_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,F,T,F,T] h552 = true := rfl
private def h554 : HereWit := (DF 2)
private theorem h554_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,F,T,F,F,T,F,T] h554 = true := rfl
private def t555 : ShortTree := PF
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,F,T,F,F,T,F,T] t555 = true := rfl
private def h557 : HereWit := (DF 2)
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,F,T,F,F,T,F,T] h557 = true := rfl
private def t558 : ShortTree := PF
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,F,T,F,T] t558 = true := rfl
private def h560 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h560_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F,F,T,F,T] h560 = true := rfl
private def t561 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F,F,T,F,T] t561 = true := rfl
private def t562 : ShortTree := PF
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F,F,T,F,T] t562 = true := rfl
private def t559 : ShortTree := SN (some h560) t561 t562
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,F,T,F,T] t559 = true := checkShortTree_node_of h560_ok t561_ok t562_ok
private def t556 : ShortTree := SN (some h557) t558 t559
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,F,T,F,T] t556 = true := checkShortTree_node_of h557_ok t558_ok t559_ok
private def t553 : ShortTree := SN (some h554) t555 t556
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,F,T,F,T] t553 = true := checkShortTree_node_of h554_ok t555_ok t556_ok
private def t563 : ShortTree := PF
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,F,T,F,T] t563 = true := rfl
private def t551 : ShortTree := SN (some h552) t553 t563
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,F,T,F,T] t551 = true := checkShortTree_node_of h552_ok t553_ok t563_ok
private def h565 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,T,F,F,T,F,T] h565 = true := rfl
private def h567 : HereWit := (DF 2)
private theorem h567_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,T,F,F,T,F,T] h567 = true := rfl
private def t568 : ShortTree := PF
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,T,F,F,T,F,T] t568 = true := rfl
private def h570 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h570_ok : checkHereWit certSigmaS10Tbl st_2674 3 [T,F,T,T,F,F,T,F,T] h570 = true := rfl
private def h572 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_2674 3 [F,T,F,T,T,F,F,T,F,T] h572 = true := rfl
private def t573 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))))
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,T,T,F,F,T,F,T] t573 = true := rfl
private def t574 : ShortTree := PF
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,T,T,F,F,T,F,T] t574 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t574
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,T,T,F,F,T,F,T] t571 = true := checkShortTree_node_of h572_ok t573_ok t574_ok
private def t575 : ShortTree := PF
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,T,T,F,F,T,F,T] t575 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t575
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,T,F,F,T,F,T] t569 = true := checkShortTree_node_of h570_ok t571_ok t575_ok
private def t566 : ShortTree := SN (some h567) t568 t569
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,T,F,F,T,F,T] t566 = true := checkShortTree_node_of h567_ok t568_ok t569_ok
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,T,F,F,T,F,T] t576 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t576
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,F,T,F,T] t564 = true := checkShortTree_node_of h565_ok t566_ok t576_ok
private def t549 : ShortTree := SN (some h550) t551 t564
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,F,T,F,T] t549 = true := checkShortTree_node_of h550_ok t551_ok t564_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,F,T,F,T] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T,F,T] t577 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t577
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T,F,T] t544 = true := checkShortTree_node_of h545_ok t546_ok t577_ok
private def t578 : ShortTree := PF
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T,F,T] t578 = true := rfl
private def t542 : ShortTree := SN (some h543) t544 t578
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,F,T] t542 = true := checkShortTree_node_of h543_ok t544_ok t578_ok
private def t500 : ShortTree := SN (some h501) t502 t542
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [F,T] t500 = true := checkShortTree_node_of h501_ok t502_ok t542_ok
private def t579 : ShortTree := (PR 2 2)
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T,T] t579 = true := rfl
private def t498 : ShortTree := SN (some h499) t500 t579
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [T] t498 = true := checkShortTree_node_of h499_ok t500_ok t579_ok
private def t382 : ShortTree := SN none t383 t498
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2674 3 F [] t382 = true := checkShortTree_node_of rfl t383_ok t498_ok
private theorem st_2674_ok : ∃ st mv, certSigmaS10Tbl.get 2674 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2674) (mv := MF 3 F (LS (SW 3365 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t382) rfl (checkSigmaMove_freeze_of rfl rfl t382_ok)

private def st_2675 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 3)
private def t581 : ShortTree := (PL 9 1)
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_2675 2 T [F] t581 = true := rfl
private def h583 : HereWit := (DF 6)
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_2675 2 [T] h583 = true := rfl
private def t584 : ShortTree := (PL 6 0)
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2675 2 T [T,F] t584 = true := rfl
private def h586 : HereWit := (DF 5)
private theorem h586_ok : checkHereWit certSigmaS10Tbl st_2675 2 [T,T] h586 = true := rfl
private def t587 : ShortTree := (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0)]))) PF (SL (DF 6))) PF) PF)) PF) PF))) PF)
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2675 2 T [T,T,F] t587 = true := rfl
private def t588 : ShortTree := PF
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_2675 2 T [T,T,T] t588 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2675 2 T [T,T] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_2675 2 T [T] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t580 : ShortTree := SN none t581 t582
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_2675 2 T [] t580 = true := checkShortTree_node_of rfl t581_ok t582_ok
private theorem st_2675_ok : ∃ st mv, certSigmaS10Tbl.get 2675 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2675) (mv := MF 2 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t580) rfl (checkSigmaMove_freeze_of rfl rfl t580_ok)

private def st_2676 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def t589 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HS (SW 3370 0 1 0 0 [6,0,1,2,7,3,5,4]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HS (SW 3371 0 1 0 0 [0,6,1,2,7,3,4,5])))) PF) PF))) PF) (PR 6 0))) PF) (PR 5 2))) (PR 6 0))
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_2676 2 F [] t589 = true := rfl
private theorem st_2676_ok : ∃ st mv, certSigmaS10Tbl.get 2676 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2676) (mv := MF 2 F (LS (SW 3369 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t589) rfl (checkSigmaMove_freeze_of rfl rfl t589_ok)

private def st_2677 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def h592 : HereWit := (DF 6)
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_2677 2 [F] h592 = true := rfl
private def t593 : ShortTree := (PR 6 0)
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [F,F] t593 = true := rfl
private def h595 : HereWit := (DF 6)
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_2677 2 [T,F] h595 = true := rfl
private def h597 : HereWit := (DF 6)
private theorem h597_ok : checkHereWit certSigmaS10Tbl st_2677 2 [F,T,F] h597 = true := rfl
private def h599 : HereWit := (DF 5)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_2677 2 [F,F,T,F] h599 = true := rfl
private def t600 : ShortTree := PF
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [F,F,F,T,F] t600 = true := rfl
private def h602 : HereWit := (HS (SW 3373 0 1 0 0 [6,0,1,2,7,3,5,4]))
private theorem h602_ok : checkHereWit certSigmaS10Tbl st_2677 2 [T,F,F,T,F] h602 = true := rfl
private def t603 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 6))) PF) PF))) PF)
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [F,T,F,F,T,F] t603 = true := rfl
private def t604 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HS (SW 3374 0 1 0 0 [6,0,1,2,7,3,5,4]))) (SL (DF 6)) PF)) PF) PF)) PF)
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [T,T,F,F,T,F] t604 = true := rfl
private def t601 : ShortTree := SN (some h602) t603 t604
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [T,F,F,T,F] t601 = true := checkShortTree_node_of h602_ok t603_ok t604_ok
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [F,F,T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [T,F,T,F] t605 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t605
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [F,T,F] t596 = true := checkShortTree_node_of h597_ok t598_ok t605_ok
private def t606 : ShortTree := (PR 5 2)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [T,T,F] t606 = true := rfl
private def t594 : ShortTree := SN (some h595) t596 t606
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [T,F] t594 = true := checkShortTree_node_of h595_ok t596_ok t606_ok
private def t591 : ShortTree := SN (some h592) t593 t594
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [F] t591 = true := checkShortTree_node_of h592_ok t593_ok t594_ok
private def t607 : ShortTree := (PR 6 0)
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [T] t607 = true := rfl
private def t590 : ShortTree := SN none t591 t607
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_2677 2 F [] t590 = true := checkShortTree_node_of rfl t591_ok t607_ok
private theorem st_2677_ok : ∃ st mv, certSigmaS10Tbl.get 2677 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2677) (mv := MF 2 F (LS (SW 3372 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t590) rfl (checkSigmaMove_freeze_of rfl rfl t590_ok)

private def st_2678 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 3)
private def lst_2678 : SState := ⟨st_2678.frags, setBit4 st_2678.lmask 2⟩
private def d608_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2678 A0 0 F 1 d608_tl = true := rfl
private def d609_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d609_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2678 (A0.setP 0 0) 2 T 4 d609_tl = true := rfl
private def d610 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d610_ok : checkDesubTree certSigmaS10Tbl lst_2678 ((A0.setP 0 0).setS 2 3) d610 = true := rfl
private def d609_l3 : List DesubTree := d610 :: d609_tl
private theorem d609_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2678 (A0.setP 0 0) 2 T 3 d609_l3 = true := checkDesubChildren_cons_of d610_ok d609_tl_ok
private def d611 : DesubTree := (DG 3 0)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl lst_2678 ((A0.setP 0 0).setS 2 2) d611 = true := rfl
private def d609_l2 : List DesubTree := d611 :: d609_l3
private theorem d609_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2678 (A0.setP 0 0) 2 T 2 d609_l2 = true := checkDesubChildren_cons_of d611_ok d609_l3_ok
private def d612 : DesubTree := (DG 3 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl lst_2678 ((A0.setP 0 0).setS 2 1) d612 = true := rfl
private def d609_l1 : List DesubTree := d612 :: d609_l2
private theorem d609_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2678 (A0.setP 0 0) 2 T 1 d609_l1 = true := checkDesubChildren_cons_of d612_ok d609_l2_ok
private def d613 : DesubTree := (DG 3 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl lst_2678 ((A0.setP 0 0).setS 2 0) d613 = true := rfl
private def d609_l0 : List DesubTree := d613 :: d609_l1
private theorem d609_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2678 (A0.setP 0 0) 2 T 0 d609_l0 = true := checkDesubChildren_cons_of d613_ok d609_l1_ok
private def d609 : DesubTree := BS 2 d609_l0
private theorem d609_ok : checkDesubTree certSigmaS10Tbl lst_2678 (A0.setP 0 0) d609 = true := checkDesubTree_branchS_of rfl d609_l0_ok
private def d608_l0 : List DesubTree := d609 :: d608_tl
private theorem d608_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2678 A0 0 F 0 d608_l0 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d608 : DesubTree := BP 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS10Tbl lst_2678 A0 d608 = true := checkDesubTree_branchP_of rfl d608_l0_ok
private def t615 : ShortTree := (PL 9 1)
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_2678 2 T [F] t615 = true := rfl
private def h617 : HereWit := (DF 9)
private theorem h617_ok : checkHereWit certSigmaS10Tbl st_2678 2 [T] h617 = true := rfl
private def t618 : ShortTree := (PL 9 1)
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_2678 2 T [T,F] t618 = true := rfl
private def h620 : HereWit := (DF 3)
private theorem h620_ok : checkHereWit certSigmaS10Tbl st_2678 2 [T,T] h620 = true := rfl
private def t621 : ShortTree := (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 9)) (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) PF (SL (DF 9))) PF) PF)) PF) PF))) PF)
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_2678 2 T [T,T,F] t621 = true := rfl
private def t622 : ShortTree := PF
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2678 2 T [T,T,T] t622 = true := rfl
private def t619 : ShortTree := SN (some h620) t621 t622
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2678 2 T [T,T] t619 = true := checkShortTree_node_of h620_ok t621_ok t622_ok
private def t616 : ShortTree := SN (some h617) t618 t619
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_2678 2 T [T] t616 = true := checkShortTree_node_of h617_ok t618_ok t619_ok
private def t614 : ShortTree := SN none t615 t616
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_2678 2 T [] t614 = true := checkShortTree_node_of rfl t615_ok t616_ok
private theorem st_2678_ok : ∃ st mv, certSigmaS10Tbl.get 2678 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2678) (mv := MF 2 T (LD d608) t614) rfl (checkSigmaMove_freeze_of rfl d608_ok t614_ok)

private def st_2679 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def t623 : ShortTree := (SN none (SN (some (DF 9)) (PR 9 1) (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (HS (SW 3360 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 3361 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) PF) (PR 9 1))) PF) (PR 3 2))) (PR 9 1))
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_2679 2 F [] t623 = true := rfl
private theorem st_2679_ok : ∃ st mv, certSigmaS10Tbl.get 2679 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2679) (mv := MF 2 F (LS (SW 3375 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t623) rfl (checkSigmaMove_freeze_of rfl rfl t623_ok)

private def st_2680 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def h626 : HereWit := (DF 9)
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_2680 2 [F] h626 = true := rfl
private def t627 : ShortTree := (PR 9 1)
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [F,F] t627 = true := rfl
private def h629 : HereWit := (DF 9)
private theorem h629_ok : checkHereWit certSigmaS10Tbl st_2680 2 [T,F] h629 = true := rfl
private def h631 : HereWit := (DF 9)
private theorem h631_ok : checkHereWit certSigmaS10Tbl st_2680 2 [F,T,F] h631 = true := rfl
private def h633 : HereWit := (DF 3)
private theorem h633_ok : checkHereWit certSigmaS10Tbl st_2680 2 [F,F,T,F] h633 = true := rfl
private def t634 : ShortTree := PF
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [F,F,F,T,F] t634 = true := rfl
private def h636 : HereWit := (HS (SW 3363 0 1 0 0 [7,0,3,1,2,8,4,6,5]))
private theorem h636_ok : checkHereWit certSigmaS10Tbl st_2680 2 [T,F,F,T,F] h636 = true := rfl
private def t637 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 3377 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) PF)
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [F,T,F,F,T,F] t637 = true := rfl
private def t638 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (HS (SW 3364 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SL (DF 9)) PF)) PF) PF)) PF)
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [T,T,F,F,T,F] t638 = true := rfl
private def t635 : ShortTree := SN (some h636) t637 t638
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [T,F,F,T,F] t635 = true := checkShortTree_node_of h636_ok t637_ok t638_ok
private def t632 : ShortTree := SN (some h633) t634 t635
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [F,F,T,F] t632 = true := checkShortTree_node_of h633_ok t634_ok t635_ok
private def t639 : ShortTree := PF
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [T,F,T,F] t639 = true := rfl
private def t630 : ShortTree := SN (some h631) t632 t639
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [F,T,F] t630 = true := checkShortTree_node_of h631_ok t632_ok t639_ok
private def t640 : ShortTree := (PR 3 2)
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [T,T,F] t640 = true := rfl
private def t628 : ShortTree := SN (some h629) t630 t640
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [T,F] t628 = true := checkShortTree_node_of h629_ok t630_ok t640_ok
private def t625 : ShortTree := SN (some h626) t627 t628
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [F] t625 = true := checkShortTree_node_of h626_ok t627_ok t628_ok
private def t641 : ShortTree := (PR 9 1)
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [T] t641 = true := rfl
private def t624 : ShortTree := SN none t625 t641
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_2680 2 F [] t624 = true := checkShortTree_node_of rfl t625_ok t641_ok
private theorem st_2680_ok : ∃ st mv, certSigmaS10Tbl.get 2680 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2680) (mv := MF 2 F (LS (SW 3376 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t624) rfl (checkSigmaMove_freeze_of rfl rfl t624_ok)

private def st_2681 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 3)
private def t643 : ShortTree := (PL 9 1)
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_2681 2 T [F] t643 = true := rfl
private def h645 : HereWit := (DF 6)
private theorem h645_ok : checkHereWit certSigmaS10Tbl st_2681 2 [T] h645 = true := rfl
private def t646 : ShortTree := (PL 6 0)
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_2681 2 T [T,F] t646 = true := rfl
private def h648 : HereWit := (DF 5)
private theorem h648_ok : checkHereWit certSigmaS10Tbl st_2681 2 [T,T] h648 = true := rfl
private def t649 : ShortTree := (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0)]))) PF (SL (DF 6))) PF) PF)) PF) PF))) PF)
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_2681 2 T [T,T,F] t649 = true := rfl
private def t650 : ShortTree := PF
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_2681 2 T [T,T,T] t650 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t650
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_2681 2 T [T,T] t647 = true := checkShortTree_node_of h648_ok t649_ok t650_ok
private def t644 : ShortTree := SN (some h645) t646 t647
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_2681 2 T [T] t644 = true := checkShortTree_node_of h645_ok t646_ok t647_ok
private def t642 : ShortTree := SN none t643 t644
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_2681 2 T [] t642 = true := checkShortTree_node_of rfl t643_ok t644_ok
private theorem st_2681_ok : ∃ st mv, certSigmaS10Tbl.get 2681 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2681) (mv := MF 2 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t642) rfl (checkSigmaMove_freeze_of rfl rfl t642_ok)

private def st_2682 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def t651 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HS (SW 3379 1 0 0 0 [7,3,5,4,6,0,2,1]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HS (SW 3380 0 1 0 0 [0,6,1,2,3,7,4,5])))) PF) PF))) PF) (PR 6 0))) PF) (PR 5 2))) (PR 6 0))
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_2682 2 F [] t651 = true := rfl
private theorem st_2682_ok : ∃ st mv, certSigmaS10Tbl.get 2682 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2682) (mv := MF 2 F (LS (SW 3378 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t651) rfl (checkSigmaMove_freeze_of rfl rfl t651_ok)

private def st_2683 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def h654 : HereWit := (DF 6)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_2683 2 [F] h654 = true := rfl
private def t655 : ShortTree := (PR 6 0)
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [F,F] t655 = true := rfl
private def h657 : HereWit := (DF 6)
private theorem h657_ok : checkHereWit certSigmaS10Tbl st_2683 2 [T,F] h657 = true := rfl
private def h659 : HereWit := (DF 6)
private theorem h659_ok : checkHereWit certSigmaS10Tbl st_2683 2 [F,T,F] h659 = true := rfl
private def h661 : HereWit := (DF 5)
private theorem h661_ok : checkHereWit certSigmaS10Tbl st_2683 2 [F,F,T,F] h661 = true := rfl
private def t662 : ShortTree := PF
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [F,F,F,T,F] t662 = true := rfl
private def h664 : HereWit := (HS (SW 3382 1 0 0 0 [7,3,5,4,6,0,2,1]))
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_2683 2 [T,F,F,T,F] h664 = true := rfl
private def t665 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 6))) PF) PF))) PF)
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [F,T,F,F,T,F] t665 = true := rfl
private def t666 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HS (SW 3383 1 0 0 0 [7,3,5,4,6,0,2,1]))) (SL (DF 6)) PF)) PF) PF)) PF)
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [T,T,F,F,T,F] t666 = true := rfl
private def t663 : ShortTree := SN (some h664) t665 t666
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [T,F,F,T,F] t663 = true := checkShortTree_node_of h664_ok t665_ok t666_ok
private def t660 : ShortTree := SN (some h661) t662 t663
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [F,F,T,F] t660 = true := checkShortTree_node_of h661_ok t662_ok t663_ok
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [T,F,T,F] t667 = true := rfl
private def t658 : ShortTree := SN (some h659) t660 t667
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [F,T,F] t658 = true := checkShortTree_node_of h659_ok t660_ok t667_ok
private def t668 : ShortTree := (PR 5 2)
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [T,T,F] t668 = true := rfl
private def t656 : ShortTree := SN (some h657) t658 t668
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [T,F] t656 = true := checkShortTree_node_of h657_ok t658_ok t668_ok
private def t653 : ShortTree := SN (some h654) t655 t656
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [F] t653 = true := checkShortTree_node_of h654_ok t655_ok t656_ok
private def t669 : ShortTree := (PR 6 0)
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [T] t669 = true := rfl
private def t652 : ShortTree := SN none t653 t669
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2683 2 F [] t652 = true := checkShortTree_node_of rfl t653_ok t669_ok
private theorem st_2683_ok : ∃ st mv, certSigmaS10Tbl.get 2683 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2683) (mv := MF 2 F (LS (SW 3381 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t652) rfl (checkSigmaMove_freeze_of rfl rfl t652_ok)

private def st_2684 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 1)
private def t670 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 3385 0 0 0 0 [4,0,1,2,3]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 5))) PF) PF))) PF) (PR 4 0))) PF) (PR 4 0))) (PR 4 0))
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2684 1 F [] t670 = true := rfl
private theorem st_2684_ok : ∃ st mv, certSigmaS10Tbl.get 2684 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2684) (mv := MF 1 F (LS (SW 3384 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t670) rfl (checkSigmaMove_freeze_of rfl rfl t670_ok)

private def st_2685 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h673 : HereWit := (DF 1)
private theorem h673_ok : checkHereWit certSigmaS10Tbl st_2685 3 [F] h673 = true := rfl
private def t674 : ShortTree := (PL 1 1)
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,F] t674 = true := rfl
private def h676 : HereWit := (DF 6)
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_2685 3 [F,T] h676 = true := rfl
private def t677 : ShortTree := (PL 6 1)
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,F] t677 = true := rfl
private def h679 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_2685 3 [F,T,T] h679 = true := rfl
private def h681 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_2685 3 [F,T,T,F] h681 = true := rfl
private def h683 : HereWit := (DF 1)
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_2685 3 [F,T,T,F,F] h683 = true := rfl
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,F,F,F] t684 = true := rfl
private def h686 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_2685 3 [F,T,T,F,F,T] h686 = true := rfl
private def t687 : ShortTree := (SN (some (DF 6)) (PL 6 1) (PL 1 1))
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,F,F,T,F] t687 = true := rfl
private def t688 : ShortTree := (PL 1 1)
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,F,F,T,T] t688 = true := rfl
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,F,F,T] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,F,F] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t689 : ShortTree := PF
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,F,T] t689 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t689
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t689_ok
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T,T] t690 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t690
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T,T] t678 = true := checkShortTree_node_of h679_ok t680_ok t690_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F,T] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t672 : ShortTree := SN (some h673) t674 t675
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [F] t672 = true := checkShortTree_node_of h673_ok t674_ok t675_ok
private def h692 : HereWit := (HS (SW 3797 0 1 2 0 [7,1,0,8,2,3,9,4,5,6]))
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T] h692 = true := rfl
private def h694 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 4 0),(DG 1 0),(DG 4 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F] h694 = true := rfl
private def h696 : HereWit := (DF 1)
private theorem h696_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F] h696 = true := rfl
private def t697 : ShortTree := PF
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,F] t697 = true := rfl
private def h699 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h699_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T] h699 = true := rfl
private def h701 : HereWit := (DF 1)
private theorem h701_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,F] h701 = true := rfl
private def t702 : ShortTree := (PL 1 1)
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,F] t702 = true := rfl
private def h704 : HereWit := (DF 1)
private theorem h704_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,F,T] h704 = true := rfl
private def t705 : ShortTree := PF
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,T,F] t705 = true := rfl
private def h707 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,F,T,T] h707 = true := rfl
private def h709 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,F,T,T,F] h709 = true := rfl
private def t710 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 6)) (PL 6 1) (SN (some (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (HS (SW 3387 0 1 2 0 [7,1,0,8,2,3,9,4,5,6]))) PF)))
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,T,T,F,F] t710 = true := rfl
private def t711 : ShortTree := PF
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,T,T,F,T] t711 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t711
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,T,T,F] t708 = true := checkShortTree_node_of h709_ok t710_ok t711_ok
private def t712 : ShortTree := PF
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,T,T,T] t712 = true := rfl
private def t706 : ShortTree := SN (some h707) t708 t712
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,T,T] t706 = true := checkShortTree_node_of h707_ok t708_ok t712_ok
private def t703 : ShortTree := SN (some h704) t705 t706
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F,T] t703 = true := checkShortTree_node_of h704_ok t705_ok t706_ok
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,F] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def h714 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,T] h714 = true := rfl
private def h716 : HereWit := (HS (SW 3388 0 1 2 0 [7,1,0,8,2,3,9,4,5,6]))
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,T,F] h716 = true := rfl
private def h718 : HereWit := (DF 1)
private theorem h718_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,T,F,F] h718 = true := rfl
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,F,F] t719 = true := rfl
private def h721 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,T,F,F,T] h721 = true := rfl
private def h723 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_2685 3 [T,F,F,T,T,F,F,T,F] h723 = true := rfl
private def t724 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))) (SL (DF 1)) (PL 1 1)))
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,F,T,F,F] t724 = true := rfl
private def t725 : ShortTree := PF
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,F,T,F,T] t725 = true := rfl
private def t722 : ShortTree := SN (some h723) t724 t725
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,F,T,F] t722 = true := checkShortTree_node_of h723_ok t724_ok t725_ok
private def t726 : ShortTree := PF
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,F,T,T] t726 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t726
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,F,T] t720 = true := checkShortTree_node_of h721_ok t722_ok t726_ok
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def t727 : ShortTree := PF
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F,T] t727 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t727
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,F] t715 = true := checkShortTree_node_of h716_ok t717_ok t727_ok
private def t728 : ShortTree := PF
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T,T] t728 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t728
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T,T] t713 = true := checkShortTree_node_of h714_ok t715_ok t728_ok
private def t698 : ShortTree := SN (some h699) t700 t713
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t713_ok
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,F] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t729 : ShortTree := (PL 6 1)
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F,T] t729 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t729
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,F] t693 = true := checkShortTree_node_of h694_ok t695_ok t729_ok
private def t730 : ShortTree := (PL 6 1)
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T,T] t730 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t730
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [T] t691 = true := checkShortTree_node_of h692_ok t693_ok t730_ok
private def t671 : ShortTree := SN none t672 t691
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_2685 3 T [] t671 = true := checkShortTree_node_of rfl t672_ok t691_ok
private theorem st_2685_ok : ∃ st mv, certSigmaS10Tbl.get 2685 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2685) (mv := MF 3 T (LS (SW 3386 3 0 1 2 [7,8,9,1,0,2,3,6,4,5])) t671) rfl (checkSigmaMove_freeze_of rfl rfl t671_ok)

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 3389 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 9 1) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SL (DF 5)) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 1)) (PL 5 1))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2686 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 3390 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 1) (PL 9 1))) PF) PF))) (PL 9 1))) (PL 5 1)) (PL 5 1))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2687 sl1 = true := rfl

private def st_2688 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h733 : HereWit := (DF 2)
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_2688 2 [F] h733 = true := rfl
private def t734 : ShortTree := (PR 2 2)
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [F,F] t734 = true := rfl
private def h736 : HereWit := (DF 6)
private theorem h736_ok : checkHereWit certSigmaS10Tbl st_2688 2 [T,F] h736 = true := rfl
private def t737 : ShortTree := (PR 6 0)
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [F,T,F] t737 = true := rfl
private def h739 : HereWit := (DF 6)
private theorem h739_ok : checkHereWit certSigmaS10Tbl st_2688 2 [T,T,F] h739 = true := rfl
private def h741 : HereWit := (DF 6)
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_2688 2 [F,T,T,F] h741 = true := rfl
private def t742 : ShortTree := (SN (some (DF 2)) PF (SN (some (HS (SW 3392 0 1 0 0 [0,6,2,1,3,7,4,5]))) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 3393 0 1 0 0 [0,6,2,1,3,7,4,5])))) PF) PF)) PF)))
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [F,F,T,T,F] t742 = true := rfl
private def t743 : ShortTree := (PR 6 0)
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [T,F,T,T,F] t743 = true := rfl
private def t740 : ShortTree := SN (some h741) t742 t743
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [F,T,T,F] t740 = true := checkShortTree_node_of h741_ok t742_ok t743_ok
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [T,T,T,F] t744 = true := rfl
private def t738 : ShortTree := SN (some h739) t740 t744
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [T,T,F] t738 = true := checkShortTree_node_of h739_ok t740_ok t744_ok
private def t735 : ShortTree := SN (some h736) t737 t738
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [T,F] t735 = true := checkShortTree_node_of h736_ok t737_ok t738_ok
private def t732 : ShortTree := SN (some h733) t734 t735
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [F] t732 = true := checkShortTree_node_of h733_ok t734_ok t735_ok
private def t745 : ShortTree := (PR 6 0)
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [T] t745 = true := rfl
private def t731 : ShortTree := SN none t732 t745
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2688 2 F [] t731 = true := checkShortTree_node_of rfl t732_ok t745_ok
private theorem st_2688_ok : ∃ st mv, certSigmaS10Tbl.get 2688 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2688) (mv := MF 2 F (LS (SW 3391 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) t731) rfl (checkSigmaMove_freeze_of rfl rfl t731_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LS (SW 3394 1 0 0 0 [4,5,7,8,6,0,1,2,3])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (PL 8 1))) PF) PF))) (PL 8 1))) (PL 4 0)) (PL 4 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2689 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 3395 1 0 0 0 [4,5,7,8,6,0,1,2,3])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 8 1) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 7 1) (PL 5 0))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2690 sl3 = true := rfl

private def st_2691 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F])] 3)
private def t746 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 6)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3397 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PR 7 0) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 3398 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF))) (PR 7 0)) PF))) (PR 7 0))
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_2691 2 F [] t746 = true := rfl
private theorem st_2691_ok : ∃ st mv, certSigmaS10Tbl.get 2691 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2691) (mv := MF 2 F (LS (SW 3396 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t746) rfl (checkSigmaMove_freeze_of rfl rfl t746_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 3399 1 0 0 0 [4,5,7,6,0,1,3,2])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 5 0) (PL 4 0))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2692 sl4 = true := rfl

private def st_2693 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h749 : HereWit := (DF 2)
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_2693 2 [F] h749 = true := rfl
private def t750 : ShortTree := (PR 2 2)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [F,F] t750 = true := rfl
private def h752 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h752_ok : checkHereWit certSigmaS10Tbl st_2693 2 [T,F] h752 = true := rfl
private def t753 : ShortTree := (PR 9 1)
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [F,T,F] t753 = true := rfl
private def h755 : HereWit := (DF 6)
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_2693 2 [T,T,F] h755 = true := rfl
private def h757 : HereWit := (DF 9)
private theorem h757_ok : checkHereWit certSigmaS10Tbl st_2693 2 [F,T,T,F] h757 = true := rfl
private def t758 : ShortTree := (SN (some (DF 2)) PF (SN (some (HS (SW 2747 1 0 0 0 [3,8,5,6,4,0,7,1,2]))) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 2748 1 0 0 0 [3,8,5,6,4,0,7,1,2])))) PF) PF)) PF)))
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [F,F,T,T,F] t758 = true := rfl
private def t759 : ShortTree := (PR 9 1)
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [T,F,T,T,F] t759 = true := rfl
private def t756 : ShortTree := SN (some h757) t758 t759
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [F,T,T,F] t756 = true := checkShortTree_node_of h757_ok t758_ok t759_ok
private def t760 : ShortTree := PF
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [T,T,T,F] t760 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t760
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [T,T,F] t754 = true := checkShortTree_node_of h755_ok t756_ok t760_ok
private def t751 : ShortTree := SN (some h752) t753 t754
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [T,F] t751 = true := checkShortTree_node_of h752_ok t753_ok t754_ok
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [F] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t761 : ShortTree := (PR 9 1)
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [T] t761 = true := rfl
private def t747 : ShortTree := SN none t748 t761
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2693 2 F [] t747 = true := checkShortTree_node_of rfl t748_ok t761_ok
private theorem st_2693_ok : ∃ st mv, certSigmaS10Tbl.get 2693 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2693) (mv := MF 2 F (LS (SW 3400 0 2 1 0 [0,1,2,7,9,8,3,4,6,5])) t747) rfl (checkSigmaMove_freeze_of rfl rfl t747_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 3401 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (PL 7 1))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2694 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 1 T (LS (SW 3402 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 6 1) (PL 4 0))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2695 sl6 = true := rfl

private def st_2696 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def t762 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 3404 0 0 0 0 [4,0,1,3,2]))) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2708 0 0 0 0 [4,0,1,3,2])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_2696 1 F [] t762 = true := rfl
private theorem st_2696_ok : ∃ st mv, certSigmaS10Tbl.get 2696 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2696) (mv := MF 1 F (LS (SW 3403 1 0 0 0 [4,5,7,6,0,3,1,2])) t762) rfl (checkSigmaMove_freeze_of rfl rfl t762_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 3405 0 0 0 0 [0,1,2,3,4])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 4 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 2 0) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2697 sl7 = true := rfl

private def st_2698 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def t764 : ShortTree := (PL 9 1)
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_2698 2 T [F] t764 = true := rfl
private def h766 : HereWit := (DF 9)
private theorem h766_ok : checkHereWit certSigmaS10Tbl st_2698 2 [T] h766 = true := rfl
private def h768 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h768_ok : checkHereWit certSigmaS10Tbl st_2698 2 [T,F] h768 = true := rfl
private def t769 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 9)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 2)) PF (SN (some (DF 6)) (PL 6 1) (SN (some (DF 9)) (SL (HS (SW 3407 0 1 0 0 [7,0,2,1,8,3,4,6,5]))) PF))) PF) PF))) (PL 9 1)))
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_2698 2 T [T,F,F] t769 = true := rfl
private def t770 : ShortTree := (PL 6 1)
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_2698 2 T [T,F,T] t770 = true := rfl
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_2698 2 T [T,F] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t771 : ShortTree := (PL 6 1)
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_2698 2 T [T,T] t771 = true := rfl
private def t765 : ShortTree := SN (some h766) t767 t771
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_2698 2 T [T] t765 = true := checkShortTree_node_of h766_ok t767_ok t771_ok
private def t763 : ShortTree := SN none t764 t765
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_2698 2 T [] t763 = true := checkShortTree_node_of rfl t764_ok t765_ok
private theorem st_2698_ok : ∃ st mv, certSigmaS10Tbl.get 2698 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2698) (mv := MF 2 T (LS (SW 3406 0 2 1 0 [0,1,2,7,9,8,3,4,6,5])) t763) rfl (checkSigmaMove_freeze_of rfl rfl t763_ok)

private def st_2699 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t772 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 3409 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) (PL 7 1))) (PL 4 0)) (PL 4 0)))
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_2699 1 T [] t772 = true := rfl
private theorem st_2699_ok : ∃ st mv, certSigmaS10Tbl.get 2699 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2699) (mv := MF 1 T (LS (SW 3408 0 1 0 0 [0,1,2,3,4,5,6,7])) t772) rfl (checkSigmaMove_freeze_of rfl rfl t772_ok)

private def sl8 : List SigmaMove := [
  (MF 1 F (LS (SW 3410 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 3411 0 0 0 0 [4,0,3,1,2]))) (PR 4 0) (PR 6 1))) PF) (PR 3 2))) (PR 4 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2700 sl8 = true := rfl

private def st_2701 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h775 : HereWit := (DF 2)
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_2701 3 [F] h775 = true := rfl
private def t776 : ShortTree := (PL 2 1)
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,F] t776 = true := rfl
private def h778 : HereWit := (DF 6)
private theorem h778_ok : checkHereWit certSigmaS10Tbl st_2701 3 [F,T] h778 = true := rfl
private def t779 : ShortTree := (PL 6 1)
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,F] t779 = true := rfl
private def h781 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_2701 3 [F,T,T] h781 = true := rfl
private def h783 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h783_ok : checkHereWit certSigmaS10Tbl st_2701 3 [F,T,T,F] h783 = true := rfl
private def h785 : HereWit := (DF 2)
private theorem h785_ok : checkHereWit certSigmaS10Tbl st_2701 3 [F,T,T,F,F] h785 = true := rfl
private def t786 : ShortTree := PF
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,F,F,F] t786 = true := rfl
private def h788 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(DR 7),(DR 0)]))
private theorem h788_ok : checkHereWit certSigmaS10Tbl st_2701 3 [F,T,T,F,F,T] h788 = true := rfl
private def t789 : ShortTree := (SN (some (DF 6)) (PL 6 1) (PL 2 1))
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,F,F,T,F] t789 = true := rfl
private def t790 : ShortTree := (PL 2 1)
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,F,F,T,T] t790 = true := rfl
private def t787 : ShortTree := SN (some h788) t789 t790
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,F,F,T] t787 = true := checkShortTree_node_of h788_ok t789_ok t790_ok
private def t784 : ShortTree := SN (some h785) t786 t787
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,F,F] t784 = true := checkShortTree_node_of h785_ok t786_ok t787_ok
private def t791 : ShortTree := PF
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,F,T] t791 = true := rfl
private def t782 : ShortTree := SN (some h783) t784 t791
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t791_ok
private def t792 : ShortTree := PF
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T,T] t792 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t792
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T,T] t780 = true := checkShortTree_node_of h781_ok t782_ok t792_ok
private def t777 : ShortTree := SN (some h778) t779 t780
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F,T] t777 = true := checkShortTree_node_of h778_ok t779_ok t780_ok
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [F] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def h794 : HereWit := (HS (SW 3796 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T] h794 = true := rfl
private def h796 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h796_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F] h796 = true := rfl
private def h798 : HereWit := (DF 2)
private theorem h798_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F] h798 = true := rfl
private def t799 : ShortTree := PF
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,F] t799 = true := rfl
private def h801 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h801_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T] h801 = true := rfl
private def h803 : HereWit := (DF 2)
private theorem h803_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,F] h803 = true := rfl
private def t804 : ShortTree := (PL 2 1)
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,F] t804 = true := rfl
private def h806 : HereWit := (DF 2)
private theorem h806_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,F,T] h806 = true := rfl
private def t807 : ShortTree := PF
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,T,F] t807 = true := rfl
private def h809 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h809_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,F,T,T] h809 = true := rfl
private def h811 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h811_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,F,T,T,F] h811 = true := rfl
private def t812 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 6)) (PL 6 1) (SN (some (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (HS (SW 2702 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF)))
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,T,T,F,F] t812 = true := rfl
private def t813 : ShortTree := PF
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,T,T,F,T] t813 = true := rfl
private def t810 : ShortTree := SN (some h811) t812 t813
private theorem t810_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,T,T,F] t810 = true := checkShortTree_node_of h811_ok t812_ok t813_ok
private def t814 : ShortTree := PF
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,T,T,T] t814 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t814
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,T,T] t808 = true := checkShortTree_node_of h809_ok t810_ok t814_ok
private def t805 : ShortTree := SN (some h806) t807 t808
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F,T] t805 = true := checkShortTree_node_of h806_ok t807_ok t808_ok
private def t802 : ShortTree := SN (some h803) t804 t805
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,F] t802 = true := checkShortTree_node_of h803_ok t804_ok t805_ok
private def h816 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h816_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,T] h816 = true := rfl
private def h818 : HereWit := (HS (SW 2703 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))
private theorem h818_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,T,F] h818 = true := rfl
private def h820 : HereWit := (DF 2)
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,T,F,F] h820 = true := rfl
private def t821 : ShortTree := PF
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,F,F] t821 = true := rfl
private def h823 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h823_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,T,F,F,T] h823 = true := rfl
private def h825 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h825_ok : checkHereWit certSigmaS10Tbl st_2701 3 [T,F,F,T,T,F,F,T,F] h825 = true := rfl
private def t826 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))) (SL (DF 2)) (PL 2 1)))
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,F,T,F,F] t826 = true := rfl
private def t827 : ShortTree := PF
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,F,T,F,T] t827 = true := rfl
private def t824 : ShortTree := SN (some h825) t826 t827
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,F,T,F] t824 = true := checkShortTree_node_of h825_ok t826_ok t827_ok
private def t828 : ShortTree := PF
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,F,T,T] t828 = true := rfl
private def t822 : ShortTree := SN (some h823) t824 t828
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,F,T] t822 = true := checkShortTree_node_of h823_ok t824_ok t828_ok
private def t819 : ShortTree := SN (some h820) t821 t822
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,F] t819 = true := checkShortTree_node_of h820_ok t821_ok t822_ok
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F,T] t829 = true := rfl
private def t817 : ShortTree := SN (some h818) t819 t829
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,F] t817 = true := checkShortTree_node_of h818_ok t819_ok t829_ok
private def t830 : ShortTree := PF
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T,T] t830 = true := rfl
private def t815 : ShortTree := SN (some h816) t817 t830
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T,T] t815 = true := checkShortTree_node_of h816_ok t817_ok t830_ok
private def t800 : ShortTree := SN (some h801) t802 t815
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F,T] t800 = true := checkShortTree_node_of h801_ok t802_ok t815_ok
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,F] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t831 : ShortTree := (PL 6 1)
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F,T] t831 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t831
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,F] t795 = true := checkShortTree_node_of h796_ok t797_ok t831_ok
private def t832 : ShortTree := (PL 6 1)
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T,T] t832 = true := rfl
private def t793 : ShortTree := SN (some h794) t795 t832
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [T] t793 = true := checkShortTree_node_of h794_ok t795_ok t832_ok
private def t773 : ShortTree := SN none t774 t793
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_2701 3 T [] t773 = true := checkShortTree_node_of rfl t774_ok t793_ok
private theorem st_2701_ok : ∃ st mv, certSigmaS10Tbl.get 2701 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2701) (mv := MF 3 T (LS (SW 3412 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) t773) rfl (checkSigmaMove_freeze_of rfl rfl t773_ok)

private def sl9 : List SigmaMove := [
  (MF 2 T (LS (SW 3413 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 9 1) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SL (DF 5)) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 1)) (PL 5 1))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2702 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 2 T (LS (SW 3414 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 1) (PL 9 1))) PF) PF))) (PL 9 1))) (PL 5 1)) (PL 5 1))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2703 sl10 = true := rfl

private def st_2704 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h835 : HereWit := (DF 3)
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_2704 2 [F] h835 = true := rfl
private def t836 : ShortTree := (PR 3 2)
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [F,F] t836 = true := rfl
private def h838 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h838_ok : checkHereWit certSigmaS10Tbl st_2704 2 [T,F] h838 = true := rfl
private def t839 : ShortTree := (PR 9 1)
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [F,T,F] t839 = true := rfl
private def h841 : HereWit := (DF 6)
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_2704 2 [T,T,F] h841 = true := rfl
private def h843 : HereWit := (DF 9)
private theorem h843_ok : checkHereWit certSigmaS10Tbl st_2704 2 [F,T,T,F] h843 = true := rfl
private def t844 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2689 1 0 0 0 [4,8,5,6,0,7,2,1,3]))) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 2690 1 0 0 0 [4,8,5,6,0,7,2,1,3])))) PF) PF)) PF)))
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [F,F,T,T,F] t844 = true := rfl
private def t845 : ShortTree := (PR 9 1)
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [T,F,T,T,F] t845 = true := rfl
private def t842 : ShortTree := SN (some h843) t844 t845
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [F,T,T,F] t842 = true := checkShortTree_node_of h843_ok t844_ok t845_ok
private def t846 : ShortTree := PF
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [T,T,T,F] t846 = true := rfl
private def t840 : ShortTree := SN (some h841) t842 t846
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [T,T,F] t840 = true := checkShortTree_node_of h841_ok t842_ok t846_ok
private def t837 : ShortTree := SN (some h838) t839 t840
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [T,F] t837 = true := checkShortTree_node_of h838_ok t839_ok t840_ok
private def t834 : ShortTree := SN (some h835) t836 t837
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [F] t834 = true := checkShortTree_node_of h835_ok t836_ok t837_ok
private def t847 : ShortTree := (PR 9 1)
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [T] t847 = true := rfl
private def t833 : ShortTree := SN none t834 t847
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_2704 2 F [] t833 = true := checkShortTree_node_of rfl t834_ok t847_ok
private theorem st_2704_ok : ∃ st mv, certSigmaS10Tbl.get 2704 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2704) (mv := MF 2 F (LS (SW 3415 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t833) rfl (checkSigmaMove_freeze_of rfl rfl t833_ok)

private def sl11 : List SigmaMove := [
  (MF 1 T (LS (SW 3416 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (PL 7 1))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2705 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 1 T (LS (SW 3417 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 6 1) (PL 4 0))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 2706 sl12 = true := rfl

private def st_2707 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t848 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 3411 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) (PL 7 1))) (PL 4 0)) (PL 4 0)))
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_2707 1 T [] t848 = true := rfl
private theorem st_2707_ok : ∃ st mv, certSigmaS10Tbl.get 2707 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2707) (mv := MF 1 T (LS (SW 3418 0 1 0 0 [0,1,2,3,4,5,6,7])) t848) rfl (checkSigmaMove_freeze_of rfl rfl t848_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 3419 0 0 0 0 [0,1,2,3,4])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 1) (PL 4 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 2708 sl13 = true := rfl

private def st_2709 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def t850 : ShortTree := (PL 9 1)
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_2709 2 T [F] t850 = true := rfl
private def h852 : HereWit := (DF 9)
private theorem h852_ok : checkHereWit certSigmaS10Tbl st_2709 2 [T] h852 = true := rfl
private def h854 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h854_ok : checkHereWit certSigmaS10Tbl st_2709 2 [T,F] h854 = true := rfl
private def t855 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 6)) (PL 6 1) (SN (some (DF 9)) (SL (HS (SW 3398 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF))) PF) PF))) (PL 9 1)))
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_2709 2 T [T,F,F] t855 = true := rfl
private def t856 : ShortTree := (PL 6 1)
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_2709 2 T [T,F,T] t856 = true := rfl
private def t853 : ShortTree := SN (some h854) t855 t856
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_2709 2 T [T,F] t853 = true := checkShortTree_node_of h854_ok t855_ok t856_ok
private def t857 : ShortTree := (PL 6 1)
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_2709 2 T [T,T] t857 = true := rfl
private def t851 : ShortTree := SN (some h852) t853 t857
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_2709 2 T [T] t851 = true := checkShortTree_node_of h852_ok t853_ok t857_ok
private def t849 : ShortTree := SN none t850 t851
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_2709 2 T [] t849 = true := checkShortTree_node_of rfl t850_ok t851_ok
private theorem st_2709_ok : ∃ st mv, certSigmaS10Tbl.get 2709 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2709) (mv := MF 2 T (LS (SW 3420 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t849) rfl (checkSigmaMove_freeze_of rfl rfl t849_ok)

private def sl14 : List SigmaMove := [
  (MF 1 F (LS (SW 3421 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 3411 0 0 0 0 [4,0,3,1,2]))) (PR 5 0) (PR 4 0))) PF) (PR 3 2))) (PR 4 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 2710 sl14 = true := rfl

private def st_2711 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h860 : HereWit := (DF 2)
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_2711 3 [F] h860 = true := rfl
private def t861 : ShortTree := (PL 2 1)
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,F] t861 = true := rfl
private def h863 : HereWit := (DF 5)
private theorem h863_ok : checkHereWit certSigmaS10Tbl st_2711 3 [F,T] h863 = true := rfl
private def t864 : ShortTree := (PL 5 1)
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,F] t864 = true := rfl
private def h866_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F]] [] [T]),(SF [1] [] [F,T,T,F] [T,F,T,T,F]),(SF [2] [] [F,T,T,F] [T,F,T,T,F])] 7)
private def d867_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d867_tl_ok : checkDesubChildren certSigmaS10Tbl h866_st A0 1 F 3 d867_tl = true := rfl
private def d868_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d868_tl_ok : checkDesubChildren certSigmaS10Tbl h866_st (A0.setP 1 2) 0 T 5 d868_tl = true := rfl
private def d869 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d869_ok : checkDesubTree certSigmaS10Tbl h866_st ((A0.setP 1 2).setS 0 4) d869 = true := rfl
private def d868_l4 : List DesubTree := d869 :: d868_tl
private theorem d868_l4_ok : checkDesubChildren certSigmaS10Tbl h866_st (A0.setP 1 2) 0 T 4 d868_l4 = true := checkDesubChildren_cons_of d869_ok d868_tl_ok
private def d870 : DesubTree := (DG 0 1)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl h866_st ((A0.setP 1 2).setS 0 3) d870 = true := rfl
private def d868_l3 : List DesubTree := d870 :: d868_l4
private theorem d868_l3_ok : checkDesubChildren certSigmaS10Tbl h866_st (A0.setP 1 2) 0 T 3 d868_l3 = true := checkDesubChildren_cons_of d870_ok d868_l4_ok
private def d871 : DesubTree := (DG 0 1)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl h866_st ((A0.setP 1 2).setS 0 2) d871 = true := rfl
private def d868_l2 : List DesubTree := d871 :: d868_l3
private theorem d868_l2_ok : checkDesubChildren certSigmaS10Tbl h866_st (A0.setP 1 2) 0 T 2 d868_l2 = true := checkDesubChildren_cons_of d871_ok d868_l3_ok
private def d872 : DesubTree := (DG 0 1)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl h866_st ((A0.setP 1 2).setS 0 1) d872 = true := rfl
private def d868_l1 : List DesubTree := d872 :: d868_l2
private theorem d868_l1_ok : checkDesubChildren certSigmaS10Tbl h866_st (A0.setP 1 2) 0 T 1 d868_l1 = true := checkDesubChildren_cons_of d872_ok d868_l2_ok
private def d873 : DesubTree := (DG 0 1)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl h866_st ((A0.setP 1 2).setS 0 0) d873 = true := rfl
private def d868_l0 : List DesubTree := d873 :: d868_l1
private theorem d868_l0_ok : checkDesubChildren certSigmaS10Tbl h866_st (A0.setP 1 2) 0 T 0 d868_l0 = true := checkDesubChildren_cons_of d873_ok d868_l1_ok
private def d868 : DesubTree := BS 0 d868_l0
private theorem d868_ok : checkDesubTree certSigmaS10Tbl h866_st (A0.setP 1 2) d868 = true := checkDesubTree_branchS_of rfl d868_l0_ok
private def d867_l2 : List DesubTree := d868 :: d867_tl
private theorem d867_l2_ok : checkDesubChildren certSigmaS10Tbl h866_st A0 1 F 2 d867_l2 = true := checkDesubChildren_cons_of d868_ok d867_tl_ok
private def d874 : DesubTree := (DR 3)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl h866_st (A0.setP 1 1) d874 = true := rfl
private def d867_l1 : List DesubTree := d874 :: d867_l2
private theorem d867_l1_ok : checkDesubChildren certSigmaS10Tbl h866_st A0 1 F 1 d867_l1 = true := checkDesubChildren_cons_of d874_ok d867_l2_ok
private def d875 : DesubTree := (DR 3)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl h866_st (A0.setP 1 0) d875 = true := rfl
private def d867_l0 : List DesubTree := d875 :: d867_l1
private theorem d867_l0_ok : checkDesubChildren certSigmaS10Tbl h866_st A0 1 F 0 d867_l0 = true := checkDesubChildren_cons_of d875_ok d867_l1_ok
private def d867 : DesubTree := BP 1 d867_l0
private theorem d867_ok : checkDesubTree certSigmaS10Tbl h866_st A0 d867 = true := checkDesubTree_branchP_of rfl d867_l0_ok
private def h866 : HereWit := HD d867
private theorem h866_ok : checkHereWit certSigmaS10Tbl st_2711 3 [F,T,T] h866 = true := checkHereWit_deadDesub_of (st' := h866_st) rfl d867_ok
private def h877_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T]),(SF [1] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F])] 7)
private def d878_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d878_tl_ok : checkDesubChildren certSigmaS10Tbl h877_st A0 1 F 3 d878_tl = true := rfl
private def d879_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS10Tbl h877_st (A0.setP 1 2) 0 T 5 d879_tl = true := rfl
private def d880 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d880_ok : checkDesubTree certSigmaS10Tbl h877_st ((A0.setP 1 2).setS 0 4) d880 = true := rfl
private def d879_l4 : List DesubTree := d880 :: d879_tl
private theorem d879_l4_ok : checkDesubChildren certSigmaS10Tbl h877_st (A0.setP 1 2) 0 T 4 d879_l4 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d881 : DesubTree := (DG 0 1)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl h877_st ((A0.setP 1 2).setS 0 3) d881 = true := rfl
private def d879_l3 : List DesubTree := d881 :: d879_l4
private theorem d879_l3_ok : checkDesubChildren certSigmaS10Tbl h877_st (A0.setP 1 2) 0 T 3 d879_l3 = true := checkDesubChildren_cons_of d881_ok d879_l4_ok
private def d882 : DesubTree := (DG 0 1)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl h877_st ((A0.setP 1 2).setS 0 2) d882 = true := rfl
private def d879_l2 : List DesubTree := d882 :: d879_l3
private theorem d879_l2_ok : checkDesubChildren certSigmaS10Tbl h877_st (A0.setP 1 2) 0 T 2 d879_l2 = true := checkDesubChildren_cons_of d882_ok d879_l3_ok
private def d883 : DesubTree := (DG 0 1)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl h877_st ((A0.setP 1 2).setS 0 1) d883 = true := rfl
private def d879_l1 : List DesubTree := d883 :: d879_l2
private theorem d879_l1_ok : checkDesubChildren certSigmaS10Tbl h877_st (A0.setP 1 2) 0 T 1 d879_l1 = true := checkDesubChildren_cons_of d883_ok d879_l2_ok
private def d884 : DesubTree := (DG 0 1)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl h877_st ((A0.setP 1 2).setS 0 0) d884 = true := rfl
private def d879_l0 : List DesubTree := d884 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS10Tbl h877_st (A0.setP 1 2) 0 T 0 d879_l0 = true := checkDesubChildren_cons_of d884_ok d879_l1_ok
private def d879 : DesubTree := BS 0 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS10Tbl h877_st (A0.setP 1 2) d879 = true := checkDesubTree_branchS_of rfl d879_l0_ok
private def d878_l2 : List DesubTree := d879 :: d878_tl
private theorem d878_l2_ok : checkDesubChildren certSigmaS10Tbl h877_st A0 1 F 2 d878_l2 = true := checkDesubChildren_cons_of d879_ok d878_tl_ok
private def d885 : DesubTree := (DR 3)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl h877_st (A0.setP 1 1) d885 = true := rfl
private def d878_l1 : List DesubTree := d885 :: d878_l2
private theorem d878_l1_ok : checkDesubChildren certSigmaS10Tbl h877_st A0 1 F 1 d878_l1 = true := checkDesubChildren_cons_of d885_ok d878_l2_ok
private def d886 : DesubTree := (DR 3)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl h877_st (A0.setP 1 0) d886 = true := rfl
private def d878_l0 : List DesubTree := d886 :: d878_l1
private theorem d878_l0_ok : checkDesubChildren certSigmaS10Tbl h877_st A0 1 F 0 d878_l0 = true := checkDesubChildren_cons_of d886_ok d878_l1_ok
private def d878 : DesubTree := BP 1 d878_l0
private theorem d878_ok : checkDesubTree certSigmaS10Tbl h877_st A0 d878 = true := checkDesubTree_branchP_of rfl d878_l0_ok
private def h877 : HereWit := HD d878
private theorem h877_ok : checkHereWit certSigmaS10Tbl st_2711 3 [F,T,T,F] h877 = true := checkHereWit_deadDesub_of (st' := h877_st) rfl d878_ok
private def h888 : HereWit := (DF 2)
private theorem h888_ok : checkHereWit certSigmaS10Tbl st_2711 3 [F,T,T,F,F] h888 = true := rfl
private def t889 : ShortTree := PF
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,F,F,F] t889 = true := rfl
private def h891_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F])] 7)
private def d892_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d892_tl_ok : checkDesubChildren certSigmaS10Tbl h891_st A0 1 F 3 d892_tl = true := rfl
private def d893_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d893_tl_ok : checkDesubChildren certSigmaS10Tbl h891_st (A0.setP 1 2) 0 T 5 d893_tl = true := rfl
private def d894 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d894_ok : checkDesubTree certSigmaS10Tbl h891_st ((A0.setP 1 2).setS 0 4) d894 = true := rfl
private def d893_l4 : List DesubTree := d894 :: d893_tl
private theorem d893_l4_ok : checkDesubChildren certSigmaS10Tbl h891_st (A0.setP 1 2) 0 T 4 d893_l4 = true := checkDesubChildren_cons_of d894_ok d893_tl_ok
private def d895 : DesubTree := (DG 0 1)
private theorem d895_ok : checkDesubTree certSigmaS10Tbl h891_st ((A0.setP 1 2).setS 0 3) d895 = true := rfl
private def d893_l3 : List DesubTree := d895 :: d893_l4
private theorem d893_l3_ok : checkDesubChildren certSigmaS10Tbl h891_st (A0.setP 1 2) 0 T 3 d893_l3 = true := checkDesubChildren_cons_of d895_ok d893_l4_ok
private def d896 : DesubTree := (DG 0 1)
private theorem d896_ok : checkDesubTree certSigmaS10Tbl h891_st ((A0.setP 1 2).setS 0 2) d896 = true := rfl
private def d893_l2 : List DesubTree := d896 :: d893_l3
private theorem d893_l2_ok : checkDesubChildren certSigmaS10Tbl h891_st (A0.setP 1 2) 0 T 2 d893_l2 = true := checkDesubChildren_cons_of d896_ok d893_l3_ok
private def d897 : DesubTree := (DG 0 1)
private theorem d897_ok : checkDesubTree certSigmaS10Tbl h891_st ((A0.setP 1 2).setS 0 1) d897 = true := rfl
private def d893_l1 : List DesubTree := d897 :: d893_l2
private theorem d893_l1_ok : checkDesubChildren certSigmaS10Tbl h891_st (A0.setP 1 2) 0 T 1 d893_l1 = true := checkDesubChildren_cons_of d897_ok d893_l2_ok
private def d898 : DesubTree := (DG 0 1)
private theorem d898_ok : checkDesubTree certSigmaS10Tbl h891_st ((A0.setP 1 2).setS 0 0) d898 = true := rfl
private def d893_l0 : List DesubTree := d898 :: d893_l1
private theorem d893_l0_ok : checkDesubChildren certSigmaS10Tbl h891_st (A0.setP 1 2) 0 T 0 d893_l0 = true := checkDesubChildren_cons_of d898_ok d893_l1_ok
private def d893 : DesubTree := BS 0 d893_l0
private theorem d893_ok : checkDesubTree certSigmaS10Tbl h891_st (A0.setP 1 2) d893 = true := checkDesubTree_branchS_of rfl d893_l0_ok
private def d892_l2 : List DesubTree := d893 :: d892_tl
private theorem d892_l2_ok : checkDesubChildren certSigmaS10Tbl h891_st A0 1 F 2 d892_l2 = true := checkDesubChildren_cons_of d893_ok d892_tl_ok
private def d899 : DesubTree := (DR 3)
private theorem d899_ok : checkDesubTree certSigmaS10Tbl h891_st (A0.setP 1 1) d899 = true := rfl
private def d892_l1 : List DesubTree := d899 :: d892_l2
private theorem d892_l1_ok : checkDesubChildren certSigmaS10Tbl h891_st A0 1 F 1 d892_l1 = true := checkDesubChildren_cons_of d899_ok d892_l2_ok
private def d900 : DesubTree := (DR 3)
private theorem d900_ok : checkDesubTree certSigmaS10Tbl h891_st (A0.setP 1 0) d900 = true := rfl
private def d892_l0 : List DesubTree := d900 :: d892_l1
private theorem d892_l0_ok : checkDesubChildren certSigmaS10Tbl h891_st A0 1 F 0 d892_l0 = true := checkDesubChildren_cons_of d900_ok d892_l1_ok
private def d892 : DesubTree := BP 1 d892_l0
private theorem d892_ok : checkDesubTree certSigmaS10Tbl h891_st A0 d892 = true := checkDesubTree_branchP_of rfl d892_l0_ok
private def h891 : HereWit := HD d892
private theorem h891_ok : checkHereWit certSigmaS10Tbl st_2711 3 [F,T,T,F,F,T] h891 = true := checkHereWit_deadDesub_of (st' := h891_st) rfl d892_ok
private def t901 : ShortTree := (SN (some (DF 5)) (PL 5 1) (PL 2 1))
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,F,F,T,F] t901 = true := rfl
private def t902 : ShortTree := (PL 2 1)
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,F,F,T,T] t902 = true := rfl
private def t890 : ShortTree := SN (some h891) t901 t902
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,F,F,T] t890 = true := checkShortTree_node_of h891_ok t901_ok t902_ok
private def t887 : ShortTree := SN (some h888) t889 t890
private theorem t887_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,F,F] t887 = true := checkShortTree_node_of h888_ok t889_ok t890_ok
private def t903 : ShortTree := PF
private theorem t903_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,F,T] t903 = true := rfl
private def t876 : ShortTree := SN (some h877) t887 t903
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,F] t876 = true := checkShortTree_node_of h877_ok t887_ok t903_ok
private def t904 : ShortTree := PF
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T,T] t904 = true := rfl
private def t865 : ShortTree := SN (some h866) t876 t904
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T,T] t865 = true := checkShortTree_node_of h866_ok t876_ok t904_ok
private def t862 : ShortTree := SN (some h863) t864 t865
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F,T] t862 = true := checkShortTree_node_of h863_ok t864_ok t865_ok
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [F] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def h906 : HereWit := (HS (SW 3742 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h906_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T] h906 = true := rfl
private def h908_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [2] [] [T,F,F] [T,T,F,F])] 7)
private def d909_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d909_tl_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 1 F 3 d909_tl = true := rfl
private def d910_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d910_tl_ok : checkDesubChildren certSigmaS10Tbl h908_st (A0.setP 1 2) 0 T 5 d910_tl = true := rfl
private def d911 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d911_ok : checkDesubTree certSigmaS10Tbl h908_st ((A0.setP 1 2).setS 0 4) d911 = true := rfl
private def d910_l4 : List DesubTree := d911 :: d910_tl
private theorem d910_l4_ok : checkDesubChildren certSigmaS10Tbl h908_st (A0.setP 1 2) 0 T 4 d910_l4 = true := checkDesubChildren_cons_of d911_ok d910_tl_ok
private def d912 : DesubTree := (DG 0 1)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl h908_st ((A0.setP 1 2).setS 0 3) d912 = true := rfl
private def d910_l3 : List DesubTree := d912 :: d910_l4
private theorem d910_l3_ok : checkDesubChildren certSigmaS10Tbl h908_st (A0.setP 1 2) 0 T 3 d910_l3 = true := checkDesubChildren_cons_of d912_ok d910_l4_ok
private def d913 : DesubTree := (DG 0 1)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl h908_st ((A0.setP 1 2).setS 0 2) d913 = true := rfl
private def d910_l2 : List DesubTree := d913 :: d910_l3
private theorem d910_l2_ok : checkDesubChildren certSigmaS10Tbl h908_st (A0.setP 1 2) 0 T 2 d910_l2 = true := checkDesubChildren_cons_of d913_ok d910_l3_ok
private def d914 : DesubTree := (DG 0 1)
private theorem d914_ok : checkDesubTree certSigmaS10Tbl h908_st ((A0.setP 1 2).setS 0 1) d914 = true := rfl
private def d910_l1 : List DesubTree := d914 :: d910_l2
private theorem d910_l1_ok : checkDesubChildren certSigmaS10Tbl h908_st (A0.setP 1 2) 0 T 1 d910_l1 = true := checkDesubChildren_cons_of d914_ok d910_l2_ok
private def d915 : DesubTree := (DG 0 1)
private theorem d915_ok : checkDesubTree certSigmaS10Tbl h908_st ((A0.setP 1 2).setS 0 0) d915 = true := rfl
private def d910_l0 : List DesubTree := d915 :: d910_l1
private theorem d910_l0_ok : checkDesubChildren certSigmaS10Tbl h908_st (A0.setP 1 2) 0 T 0 d910_l0 = true := checkDesubChildren_cons_of d915_ok d910_l1_ok
private def d910 : DesubTree := BS 0 d910_l0
private theorem d910_ok : checkDesubTree certSigmaS10Tbl h908_st (A0.setP 1 2) d910 = true := checkDesubTree_branchS_of rfl d910_l0_ok
private def d909_l2 : List DesubTree := d910 :: d909_tl
private theorem d909_l2_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 1 F 2 d909_l2 = true := checkDesubChildren_cons_of d910_ok d909_tl_ok
private def d916 : DesubTree := (DR 3)
private theorem d916_ok : checkDesubTree certSigmaS10Tbl h908_st (A0.setP 1 1) d916 = true := rfl
private def d909_l1 : List DesubTree := d916 :: d909_l2
private theorem d909_l1_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 1 F 1 d909_l1 = true := checkDesubChildren_cons_of d916_ok d909_l2_ok
private def d917 : DesubTree := (DR 3)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl h908_st (A0.setP 1 0) d917 = true := rfl
private def d909_l0 : List DesubTree := d917 :: d909_l1
private theorem d909_l0_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 1 F 0 d909_l0 = true := checkDesubChildren_cons_of d917_ok d909_l1_ok
private def d909 : DesubTree := BP 1 d909_l0
private theorem d909_ok : checkDesubTree certSigmaS10Tbl h908_st A0 d909 = true := checkDesubTree_branchP_of rfl d909_l0_ok
private def h908 : HereWit := HD d909
private theorem h908_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F] h908 = true := checkHereWit_deadDesub_of (st' := h908_st) rfl d909_ok
private def h919 : HereWit := (DF 2)
private theorem h919_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F] h919 = true := rfl
private def t920 : ShortTree := PF
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,F] t920 = true := rfl
private def h922_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T]),(SF [1] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [2] [] [T,F,F,T,F] [T,T,F,F,T,F])] 7)
private def d923_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d923_tl_ok : checkDesubChildren certSigmaS10Tbl h922_st A0 1 F 3 d923_tl = true := rfl
private def d924_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d924_tl_ok : checkDesubChildren certSigmaS10Tbl h922_st (A0.setP 1 2) 0 T 5 d924_tl = true := rfl
private def d925 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d925_ok : checkDesubTree certSigmaS10Tbl h922_st ((A0.setP 1 2).setS 0 4) d925 = true := rfl
private def d924_l4 : List DesubTree := d925 :: d924_tl
private theorem d924_l4_ok : checkDesubChildren certSigmaS10Tbl h922_st (A0.setP 1 2) 0 T 4 d924_l4 = true := checkDesubChildren_cons_of d925_ok d924_tl_ok
private def d926 : DesubTree := (DG 0 1)
private theorem d926_ok : checkDesubTree certSigmaS10Tbl h922_st ((A0.setP 1 2).setS 0 3) d926 = true := rfl
private def d924_l3 : List DesubTree := d926 :: d924_l4
private theorem d924_l3_ok : checkDesubChildren certSigmaS10Tbl h922_st (A0.setP 1 2) 0 T 3 d924_l3 = true := checkDesubChildren_cons_of d926_ok d924_l4_ok
private def d927 : DesubTree := (DG 0 1)
private theorem d927_ok : checkDesubTree certSigmaS10Tbl h922_st ((A0.setP 1 2).setS 0 2) d927 = true := rfl
private def d924_l2 : List DesubTree := d927 :: d924_l3
private theorem d924_l2_ok : checkDesubChildren certSigmaS10Tbl h922_st (A0.setP 1 2) 0 T 2 d924_l2 = true := checkDesubChildren_cons_of d927_ok d924_l3_ok
private def d928 : DesubTree := (DG 0 1)
private theorem d928_ok : checkDesubTree certSigmaS10Tbl h922_st ((A0.setP 1 2).setS 0 1) d928 = true := rfl
private def d924_l1 : List DesubTree := d928 :: d924_l2
private theorem d924_l1_ok : checkDesubChildren certSigmaS10Tbl h922_st (A0.setP 1 2) 0 T 1 d924_l1 = true := checkDesubChildren_cons_of d928_ok d924_l2_ok
private def d929 : DesubTree := (DG 0 1)
private theorem d929_ok : checkDesubTree certSigmaS10Tbl h922_st ((A0.setP 1 2).setS 0 0) d929 = true := rfl
private def d924_l0 : List DesubTree := d929 :: d924_l1
private theorem d924_l0_ok : checkDesubChildren certSigmaS10Tbl h922_st (A0.setP 1 2) 0 T 0 d924_l0 = true := checkDesubChildren_cons_of d929_ok d924_l1_ok
private def d924 : DesubTree := BS 0 d924_l0
private theorem d924_ok : checkDesubTree certSigmaS10Tbl h922_st (A0.setP 1 2) d924 = true := checkDesubTree_branchS_of rfl d924_l0_ok
private def d923_l2 : List DesubTree := d924 :: d923_tl
private theorem d923_l2_ok : checkDesubChildren certSigmaS10Tbl h922_st A0 1 F 2 d923_l2 = true := checkDesubChildren_cons_of d924_ok d923_tl_ok
private def d930 : DesubTree := (DR 3)
private theorem d930_ok : checkDesubTree certSigmaS10Tbl h922_st (A0.setP 1 1) d930 = true := rfl
private def d923_l1 : List DesubTree := d930 :: d923_l2
private theorem d923_l1_ok : checkDesubChildren certSigmaS10Tbl h922_st A0 1 F 1 d923_l1 = true := checkDesubChildren_cons_of d930_ok d923_l2_ok
private def d931 : DesubTree := (DR 3)
private theorem d931_ok : checkDesubTree certSigmaS10Tbl h922_st (A0.setP 1 0) d931 = true := rfl
private def d923_l0 : List DesubTree := d931 :: d923_l1
private theorem d923_l0_ok : checkDesubChildren certSigmaS10Tbl h922_st A0 1 F 0 d923_l0 = true := checkDesubChildren_cons_of d931_ok d923_l1_ok
private def d923 : DesubTree := BP 1 d923_l0
private theorem d923_ok : checkDesubTree certSigmaS10Tbl h922_st A0 d923 = true := checkDesubTree_branchP_of rfl d923_l0_ok
private def h922 : HereWit := HD d923
private theorem h922_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T] h922 = true := checkHereWit_deadDesub_of (st' := h922_st) rfl d923_ok
private def h933 : HereWit := (DF 2)
private theorem h933_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,F] h933 = true := rfl
private def t934 : ShortTree := (PL 2 1)
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,F] t934 = true := rfl
private def h936 : HereWit := (DF 2)
private theorem h936_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,F,T] h936 = true := rfl
private def t937 : ShortTree := PF
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,F] t937 = true := rfl
private def h939 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h939_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,F,T,T] h939 = true := rfl
private def h941 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h941_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,F,T,T,F] h941 = true := rfl
private def h943 : HereWit := (DF 2)
private theorem h943_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,F,T,T,F,F] h943 = true := rfl
private def t944 : ShortTree := PF
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,F,F] t944 = true := rfl
private def h946 : HereWit := (DF 5)
private theorem h946_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,F,T,T,F,F,T] h946 = true := rfl
private def t947 : ShortTree := (PL 5 1)
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,F,T,F] t947 = true := rfl
private def h949 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h949_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,F,T,T,F,F,T,T] h949 = true := rfl
private def t950 : ShortTree := (SL (HS (SW 3423 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t950_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t950 = true := rfl
private def t951 : ShortTree := PF
private theorem t951_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t951 = true := rfl
private def t948 : ShortTree := SN (some h949) t950 t951
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,F,T,T] t948 = true := checkShortTree_node_of h949_ok t950_ok t951_ok
private def t945 : ShortTree := SN (some h946) t947 t948
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,F,T] t945 = true := checkShortTree_node_of h946_ok t947_ok t948_ok
private def t942 : ShortTree := SN (some h943) t944 t945
private theorem t942_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,F] t942 = true := checkShortTree_node_of h943_ok t944_ok t945_ok
private def t952 : ShortTree := PF
private theorem t952_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F,T] t952 = true := rfl
private def t940 : ShortTree := SN (some h941) t942 t952
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,F] t940 = true := checkShortTree_node_of h941_ok t942_ok t952_ok
private def t953 : ShortTree := PF
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T,T] t953 = true := rfl
private def t938 : ShortTree := SN (some h939) t940 t953
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T,T] t938 = true := checkShortTree_node_of h939_ok t940_ok t953_ok
private def t935 : ShortTree := SN (some h936) t937 t938
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F,T] t935 = true := checkShortTree_node_of h936_ok t937_ok t938_ok
private def t932 : ShortTree := SN (some h933) t934 t935
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,F] t932 = true := checkShortTree_node_of h933_ok t934_ok t935_ok
private def h955 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h955_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,T] h955 = true := rfl
private def h957 : HereWit := (HS (SW 3424 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h957_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,T,F] h957 = true := rfl
private def h959 : HereWit := (DF 2)
private theorem h959_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,T,F,F] h959 = true := rfl
private def t960 : ShortTree := PF
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,F] t960 = true := rfl
private def h962 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h962_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,T,F,F,T] h962 = true := rfl
private def h964 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h964_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,T,F,F,T,F] h964 = true := rfl
private def h966 : HereWit := (DF 2)
private theorem h966_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,T,F,F,T,F,F] h966 = true := rfl
private def t967 : ShortTree := PF
private theorem t967_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,F,F,F] t967 = true := rfl
private def h969 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h969_ok : checkHereWit certSigmaS10Tbl st_2711 3 [T,F,F,T,T,F,F,T,F,F,T] h969 = true := rfl
private def t970 : ShortTree := (SL (DF 2))
private theorem t970_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t970 = true := rfl
private def t971 : ShortTree := (PL 2 1)
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t971 = true := rfl
private def t968 : ShortTree := SN (some h969) t970 t971
private theorem t968_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,F,F,T] t968 = true := checkShortTree_node_of h969_ok t970_ok t971_ok
private def t965 : ShortTree := SN (some h966) t967 t968
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,F,F] t965 = true := checkShortTree_node_of h966_ok t967_ok t968_ok
private def t972 : ShortTree := PF
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,F,T] t972 = true := rfl
private def t963 : ShortTree := SN (some h964) t965 t972
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,F] t963 = true := checkShortTree_node_of h964_ok t965_ok t972_ok
private def t973 : ShortTree := PF
private theorem t973_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T,T] t973 = true := rfl
private def t961 : ShortTree := SN (some h962) t963 t973
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F,T] t961 = true := checkShortTree_node_of h962_ok t963_ok t973_ok
private def t958 : ShortTree := SN (some h959) t960 t961
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,F] t958 = true := checkShortTree_node_of h959_ok t960_ok t961_ok
private def t974 : ShortTree := PF
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F,T] t974 = true := rfl
private def t956 : ShortTree := SN (some h957) t958 t974
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,F] t956 = true := checkShortTree_node_of h957_ok t958_ok t974_ok
private def t975 : ShortTree := PF
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T,T] t975 = true := rfl
private def t954 : ShortTree := SN (some h955) t956 t975
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T,T] t954 = true := checkShortTree_node_of h955_ok t956_ok t975_ok
private def t921 : ShortTree := SN (some h922) t932 t954
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F,T] t921 = true := checkShortTree_node_of h922_ok t932_ok t954_ok
private def t918 : ShortTree := SN (some h919) t920 t921
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,F] t918 = true := checkShortTree_node_of h919_ok t920_ok t921_ok
private def t976 : ShortTree := (PL 5 1)
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F,T] t976 = true := rfl
private def t907 : ShortTree := SN (some h908) t918 t976
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,F] t907 = true := checkShortTree_node_of h908_ok t918_ok t976_ok
private def t977 : ShortTree := (PL 5 1)
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T,T] t977 = true := rfl
private def t905 : ShortTree := SN (some h906) t907 t977
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [T] t905 = true := checkShortTree_node_of h906_ok t907_ok t977_ok
private def t858 : ShortTree := SN none t859 t905
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_2711 3 T [] t858 = true := checkShortTree_node_of rfl t859_ok t905_ok
private theorem st_2711_ok : ∃ st mv, certSigmaS10Tbl.get 2711 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2711) (mv := MF 3 T (LS (SW 3422 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) t858) rfl (checkSigmaMove_freeze_of rfl rfl t858_ok)

private def sl15 : List SigmaMove := [
  (MF 2 F (LS (SW 3425 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF))) (PR 7 0)) PF))) (PR 7 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 2712 sl15 = true := rfl

private def st_2713 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F])] 3)
private def t978 : ShortTree := (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3427 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF))) (PR 7 0)) PF))) (PR 7 0))
private theorem t978_ok : checkShortTree certSigmaS10Tbl st_2713 2 F [] t978 = true := rfl
private theorem st_2713_ok : ∃ st mv, certSigmaS10Tbl.get 2713 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2713) (mv := MF 2 F (LS (SW 3426 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t978) rfl (checkSigmaMove_freeze_of rfl rfl t978_ok)

private def st_2714 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h981 : HereWit := (DF 3)
private theorem h981_ok : checkHereWit certSigmaS10Tbl st_2714 2 [F] h981 = true := rfl
private def t982 : ShortTree := (PR 3 2)
private theorem t982_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [F,F] t982 = true := rfl
private def h984 : HereWit := (DF 7)
private theorem h984_ok : checkHereWit certSigmaS10Tbl st_2714 2 [T,F] h984 = true := rfl
private def t985 : ShortTree := (PR 7 0)
private theorem t985_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [F,T,F] t985 = true := rfl
private def h987 : HereWit := (DF 6)
private theorem h987_ok : checkHereWit certSigmaS10Tbl st_2714 2 [T,T,F] h987 = true := rfl
private def h989 : HereWit := (DF 7)
private theorem h989_ok : checkHereWit certSigmaS10Tbl st_2714 2 [F,T,T,F] h989 = true := rfl
private def t990 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 3429 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 3430 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF)) PF)))
private theorem t990_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [F,F,T,T,F] t990 = true := rfl
private def t991 : ShortTree := (PR 7 0)
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [T,F,T,T,F] t991 = true := rfl
private def t988 : ShortTree := SN (some h989) t990 t991
private theorem t988_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [F,T,T,F] t988 = true := checkShortTree_node_of h989_ok t990_ok t991_ok
private def t992 : ShortTree := PF
private theorem t992_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [T,T,T,F] t992 = true := rfl
private def t986 : ShortTree := SN (some h987) t988 t992
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [T,T,F] t986 = true := checkShortTree_node_of h987_ok t988_ok t992_ok
private def t983 : ShortTree := SN (some h984) t985 t986
private theorem t983_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [T,F] t983 = true := checkShortTree_node_of h984_ok t985_ok t986_ok
private def t980 : ShortTree := SN (some h981) t982 t983
private theorem t980_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [F] t980 = true := checkShortTree_node_of h981_ok t982_ok t983_ok
private def t993 : ShortTree := (PR 7 0)
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [T] t993 = true := rfl
private def t979 : ShortTree := SN none t980 t993
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_2714 2 F [] t979 = true := checkShortTree_node_of rfl t980_ok t993_ok
private theorem st_2714_ok : ∃ st mv, certSigmaS10Tbl.get 2714 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2714) (mv := MF 2 F (LS (SW 3428 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t979) rfl (checkSigmaMove_freeze_of rfl rfl t979_ok)

private def st_2715 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def t994 : ShortTree := (SN none (SN (some (DF 4)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3432 0 0 0 0 [4,0,1,3,2])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t994_ok : checkShortTree certSigmaS10Tbl st_2715 1 F [] t994 = true := rfl
private theorem st_2715_ok : ∃ st mv, certSigmaS10Tbl.get 2715 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2715) (mv := MF 1 F (LS (SW 3431 1 0 0 0 [4,5,7,6,0,3,1,2])) t994) rfl (checkSigmaMove_freeze_of rfl rfl t994_ok)

private def sl16 : List SigmaMove := [
  (MF 1 F (LS (SW 3433 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 4)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 2716 sl16 = true := rfl

private def st_2717 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def t995 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 6)) (PL 6 1) (SN (some (DF 7)) (SL (HS (SW 3435 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF))) PF) PF))) (PL 9 1))) (PL 6 1)) (PL 6 1)))
private theorem t995_ok : checkShortTree certSigmaS10Tbl st_2717 2 T [] t995 = true := rfl
private theorem st_2717_ok : ∃ st mv, certSigmaS10Tbl.get 2717 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2717) (mv := MF 2 T (LS (SW 3434 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t995) rfl (checkSigmaMove_freeze_of rfl rfl t995_ok)

private def sl17 : List SigmaMove := [
  (MF 1 T (LS (SW 3436 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 2718 sl17 = true := rfl

private def st_2719 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h998 : HereWit := (DF 3)
private theorem h998_ok : checkHereWit certSigmaS10Tbl st_2719 2 [F] h998 = true := rfl
private def t999 : ShortTree := (PR 3 2)
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [F,F] t999 = true := rfl
private def h1001 : HereWit := (DF 7)
private theorem h1001_ok : checkHereWit certSigmaS10Tbl st_2719 2 [T,F] h1001 = true := rfl
private def t1002 : ShortTree := (PR 7 0)
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [F,T,F] t1002 = true := rfl
private def h1004 : HereWit := (DF 6)
private theorem h1004_ok : checkHereWit certSigmaS10Tbl st_2719 2 [T,T,F] h1004 = true := rfl
private def h1006 : HereWit := (DF 7)
private theorem h1006_ok : checkHereWit certSigmaS10Tbl st_2719 2 [F,T,T,F] h1006 = true := rfl
private def t1007 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 3438 0 1 0 0 [0,1,3,2,4,7,5,6]))) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 3439 0 1 0 0 [0,1,3,2,4,7,5,6])))) PF) PF)) PF)))
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [F,F,T,T,F] t1007 = true := rfl
private def t1008 : ShortTree := (PR 7 0)
private theorem t1008_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [T,F,T,T,F] t1008 = true := rfl
private def t1005 : ShortTree := SN (some h1006) t1007 t1008
private theorem t1005_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [F,T,T,F] t1005 = true := checkShortTree_node_of h1006_ok t1007_ok t1008_ok
private def t1009 : ShortTree := PF
private theorem t1009_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [T,T,T,F] t1009 = true := rfl
private def t1003 : ShortTree := SN (some h1004) t1005 t1009
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [T,T,F] t1003 = true := checkShortTree_node_of h1004_ok t1005_ok t1009_ok
private def t1000 : ShortTree := SN (some h1001) t1002 t1003
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [T,F] t1000 = true := checkShortTree_node_of h1001_ok t1002_ok t1003_ok
private def t997 : ShortTree := SN (some h998) t999 t1000
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [F] t997 = true := checkShortTree_node_of h998_ok t999_ok t1000_ok
private def t1010 : ShortTree := (PR 7 0)
private theorem t1010_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [T] t1010 = true := rfl
private def t996 : ShortTree := SN none t997 t1010
private theorem t996_ok : checkShortTree certSigmaS10Tbl st_2719 2 F [] t996 = true := checkShortTree_node_of rfl t997_ok t1010_ok
private theorem st_2719_ok : ∃ st mv, certSigmaS10Tbl.get 2719 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2719) (mv := MF 2 F (LS (SW 3437 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t996) rfl (checkSigmaMove_freeze_of rfl rfl t996_ok)

private def st_2720 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def t1011 : ShortTree := (SN none (SN (some (DF 4)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3441 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t1011_ok : checkShortTree certSigmaS10Tbl st_2720 1 F [] t1011 = true := rfl
private theorem st_2720_ok : ∃ st mv, certSigmaS10Tbl.get 2720 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2720) (mv := MF 1 F (LS (SW 3440 1 0 0 0 [4,5,7,6,0,1,3,2])) t1011) rfl (checkSigmaMove_freeze_of rfl rfl t1011_ok)

private def sl18 : List SigmaMove := [
  (MF 1 F (LS (SW 3442 1 0 0 0 [4,5,7,6,0,1,3,2])) (SN none (SN (some (DF 4)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 2721 sl18 = true := rfl

private def st_2722 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t1012 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SL (HS (SW 3444 0 0 0 0 [0,1,2,4,3]))) PF))) PF) PF))) (PL 8 1))) (PL 5 0)) (PL 5 0)))
private theorem t1012_ok : checkShortTree certSigmaS10Tbl st_2722 1 T [] t1012 = true := rfl
private theorem st_2722_ok : ∃ st mv, certSigmaS10Tbl.get 2722 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2722) (mv := MF 1 T (LS (SW 3443 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t1012) rfl (checkSigmaMove_freeze_of rfl rfl t1012_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LS (SW 3445 0 0 0 0 [0,1,2,3,4])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) (PL 4 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 2723 sl19 = true := rfl

private def st_2724 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 3)
private def t1013 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2171 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_2724 2 F [] t1013 = true := rfl
private theorem st_2724_ok : ∃ st mv, certSigmaS10Tbl.get 2724 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2724) (mv := MF 2 F (LS (SW 3446 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t1013) rfl (checkSigmaMove_freeze_of rfl rfl t1013_ok)

private def sl20 : List SigmaMove := [
  (MF 1 F (LS (SW 3447 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 3444 0 0 0 0 [4,0,3,1,2]))) (PR 5 0) (PR 4 0))) PF) (PR 3 2))) (PR 4 0))),
  (MF 1 F (LS (SW 3448 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 2723 0 0 0 0 [4,0,1,3,2]))) (PR 5 0) (PR 4 0))) PF) (PR 3 2))) (PR 4 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 2725 sl20 = true := rfl

theorem sigmaS10P30_ok :
    ∀ i, 2663 ≤ i → i < 2727 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2694
  · 
    by_cases h1 : i < 2678
    · 
      by_cases h2 : i < 2670
      · 
        by_cases h3 : i < 2666
        · 
          by_cases h4 : i < 2664
          · exact (by omega : 2663 = i) ▸ st_2663_ok
          · 
            by_cases h5 : i < 2665
            · exact (by omega : 2664 = i) ▸ st_2664_ok
            · exact (by omega : 2665 = i) ▸ st_2665_ok
        · 
          by_cases h6 : i < 2668
          · 
            by_cases h7 : i < 2667
            · exact (by omega : 2666 = i) ▸ st_2666_ok
            · exact (by omega : 2667 = i) ▸ st_2667_ok
          · 
            by_cases h8 : i < 2669
            · exact (by omega : 2668 = i) ▸ st_2668_ok
            · exact (by omega : 2669 = i) ▸ st_2669_ok
      · 
        by_cases h9 : i < 2674
        · 
          by_cases h10 : i < 2672
          · 
            by_cases h11 : i < 2671
            · exact (by omega : 2670 = i) ▸ st_2670_ok
            · exact (by omega : 2671 = i) ▸ st_2671_ok
          · 
            by_cases h12 : i < 2673
            · exact (by omega : 2672 = i) ▸ st_2672_ok
            · exact (by omega : 2673 = i) ▸ st_2673_ok
        · 
          by_cases h13 : i < 2676
          · 
            by_cases h14 : i < 2675
            · exact (by omega : 2674 = i) ▸ st_2674_ok
            · exact (by omega : 2675 = i) ▸ st_2675_ok
          · 
            by_cases h15 : i < 2677
            · exact (by omega : 2676 = i) ▸ st_2676_ok
            · exact (by omega : 2677 = i) ▸ st_2677_ok
    · 
      by_cases h16 : i < 2686
      · 
        by_cases h17 : i < 2682
        · 
          by_cases h18 : i < 2680
          · 
            by_cases h19 : i < 2679
            · exact (by omega : 2678 = i) ▸ st_2678_ok
            · exact (by omega : 2679 = i) ▸ st_2679_ok
          · 
            by_cases h20 : i < 2681
            · exact (by omega : 2680 = i) ▸ st_2680_ok
            · exact (by omega : 2681 = i) ▸ st_2681_ok
        · 
          by_cases h21 : i < 2684
          · 
            by_cases h22 : i < 2683
            · exact (by omega : 2682 = i) ▸ st_2682_ok
            · exact (by omega : 2683 = i) ▸ st_2683_ok
          · 
            by_cases h23 : i < 2685
            · exact (by omega : 2684 = i) ▸ st_2684_ok
            · exact (by omega : 2685 = i) ▸ st_2685_ok
      · 
        by_cases h24 : i < 2690
        · 
          by_cases h25 : i < 2688
          · 
            by_cases h26 : i < 2687
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2687; omega)
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2688; omega)
          · 
            by_cases h27 : i < 2689
            · exact (by omega : 2688 = i) ▸ st_2688_ok
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2690; omega)
        · 
          by_cases h28 : i < 2692
          · 
            by_cases h29 : i < 2691
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2691; omega)
            · exact (by omega : 2691 = i) ▸ st_2691_ok
          · 
            by_cases h30 : i < 2693
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2693; omega)
            · exact (by omega : 2693 = i) ▸ st_2693_ok
  · 
    by_cases h31 : i < 2710
    · 
      by_cases h32 : i < 2702
      · 
        by_cases h33 : i < 2698
        · 
          by_cases h34 : i < 2696
          · 
            by_cases h35 : i < 2695
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2695; omega)
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2696; omega)
          · 
            by_cases h36 : i < 2697
            · exact (by omega : 2696 = i) ▸ st_2696_ok
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2698; omega)
        · 
          by_cases h37 : i < 2700
          · 
            by_cases h38 : i < 2699
            · exact (by omega : 2698 = i) ▸ st_2698_ok
            · exact (by omega : 2699 = i) ▸ st_2699_ok
          · 
            by_cases h39 : i < 2701
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2701; omega)
            · exact (by omega : 2701 = i) ▸ st_2701_ok
      · 
        by_cases h40 : i < 2706
        · 
          by_cases h41 : i < 2704
          · 
            by_cases h42 : i < 2703
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2703; omega)
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2704; omega)
          · 
            by_cases h43 : i < 2705
            · exact (by omega : 2704 = i) ▸ st_2704_ok
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2706; omega)
        · 
          by_cases h44 : i < 2708
          · 
            by_cases h45 : i < 2707
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2707; omega)
            · exact (by omega : 2707 = i) ▸ st_2707_ok
          · 
            by_cases h46 : i < 2709
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2709; omega)
            · exact (by omega : 2709 = i) ▸ st_2709_ok
    · 
      by_cases h47 : i < 2718
      · 
        by_cases h48 : i < 2714
        · 
          by_cases h49 : i < 2712
          · 
            by_cases h50 : i < 2711
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2711; omega)
            · exact (by omega : 2711 = i) ▸ st_2711_ok
          · 
            by_cases h51 : i < 2713
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 2713; omega)
            · exact (by omega : 2713 = i) ▸ st_2713_ok
        · 
          by_cases h52 : i < 2716
          · 
            by_cases h53 : i < 2715
            · exact (by omega : 2714 = i) ▸ st_2714_ok
            · exact (by omega : 2715 = i) ▸ st_2715_ok
          · 
            by_cases h54 : i < 2717
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 2717; omega)
            · exact (by omega : 2717 = i) ▸ st_2717_ok
      · 
        by_cases h55 : i < 2722
        · 
          by_cases h56 : i < 2720
          · 
            by_cases h57 : i < 2719
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 2719; omega)
            · exact (by omega : 2719 = i) ▸ st_2719_ok
          · 
            by_cases h58 : i < 2721
            · exact (by omega : 2720 = i) ▸ st_2720_ok
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 2722; omega)
        · 
          by_cases h59 : i < 2724
          · 
            by_cases h60 : i < 2723
            · exact (by omega : 2722 = i) ▸ st_2722_ok
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 2724; omega)
          · 
            by_cases h61 : i < 2725
            · exact (by omega : 2724 = i) ▸ st_2724_ok
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 2727; omega)

end SigmaS10P30

end XYXAvoid
