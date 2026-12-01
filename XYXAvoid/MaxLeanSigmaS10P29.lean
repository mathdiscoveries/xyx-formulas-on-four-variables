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
# Pure-Kernel `W_sigma` Verification Part 29 for `S10` (states 2593..2662)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P29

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

private def st_2593 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 7)
private def h2 : HereWit := (DF 2)
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 2 2)
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F] t3 = true := rfl
private def h5 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F] h5 = true := rfl
private def h7 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3)]))
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F] h7 = true := rfl
private def h9 : HereWit := (DF 2)
private theorem h9_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F] h9 = true := rfl
private def t10 : ShortTree := PF
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F] t10 = true := rfl
private def h12 : HereWit := (DF 2)
private theorem h12_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F] h12 = true := rfl
private def t13 : ShortTree := (PR 2 2)
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F] t13 = true := rfl
private def h15 : HereWit := (HS (SW 2594 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,F] h15 = true := rfl
private def h17_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [2] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F])] 7)
private def d18_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 F 1 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 0) 0 T 4 d19_tl = true := rfl
private def d20 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 0).setS 0 3) d20 = true := rfl
private def d19_l3 : List DesubTree := d20 :: d19_tl
private theorem d19_l3_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 0) 0 T 3 d19_l3 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DG 0 1)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 0).setS 0 2) d21 = true := rfl
private def d19_l2 : List DesubTree := d21 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 0) 0 T 2 d19_l2 = true := checkDesubChildren_cons_of d21_ok d19_l3_ok
private def d22 : DesubTree := (DG 0 1)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 0).setS 0 1) d22 = true := rfl
private def d19_l1 : List DesubTree := d22 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 0) 0 T 1 d19_l1 = true := checkDesubChildren_cons_of d22_ok d19_l2_ok
private def d23 : DesubTree := (DG 0 1)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl h17_st ((A0.setP 1 0).setS 0 0) d23 = true := rfl
private def d19_l0 : List DesubTree := d23 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl h17_st (A0.setP 1 0) 0 T 0 d19_l0 = true := checkDesubChildren_cons_of d23_ok d19_l1_ok
private def d19 : DesubTree := BS 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setP 1 0) d19 = true := checkDesubTree_branchS_of rfl d19_l0_ok
private def d18_l0 : List DesubTree := d19 :: d18_tl
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 F 0 d18_l0 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d18 : DesubTree := BP 1 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl h17_st A0 d18 = true := checkDesubTree_branchP_of rfl d18_l0_ok
private def h17 : HereWit := HD d18
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,F] h17 = true := checkHereWit_deadDesub_of (st' := h17_st) rfl d18_ok
private def h25 : HereWit := (DF 2)
private theorem h25_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,T,F,F,T,F] h25 = true := rfl
private def t26 : ShortTree := PF
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,T,F,F,T,F] t26 = true := rfl
private def h28 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,T,F,F,T,F] h28 = true := rfl
private def h30 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DL 9)]),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8)]))
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T,T,F,F,T,F] h30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T,T,F,F,T,F] t31 = true := rfl
private def t32 : ShortTree := PF
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T,T,F,F,T,F] t32 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t32
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,T,F,F,T,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t32_ok
private def h34 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]))
private theorem h34_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,T,F,F,T,F] h34 = true := rfl
private def t35 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2595 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))))
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,T,F,F,T,F] t35 = true := rfl
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,T,F,F,T,F] t36 = true := rfl
private def t33 : ShortTree := SN (some h34) t35 t36
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,T,F,F,T,F] t33 = true := checkShortTree_node_of h34_ok t35_ok t36_ok
private def t27 : ShortTree := SN (some h28) t29 t33
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,T,F,F,T,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t33_ok
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,F] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t37 : ShortTree := (PR 2 2)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,F] t37 = true := rfl
private def t16 : ShortTree := SN (some h17) t24 t37
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,F] t16 = true := checkShortTree_node_of h17_ok t24_ok t37_ok
private def t38 : ShortTree := PF
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,F] t38 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t38
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F] t14 = true := checkShortTree_node_of h15_ok t16_ok t38_ok
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t8 : ShortTree := SN (some h9) t10 t11
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F] t8 = true := checkShortTree_node_of h9_ok t10_ok t11_ok
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F] t39 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t39
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t39_ok
private def h41_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F]] [] [F]),(SF [1] [] [T,T,F,F] [F,T,T,F,F]),(SF [2] [] [T,T,F,F] [F,T,T,F,F])] 7)
private def d42_tl : List DesubTree := [(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d42_tl_ok : checkDesubChildren certSigmaS10Tbl h41_st A0 1 F 2 d42_tl = true := rfl
private def d43_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d43_tl_ok : checkDesubChildren certSigmaS10Tbl h41_st (A0.setP 1 1) 0 T 6 d43_tl = true := rfl
private def d44 : DesubTree := (DG 0 1)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl h41_st ((A0.setP 1 1).setS 0 5) d44 = true := rfl
private def d43_l5 : List DesubTree := d44 :: d43_tl
private theorem d43_l5_ok : checkDesubChildren certSigmaS10Tbl h41_st (A0.setP 1 1) 0 T 5 d43_l5 = true := checkDesubChildren_cons_of d44_ok d43_tl_ok
private def d45 : DesubTree := (DG 0 1)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl h41_st ((A0.setP 1 1).setS 0 4) d45 = true := rfl
private def d43_l4 : List DesubTree := d45 :: d43_l5
private theorem d43_l4_ok : checkDesubChildren certSigmaS10Tbl h41_st (A0.setP 1 1) 0 T 4 d43_l4 = true := checkDesubChildren_cons_of d45_ok d43_l5_ok
private def d46 : DesubTree := (DG 0 1)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl h41_st ((A0.setP 1 1).setS 0 3) d46 = true := rfl
private def d43_l3 : List DesubTree := d46 :: d43_l4
private theorem d43_l3_ok : checkDesubChildren certSigmaS10Tbl h41_st (A0.setP 1 1) 0 T 3 d43_l3 = true := checkDesubChildren_cons_of d46_ok d43_l4_ok
private def d47 : DesubTree := (DG 0 1)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl h41_st ((A0.setP 1 1).setS 0 2) d47 = true := rfl
private def d43_l2 : List DesubTree := d47 :: d43_l3
private theorem d43_l2_ok : checkDesubChildren certSigmaS10Tbl h41_st (A0.setP 1 1) 0 T 2 d43_l2 = true := checkDesubChildren_cons_of d47_ok d43_l3_ok
private def d48 : DesubTree := (DG 0 1)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl h41_st ((A0.setP 1 1).setS 0 1) d48 = true := rfl
private def d43_l1 : List DesubTree := d48 :: d43_l2
private theorem d43_l1_ok : checkDesubChildren certSigmaS10Tbl h41_st (A0.setP 1 1) 0 T 1 d43_l1 = true := checkDesubChildren_cons_of d48_ok d43_l2_ok
private def d49 : DesubTree := (DG 0 1)
private theorem d49_ok : checkDesubTree certSigmaS10Tbl h41_st ((A0.setP 1 1).setS 0 0) d49 = true := rfl
private def d43_l0 : List DesubTree := d49 :: d43_l1
private theorem d43_l0_ok : checkDesubChildren certSigmaS10Tbl h41_st (A0.setP 1 1) 0 T 0 d43_l0 = true := checkDesubChildren_cons_of d49_ok d43_l1_ok
private def d43 : DesubTree := BS 0 d43_l0
private theorem d43_ok : checkDesubTree certSigmaS10Tbl h41_st (A0.setP 1 1) d43 = true := checkDesubTree_branchS_of rfl d43_l0_ok
private def d42_l1 : List DesubTree := d43 :: d42_tl
private theorem d42_l1_ok : checkDesubChildren certSigmaS10Tbl h41_st A0 1 F 1 d42_l1 = true := checkDesubChildren_cons_of d43_ok d42_tl_ok
private def d50 : DesubTree := (DR 8)
private theorem d50_ok : checkDesubTree certSigmaS10Tbl h41_st (A0.setP 1 0) d50 = true := rfl
private def d42_l0 : List DesubTree := d50 :: d42_l1
private theorem d42_l0_ok : checkDesubChildren certSigmaS10Tbl h41_st A0 1 F 0 d42_l0 = true := checkDesubChildren_cons_of d50_ok d42_l1_ok
private def d42 : DesubTree := BP 1 d42_l0
private theorem d42_ok : checkDesubTree certSigmaS10Tbl h41_st A0 d42 = true := checkDesubTree_branchP_of rfl d42_l0_ok
private def h41 : HereWit := HD d42
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F] h41 = true := checkHereWit_deadDesub_of (st' := h41_st) rfl d42_ok
private def h52_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F])] 7)
private def d53_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d53_tl_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 F 1 d53_tl = true := rfl
private def d54_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d54_tl_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setP 1 0) 0 T 4 d54_tl = true := rfl
private def d55 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d55_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setP 1 0).setS 0 3) d55 = true := rfl
private def d54_l3 : List DesubTree := d55 :: d54_tl
private theorem d54_l3_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setP 1 0) 0 T 3 d54_l3 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d56 : DesubTree := (DG 0 1)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setP 1 0).setS 0 2) d56 = true := rfl
private def d54_l2 : List DesubTree := d56 :: d54_l3
private theorem d54_l2_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setP 1 0) 0 T 2 d54_l2 = true := checkDesubChildren_cons_of d56_ok d54_l3_ok
private def d57 : DesubTree := (DG 0 1)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setP 1 0).setS 0 1) d57 = true := rfl
private def d54_l1 : List DesubTree := d57 :: d54_l2
private theorem d54_l1_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setP 1 0) 0 T 1 d54_l1 = true := checkDesubChildren_cons_of d57_ok d54_l2_ok
private def d58 : DesubTree := (DG 0 1)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl h52_st ((A0.setP 1 0).setS 0 0) d58 = true := rfl
private def d54_l0 : List DesubTree := d58 :: d54_l1
private theorem d54_l0_ok : checkDesubChildren certSigmaS10Tbl h52_st (A0.setP 1 0) 0 T 0 d54_l0 = true := checkDesubChildren_cons_of d58_ok d54_l1_ok
private def d54 : DesubTree := BS 0 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS10Tbl h52_st (A0.setP 1 0) d54 = true := checkDesubTree_branchS_of rfl d54_l0_ok
private def d53_l0 : List DesubTree := d54 :: d53_tl
private theorem d53_l0_ok : checkDesubChildren certSigmaS10Tbl h52_st A0 1 F 0 d53_l0 = true := checkDesubChildren_cons_of d54_ok d53_tl_ok
private def d53 : DesubTree := BP 1 d53_l0
private theorem d53_ok : checkDesubTree certSigmaS10Tbl h52_st A0 d53 = true := checkDesubTree_branchP_of rfl d53_l0_ok
private def h52 : HereWit := HD d53
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F] h52 = true := checkHereWit_deadDesub_of (st' := h52_st) rfl d53_ok
private def h60 : HereWit := (DF 2)
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,T,F] h60 = true := rfl
private def t61 : ShortTree := PF
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,T,F] t61 = true := rfl
private def h63 : HereWit := (HS (SW 2596 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,T,F] h63 = true := rfl
private def h65 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h65_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T,T,F] h65 = true := rfl
private def h67 : HereWit := (DF 2)
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,F,T,T,F] h67 = true := rfl
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,F,T,T,F] t68 = true := rfl
private def h70 : HereWit := (DF 2)
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,F,T,T,F] h70 = true := rfl
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,F,T,T,F] t71 = true := rfl
private def h73 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,F,F,T,T,F] h73 = true := rfl
private def h75 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,F,F,T,T,F] h75 = true := rfl
private def t76 : ShortTree := (SL (DF 2))
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,F,F,T,T,F] t76 = true := rfl
private def t77 : ShortTree := PF
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,F,F,T,T,F] t77 = true := rfl
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,F,F,T,T,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t78 : ShortTree := PF
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,F,F,T,T,F] t78 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t78
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,F,T,T,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t78_ok
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,F,T,T,F] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t66 : ShortTree := SN (some h67) t68 t69
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T,T,F] t66 = true := checkShortTree_node_of h67_ok t68_ok t69_ok
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T,T,F] t79 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t79
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,T,F] t64 = true := checkShortTree_node_of h65_ok t66_ok t79_ok
private def h81 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h81_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,T,F] h81 = true := rfl
private def h83 : HereWit := (DF 2)
private theorem h83_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,T,F] h83 = true := rfl
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,T,F] t84 = true := rfl
private def h86 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T,F,F,T,T,F] h86 = true := rfl
private def h88 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,T,T,F,F,T,T,F] h88 = true := rfl
private def t89 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2597 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))))
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,T,T,F,F,T,T,F] t89 = true := rfl
private def t90 : ShortTree := PF
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,T,T,F,F,T,T,F] t90 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T,F,F,T,T,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T,F,F,T,T,F] t91 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t91
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,T,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t91_ok
private def t82 : ShortTree := SN (some h83) t84 t85
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,T,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t85_ok
private def t92 : ShortTree := PF
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,T,F] t92 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t92
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,T,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t92_ok
private def t62 : ShortTree := SN (some h63) t64 t80
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,T,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t80_ok
private def t59 : ShortTree := SN (some h60) t61 t62
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F] t59 = true := checkShortTree_node_of h60_ok t61_ok t62_ok
private def h94 : HereWit := (HS (SW 2598 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T,F] h94 = true := rfl
private def h96_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [2] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F])] 7)
private def d97_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d97_tl_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 1 d97_tl = true := rfl
private def d98_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d98_tl_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 0) 0 T 4 d98_tl = true := rfl
private def d99 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d99_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 0).setS 0 3) d99 = true := rfl
private def d98_l3 : List DesubTree := d99 :: d98_tl
private theorem d98_l3_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 0) 0 T 3 d98_l3 = true := checkDesubChildren_cons_of d99_ok d98_tl_ok
private def d100 : DesubTree := (DG 0 1)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 0).setS 0 2) d100 = true := rfl
private def d98_l2 : List DesubTree := d100 :: d98_l3
private theorem d98_l2_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 0) 0 T 2 d98_l2 = true := checkDesubChildren_cons_of d100_ok d98_l3_ok
private def d101 : DesubTree := (DG 0 1)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 0).setS 0 1) d101 = true := rfl
private def d98_l1 : List DesubTree := d101 :: d98_l2
private theorem d98_l1_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 0) 0 T 1 d98_l1 = true := checkDesubChildren_cons_of d101_ok d98_l2_ok
private def d102 : DesubTree := (DG 0 1)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl h96_st ((A0.setP 1 0).setS 0 0) d102 = true := rfl
private def d98_l0 : List DesubTree := d102 :: d98_l1
private theorem d98_l0_ok : checkDesubChildren certSigmaS10Tbl h96_st (A0.setP 1 0) 0 T 0 d98_l0 = true := checkDesubChildren_cons_of d102_ok d98_l1_ok
private def d98 : DesubTree := BS 0 d98_l0
private theorem d98_ok : checkDesubTree certSigmaS10Tbl h96_st (A0.setP 1 0) d98 = true := checkDesubTree_branchS_of rfl d98_l0_ok
private def d97_l0 : List DesubTree := d98 :: d97_tl
private theorem d97_l0_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 0 d97_l0 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d97 : DesubTree := BP 1 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS10Tbl h96_st A0 d97 = true := checkDesubTree_branchP_of rfl d97_l0_ok
private def h96 : HereWit := HD d97
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,T,T,F] h96 = true := checkHereWit_deadDesub_of (st' := h96_st) rfl d97_ok
private def h104 : HereWit := (DF 2)
private theorem h104_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,T,T,F] h104 = true := rfl
private def t105 : ShortTree := PF
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,T,T,F] t105 = true := rfl
private def h107 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h107_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,T,T,F] h107 = true := rfl
private def h109 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3)]))
private theorem h109_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T,F,T,T,F] h109 = true := rfl
private def t110 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2599 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))))
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T,F,T,T,F] t110 = true := rfl
private def t111 : ShortTree := PF
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T,F,T,T,F] t111 = true := rfl
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,T,T,F] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def h113 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])]),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)])]))
private theorem h113_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,F,T,T,F] h113 = true := rfl
private def h115 : HereWit := (DF 2)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,F,T,T,F] h115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,F,T,T,F] t116 = true := rfl
private def h118 : HereWit := (HS (SW 2600 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h118_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T,F,F,T,F,T,T,F] h118 = true := rfl
private def t119 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])]),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)])])))
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T,F,F,T,F,T,T,F] t119 = true := rfl
private def t120 : ShortTree := PF
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T,F,F,T,F,T,T,F] t120 = true := rfl
private def t117 : ShortTree := SN (some h118) t119 t120
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,F,T,T,F] t117 = true := checkShortTree_node_of h118_ok t119_ok t120_ok
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,F,T,T,F] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t121 : ShortTree := PF
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,F,T,T,F] t121 = true := rfl
private def t112 : ShortTree := SN (some h113) t114 t121
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,T,T,F] t112 = true := checkShortTree_node_of h113_ok t114_ok t121_ok
private def t106 : ShortTree := SN (some h107) t108 t112
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,T,T,F] t106 = true := checkShortTree_node_of h107_ok t108_ok t112_ok
private def t103 : ShortTree := SN (some h104) t105 t106
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,T,T,F] t103 = true := checkShortTree_node_of h104_ok t105_ok t106_ok
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,T,T,F] t122 = true := rfl
private def t95 : ShortTree := SN (some h96) t103 t122
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T,F] t95 = true := checkShortTree_node_of h96_ok t103_ok t122_ok
private def t123 : ShortTree := PF
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T,F] t123 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t123
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t123_ok
private def t51 : ShortTree := SN (some h52) t59 t93
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F] t51 = true := checkShortTree_node_of h52_ok t59_ok t93_ok
private def t124 : ShortTree := PF
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F] t124 = true := rfl
private def t40 : ShortTree := SN (some h41) t51 t124
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F] t40 = true := checkShortTree_node_of h41_ok t51_ok t124_ok
private def t4 : ShortTree := SN (some h5) t6 t40
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t40_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def h126 : HereWit := (HS (SW 3736 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T] h126 = true := rfl
private def h128_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F]] [] [F]),(SF [1] [] [F,T,F] [F,F,T,F]),(SF [2] [] [F,T,F] [F,F,T,F])] 7)
private def d129_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3)]
private theorem d129_tl_ok : checkDesubChildren certSigmaS10Tbl h128_st A0 1 F 1 d129_tl = true := rfl
private def d130_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d130_tl_ok : checkDesubChildren certSigmaS10Tbl h128_st (A0.setP 1 0) 0 T 4 d130_tl = true := rfl
private def d131 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d131_ok : checkDesubTree certSigmaS10Tbl h128_st ((A0.setP 1 0).setS 0 3) d131 = true := rfl
private def d130_l3 : List DesubTree := d131 :: d130_tl
private theorem d130_l3_ok : checkDesubChildren certSigmaS10Tbl h128_st (A0.setP 1 0) 0 T 3 d130_l3 = true := checkDesubChildren_cons_of d131_ok d130_tl_ok
private def d132 : DesubTree := (DG 0 1)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl h128_st ((A0.setP 1 0).setS 0 2) d132 = true := rfl
private def d130_l2 : List DesubTree := d132 :: d130_l3
private theorem d130_l2_ok : checkDesubChildren certSigmaS10Tbl h128_st (A0.setP 1 0) 0 T 2 d130_l2 = true := checkDesubChildren_cons_of d132_ok d130_l3_ok
private def d133 : DesubTree := (DG 0 1)
private theorem d133_ok : checkDesubTree certSigmaS10Tbl h128_st ((A0.setP 1 0).setS 0 1) d133 = true := rfl
private def d130_l1 : List DesubTree := d133 :: d130_l2
private theorem d130_l1_ok : checkDesubChildren certSigmaS10Tbl h128_st (A0.setP 1 0) 0 T 1 d130_l1 = true := checkDesubChildren_cons_of d133_ok d130_l2_ok
private def d134 : DesubTree := (DG 0 1)
private theorem d134_ok : checkDesubTree certSigmaS10Tbl h128_st ((A0.setP 1 0).setS 0 0) d134 = true := rfl
private def d130_l0 : List DesubTree := d134 :: d130_l1
private theorem d130_l0_ok : checkDesubChildren certSigmaS10Tbl h128_st (A0.setP 1 0) 0 T 0 d130_l0 = true := checkDesubChildren_cons_of d134_ok d130_l1_ok
private def d130 : DesubTree := BS 0 d130_l0
private theorem d130_ok : checkDesubTree certSigmaS10Tbl h128_st (A0.setP 1 0) d130 = true := checkDesubTree_branchS_of rfl d130_l0_ok
private def d129_l0 : List DesubTree := d130 :: d129_tl
private theorem d129_l0_ok : checkDesubChildren certSigmaS10Tbl h128_st A0 1 F 0 d129_l0 = true := checkDesubChildren_cons_of d130_ok d129_tl_ok
private def d129 : DesubTree := BP 1 d129_l0
private theorem d129_ok : checkDesubTree certSigmaS10Tbl h128_st A0 d129 = true := checkDesubTree_branchP_of rfl d129_l0_ok
private def h128 : HereWit := HD d129
private theorem h128_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T] h128 = true := checkHereWit_deadDesub_of (st' := h128_st) rfl d129_ok
private def h136 : HereWit := (DF 2)
private theorem h136_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T] h136 = true := rfl
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T] t137 = true := rfl
private def h139 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T] h139 = true := rfl
private def h141 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T] h141 = true := rfl
private def h143 : HereWit := (DF 2)
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,F,T] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,F,T] t144 = true := rfl
private def h146 : HereWit := (DF 2)
private theorem h146_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,F,T] h146 = true := rfl
private def t147 : ShortTree := PF
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,F,T] t147 = true := rfl
private def h149 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h149_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,F,F,T] h149 = true := rfl
private def h151 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h151_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,F,F,T] h151 = true := rfl
private def h153 : HereWit := (DF 2)
private theorem h153_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,T,F,F,T,F,F,T] h153 = true := rfl
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,T,F,F,T,F,F,T] t154 = true := rfl
private def h156 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,T,F,F,T,F,F,T] h156 = true := rfl
private def t157 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)])))
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,T,F,F,T,F,F,T] t157 = true := rfl
private def t158 : ShortTree := (SL (HS (SW 2601 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,T,F,F,T,F,F,T] t158 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t158
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,T,F,F,T,F,F,T] t155 = true := checkShortTree_node_of h156_ok t157_ok t158_ok
private def t152 : ShortTree := SN (some h153) t154 t155
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,F,F,T] t152 = true := checkShortTree_node_of h153_ok t154_ok t155_ok
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,F,F,T] t159 = true := rfl
private def t150 : ShortTree := SN (some h151) t152 t159
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,F,F,T] t150 = true := checkShortTree_node_of h151_ok t152_ok t159_ok
private def t160 : ShortTree := PF
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,F,F,T] t160 = true := rfl
private def t148 : ShortTree := SN (some h149) t150 t160
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,F,T] t148 = true := checkShortTree_node_of h149_ok t150_ok t160_ok
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,F,T] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T] t161 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t161
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t161_ok
private def h163 : HereWit := (HS (SW 2602 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T] h163 = true := rfl
private def h165 : HereWit := (HS (SW 2603 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T] h165 = true := rfl
private def h167 : HereWit := (DF 2)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,T,F,F,T] h167 = true := rfl
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,T,F,F,T] t168 = true := rfl
private def h170 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,T,F,F,T] h170 = true := rfl
private def h172 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T,T,F,F,T] h172 = true := rfl
private def h174 : HereWit := (DF 2)
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,F,T,T,F,F,T] h174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,F,T,T,F,F,T] t175 = true := rfl
private def h177 : HereWit := (DF 2)
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,F,T,T,F,F,T] h177 = true := rfl
private def t178 : ShortTree := PF
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,F,T,T,F,F,T] t178 = true := rfl
private def t179 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,F,T,T,F,F,T] t179 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,F,T,T,F,F,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T,T,F,F,T] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T,T,F,F,T] t180 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t180
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,T,F,F,T] t171 = true := checkShortTree_node_of h172_ok t173_ok t180_ok
private def h182 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]))
private theorem h182_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,T,F,F,T] h182 = true := rfl
private def h184 : HereWit := (DF 2)
private theorem h184_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,T,F,F,T] h184 = true := rfl
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,T,F,F,T] t185 = true := rfl
private def h187_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 7)
private def d188_tl : List DesubTree := [(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d188_tl_ok : checkDesubChildren certSigmaS10Tbl h187_st A0 1 F 2 d188_tl = true := rfl
private def d189_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d189_tl_ok : checkDesubChildren certSigmaS10Tbl h187_st (A0.setP 1 1) 0 T 6 d189_tl = true := rfl
private def d190 : DesubTree := (DG 0 1)
private theorem d190_ok : checkDesubTree certSigmaS10Tbl h187_st ((A0.setP 1 1).setS 0 5) d190 = true := rfl
private def d189_l5 : List DesubTree := d190 :: d189_tl
private theorem d189_l5_ok : checkDesubChildren certSigmaS10Tbl h187_st (A0.setP 1 1) 0 T 5 d189_l5 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d191 : DesubTree := (DG 0 1)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl h187_st ((A0.setP 1 1).setS 0 4) d191 = true := rfl
private def d189_l4 : List DesubTree := d191 :: d189_l5
private theorem d189_l4_ok : checkDesubChildren certSigmaS10Tbl h187_st (A0.setP 1 1) 0 T 4 d189_l4 = true := checkDesubChildren_cons_of d191_ok d189_l5_ok
private def d192 : DesubTree := (DG 0 1)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl h187_st ((A0.setP 1 1).setS 0 3) d192 = true := rfl
private def d189_l3 : List DesubTree := d192 :: d189_l4
private theorem d189_l3_ok : checkDesubChildren certSigmaS10Tbl h187_st (A0.setP 1 1) 0 T 3 d189_l3 = true := checkDesubChildren_cons_of d192_ok d189_l4_ok
private def d193 : DesubTree := (DG 0 1)
private theorem d193_ok : checkDesubTree certSigmaS10Tbl h187_st ((A0.setP 1 1).setS 0 2) d193 = true := rfl
private def d189_l2 : List DesubTree := d193 :: d189_l3
private theorem d189_l2_ok : checkDesubChildren certSigmaS10Tbl h187_st (A0.setP 1 1) 0 T 2 d189_l2 = true := checkDesubChildren_cons_of d193_ok d189_l3_ok
private def d194 : DesubTree := (DG 0 1)
private theorem d194_ok : checkDesubTree certSigmaS10Tbl h187_st ((A0.setP 1 1).setS 0 1) d194 = true := rfl
private def d189_l1 : List DesubTree := d194 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS10Tbl h187_st (A0.setP 1 1) 0 T 1 d189_l1 = true := checkDesubChildren_cons_of d194_ok d189_l2_ok
private def d195 : DesubTree := (DG 0 1)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl h187_st ((A0.setP 1 1).setS 0 0) d195 = true := rfl
private def d189_l0 : List DesubTree := d195 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS10Tbl h187_st (A0.setP 1 1) 0 T 0 d189_l0 = true := checkDesubChildren_cons_of d195_ok d189_l1_ok
private def d189 : DesubTree := BS 0 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS10Tbl h187_st (A0.setP 1 1) d189 = true := checkDesubTree_branchS_of rfl d189_l0_ok
private def d188_l1 : List DesubTree := d189 :: d188_tl
private theorem d188_l1_ok : checkDesubChildren certSigmaS10Tbl h187_st A0 1 F 1 d188_l1 = true := checkDesubChildren_cons_of d189_ok d188_tl_ok
private def d196 : DesubTree := (DR 8)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl h187_st (A0.setP 1 0) d196 = true := rfl
private def d188_l0 : List DesubTree := d196 :: d188_l1
private theorem d188_l0_ok : checkDesubChildren certSigmaS10Tbl h187_st A0 1 F 0 d188_l0 = true := checkDesubChildren_cons_of d196_ok d188_l1_ok
private def d188 : DesubTree := BP 1 d188_l0
private theorem d188_ok : checkDesubTree certSigmaS10Tbl h187_st A0 d188 = true := checkDesubTree_branchP_of rfl d188_l0_ok
private def h187 : HereWit := HD d188
private theorem h187_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T,F,F,T,T,F,F,T] h187 = true := checkHereWit_deadDesub_of (st' := h187_st) rfl d188_ok
private def t197 : ShortTree := (SL (HS (SW 2604 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T,F,F,T,T,F,F,T] t197 = true := rfl
private def t198 : ShortTree := PF
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T,F,F,T,T,F,F,T] t198 = true := rfl
private def t186 : ShortTree := SN (some h187) t197 t198
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,T,F,F,T] t186 = true := checkShortTree_node_of h187_ok t197_ok t198_ok
private def t183 : ShortTree := SN (some h184) t185 t186
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,T,F,F,T] t183 = true := checkShortTree_node_of h184_ok t185_ok t186_ok
private def t199 : ShortTree := PF
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,T,F,F,T] t199 = true := rfl
private def t181 : ShortTree := SN (some h182) t183 t199
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,T,F,F,T] t181 = true := checkShortTree_node_of h182_ok t183_ok t199_ok
private def t169 : ShortTree := SN (some h170) t171 t181
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,T,F,F,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t181_ok
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def h201 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T,F,F,T] h201 = true := rfl
private def h203 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h203_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,T,T,F,F,T] h203 = true := rfl
private def h205 : HereWit := (DF 2)
private theorem h205_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,T,T,F,F,T] h205 = true := rfl
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,T,T,F,F,T] t206 = true := rfl
private def h208 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,T,T,F,F,T] h208 = true := rfl
private def h210 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8)]))
private theorem h210_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T,F,T,T,F,F,T] h210 = true := rfl
private def t211 : ShortTree := (SL (DF 2))
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t212 = true := rfl
private def t209 : ShortTree := SN (some h210) t211 t212
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,T,T,F,F,T] t209 = true := checkShortTree_node_of h210_ok t211_ok t212_ok
private def t213 : ShortTree := (PR 2 2)
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,T,T,F,F,T] t213 = true := rfl
private def t207 : ShortTree := SN (some h208) t209 t213
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,T,T,F,F,T] t207 = true := checkShortTree_node_of h208_ok t209_ok t213_ok
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,T,T,F,F,T] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,T,T,F,F,T] t214 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t214
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T,F,F,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t214_ok
private def t215 : ShortTree := PF
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T,F,F,T] t215 = true := rfl
private def t200 : ShortTree := SN (some h201) t202 t215
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T] t200 = true := checkShortTree_node_of h201_ok t202_ok t215_ok
private def t164 : ShortTree := SN (some h165) t166 t200
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t200_ok
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T] t216 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t216
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T] t162 = true := checkShortTree_node_of h163_ok t164_ok t216_ok
private def t138 : ShortTree := SN (some h139) t140 t162
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T] t138 = true := checkShortTree_node_of h139_ok t140_ok t162_ok
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def t217 : ShortTree := (PR 2 2)
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T] t217 = true := rfl
private def t127 : ShortTree := SN (some h128) t135 t217
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T] t127 = true := checkShortTree_node_of h128_ok t135_ok t217_ok
private def h219_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F]] [] [F]),(SF [1] [] [T,T,F] [F,T,T,F]),(SF [2] [] [T,T,F] [F,T,T,F])] 7)
private def d220_tl : List DesubTree := [(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d220_tl_ok : checkDesubChildren certSigmaS10Tbl h219_st A0 1 F 2 d220_tl = true := rfl
private def d221_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d221_tl_ok : checkDesubChildren certSigmaS10Tbl h219_st (A0.setP 1 1) 0 T 6 d221_tl = true := rfl
private def d222 : DesubTree := (DG 0 1)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl h219_st ((A0.setP 1 1).setS 0 5) d222 = true := rfl
private def d221_l5 : List DesubTree := d222 :: d221_tl
private theorem d221_l5_ok : checkDesubChildren certSigmaS10Tbl h219_st (A0.setP 1 1) 0 T 5 d221_l5 = true := checkDesubChildren_cons_of d222_ok d221_tl_ok
private def d223 : DesubTree := (DG 0 1)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl h219_st ((A0.setP 1 1).setS 0 4) d223 = true := rfl
private def d221_l4 : List DesubTree := d223 :: d221_l5
private theorem d221_l4_ok : checkDesubChildren certSigmaS10Tbl h219_st (A0.setP 1 1) 0 T 4 d221_l4 = true := checkDesubChildren_cons_of d223_ok d221_l5_ok
private def d224 : DesubTree := (DG 0 1)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl h219_st ((A0.setP 1 1).setS 0 3) d224 = true := rfl
private def d221_l3 : List DesubTree := d224 :: d221_l4
private theorem d221_l3_ok : checkDesubChildren certSigmaS10Tbl h219_st (A0.setP 1 1) 0 T 3 d221_l3 = true := checkDesubChildren_cons_of d224_ok d221_l4_ok
private def d225 : DesubTree := (DG 0 1)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl h219_st ((A0.setP 1 1).setS 0 2) d225 = true := rfl
private def d221_l2 : List DesubTree := d225 :: d221_l3
private theorem d221_l2_ok : checkDesubChildren certSigmaS10Tbl h219_st (A0.setP 1 1) 0 T 2 d221_l2 = true := checkDesubChildren_cons_of d225_ok d221_l3_ok
private def d226 : DesubTree := (DG 0 1)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl h219_st ((A0.setP 1 1).setS 0 1) d226 = true := rfl
private def d221_l1 : List DesubTree := d226 :: d221_l2
private theorem d221_l1_ok : checkDesubChildren certSigmaS10Tbl h219_st (A0.setP 1 1) 0 T 1 d221_l1 = true := checkDesubChildren_cons_of d226_ok d221_l2_ok
private def d227 : DesubTree := (DG 0 1)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl h219_st ((A0.setP 1 1).setS 0 0) d227 = true := rfl
private def d221_l0 : List DesubTree := d227 :: d221_l1
private theorem d221_l0_ok : checkDesubChildren certSigmaS10Tbl h219_st (A0.setP 1 1) 0 T 0 d221_l0 = true := checkDesubChildren_cons_of d227_ok d221_l1_ok
private def d221 : DesubTree := BS 0 d221_l0
private theorem d221_ok : checkDesubTree certSigmaS10Tbl h219_st (A0.setP 1 1) d221 = true := checkDesubTree_branchS_of rfl d221_l0_ok
private def d220_l1 : List DesubTree := d221 :: d220_tl
private theorem d220_l1_ok : checkDesubChildren certSigmaS10Tbl h219_st A0 1 F 1 d220_l1 = true := checkDesubChildren_cons_of d221_ok d220_tl_ok
private def d228 : DesubTree := (DR 8)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl h219_st (A0.setP 1 0) d228 = true := rfl
private def d220_l0 : List DesubTree := d228 :: d220_l1
private theorem d220_l0_ok : checkDesubChildren certSigmaS10Tbl h219_st A0 1 F 0 d220_l0 = true := checkDesubChildren_cons_of d228_ok d220_l1_ok
private def d220 : DesubTree := BP 1 d220_l0
private theorem d220_ok : checkDesubTree certSigmaS10Tbl h219_st A0 d220 = true := checkDesubTree_branchP_of rfl d220_l0_ok
private def h219 : HereWit := HD d220
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T] h219 = true := checkHereWit_deadDesub_of (st' := h219_st) rfl d220_ok
private def h230_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [2] [] [F,T,T,F] [F,F,T,T,F])] 7)
private def d231_tl : List DesubTree := [(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d231_tl_ok : checkDesubChildren certSigmaS10Tbl h230_st A0 1 F 1 d231_tl = true := rfl
private def d232_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d232_tl_ok : checkDesubChildren certSigmaS10Tbl h230_st (A0.setP 1 0) 0 T 4 d232_tl = true := rfl
private def d233 : DesubTree := (BP 2 [(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d233_ok : checkDesubTree certSigmaS10Tbl h230_st ((A0.setP 1 0).setS 0 3) d233 = true := rfl
private def d232_l3 : List DesubTree := d233 :: d232_tl
private theorem d232_l3_ok : checkDesubChildren certSigmaS10Tbl h230_st (A0.setP 1 0) 0 T 3 d232_l3 = true := checkDesubChildren_cons_of d233_ok d232_tl_ok
private def d234 : DesubTree := (DG 0 1)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl h230_st ((A0.setP 1 0).setS 0 2) d234 = true := rfl
private def d232_l2 : List DesubTree := d234 :: d232_l3
private theorem d232_l2_ok : checkDesubChildren certSigmaS10Tbl h230_st (A0.setP 1 0) 0 T 2 d232_l2 = true := checkDesubChildren_cons_of d234_ok d232_l3_ok
private def d235 : DesubTree := (DG 0 1)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl h230_st ((A0.setP 1 0).setS 0 1) d235 = true := rfl
private def d232_l1 : List DesubTree := d235 :: d232_l2
private theorem d232_l1_ok : checkDesubChildren certSigmaS10Tbl h230_st (A0.setP 1 0) 0 T 1 d232_l1 = true := checkDesubChildren_cons_of d235_ok d232_l2_ok
private def d236 : DesubTree := (DG 0 1)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl h230_st ((A0.setP 1 0).setS 0 0) d236 = true := rfl
private def d232_l0 : List DesubTree := d236 :: d232_l1
private theorem d232_l0_ok : checkDesubChildren certSigmaS10Tbl h230_st (A0.setP 1 0) 0 T 0 d232_l0 = true := checkDesubChildren_cons_of d236_ok d232_l1_ok
private def d232 : DesubTree := BS 0 d232_l0
private theorem d232_ok : checkDesubTree certSigmaS10Tbl h230_st (A0.setP 1 0) d232 = true := checkDesubTree_branchS_of rfl d232_l0_ok
private def d231_l0 : List DesubTree := d232 :: d231_tl
private theorem d231_l0_ok : checkDesubChildren certSigmaS10Tbl h230_st A0 1 F 0 d231_l0 = true := checkDesubChildren_cons_of d232_ok d231_tl_ok
private def d231 : DesubTree := BP 1 d231_l0
private theorem d231_ok : checkDesubTree certSigmaS10Tbl h230_st A0 d231 = true := checkDesubTree_branchP_of rfl d231_l0_ok
private def h230 : HereWit := HD d231
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T] h230 = true := checkHereWit_deadDesub_of (st' := h230_st) rfl d231_ok
private def h238 : HereWit := (DF 2)
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,T] h238 = true := rfl
private def t239 : ShortTree := PF
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,T] t239 = true := rfl
private def h241 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h241_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,T] h241 = true := rfl
private def h243 : HereWit := (HS (SW 2605 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h243_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T,T] h243 = true := rfl
private def h245 : HereWit := (DF 2)
private theorem h245_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,F,T,T] h245 = true := rfl
private def t246 : ShortTree := PF
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,F,T,T] t246 = true := rfl
private def h248 : HereWit := (DF 2)
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,F,T,T] h248 = true := rfl
private def t249 : ShortTree := PF
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,F,T,T] t249 = true := rfl
private def h251 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,F,F,T,T] h251 = true := rfl
private def h253 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,F,F,T,T] h253 = true := rfl
private def t254 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,F,F,T,T] t254 = true := rfl
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,F,F,T,T] t255 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,F,F,T,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def t256 : ShortTree := PF
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,F,F,T,T] t256 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t256
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,F,T,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t256_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,F,T,T] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t244 : ShortTree := SN (some h245) t246 t247
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T,T] t244 = true := checkShortTree_node_of h245_ok t246_ok t247_ok
private def t257 : ShortTree := PF
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T,T] t257 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t257
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t257_ok
private def h259 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,T] h259 = true := rfl
private def h261 : HereWit := (DF 2)
private theorem h261_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,T] h261 = true := rfl
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,T] t262 = true := rfl
private def h264 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T,F,F,T,T] h264 = true := rfl
private def h266 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h266_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,T,T,F,F,T,T] h266 = true := rfl
private def h268 : HereWit := (DF 2)
private theorem h268_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,T,T,F,F,T,T] h268 = true := rfl
private def t269 : ShortTree := PF
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,T,T,F,F,T,T] t269 = true := rfl
private def h271 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,T,T,F,F,T,T] h271 = true := rfl
private def t272 : ShortTree := (SL (HS (SW 2606 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,T,T,F,F,T,T] t272 = true := rfl
private def t273 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,T,T,F,F,T,T] t273 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,T,T,F,F,T,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,T,T,F,F,T,T] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t274 : ShortTree := PF
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,T,T,F,F,T,T] t274 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t274
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T,F,F,T,T] t265 = true := checkShortTree_node_of h266_ok t267_ok t274_ok
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T,F,F,T,T] t275 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t275
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,T] t263 = true := checkShortTree_node_of h264_ok t265_ok t275_ok
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,T] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t276 : ShortTree := PF
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,T] t276 = true := rfl
private def t258 : ShortTree := SN (some h259) t260 t276
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,T] t258 = true := checkShortTree_node_of h259_ok t260_ok t276_ok
private def t240 : ShortTree := SN (some h241) t242 t258
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,T] t240 = true := checkShortTree_node_of h241_ok t242_ok t258_ok
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def h278_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F]] [] [F]),(SF [1] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [2] [] [T,F,T,T,F] [F,T,F,T,T,F])] 7)
private def d279_tl : List DesubTree := [(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d279_tl_ok : checkDesubChildren certSigmaS10Tbl h278_st A0 1 F 2 d279_tl = true := rfl
private def d280_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d280_tl_ok : checkDesubChildren certSigmaS10Tbl h278_st (A0.setP 1 1) 0 T 6 d280_tl = true := rfl
private def d281 : DesubTree := (DG 0 1)
private theorem d281_ok : checkDesubTree certSigmaS10Tbl h278_st ((A0.setP 1 1).setS 0 5) d281 = true := rfl
private def d280_l5 : List DesubTree := d281 :: d280_tl
private theorem d280_l5_ok : checkDesubChildren certSigmaS10Tbl h278_st (A0.setP 1 1) 0 T 5 d280_l5 = true := checkDesubChildren_cons_of d281_ok d280_tl_ok
private def d282 : DesubTree := (DG 0 1)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl h278_st ((A0.setP 1 1).setS 0 4) d282 = true := rfl
private def d280_l4 : List DesubTree := d282 :: d280_l5
private theorem d280_l4_ok : checkDesubChildren certSigmaS10Tbl h278_st (A0.setP 1 1) 0 T 4 d280_l4 = true := checkDesubChildren_cons_of d282_ok d280_l5_ok
private def d283 : DesubTree := (DG 0 1)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl h278_st ((A0.setP 1 1).setS 0 3) d283 = true := rfl
private def d280_l3 : List DesubTree := d283 :: d280_l4
private theorem d280_l3_ok : checkDesubChildren certSigmaS10Tbl h278_st (A0.setP 1 1) 0 T 3 d280_l3 = true := checkDesubChildren_cons_of d283_ok d280_l4_ok
private def d284 : DesubTree := (DG 0 1)
private theorem d284_ok : checkDesubTree certSigmaS10Tbl h278_st ((A0.setP 1 1).setS 0 2) d284 = true := rfl
private def d280_l2 : List DesubTree := d284 :: d280_l3
private theorem d280_l2_ok : checkDesubChildren certSigmaS10Tbl h278_st (A0.setP 1 1) 0 T 2 d280_l2 = true := checkDesubChildren_cons_of d284_ok d280_l3_ok
private def d285 : DesubTree := (DG 0 1)
private theorem d285_ok : checkDesubTree certSigmaS10Tbl h278_st ((A0.setP 1 1).setS 0 1) d285 = true := rfl
private def d280_l1 : List DesubTree := d285 :: d280_l2
private theorem d280_l1_ok : checkDesubChildren certSigmaS10Tbl h278_st (A0.setP 1 1) 0 T 1 d280_l1 = true := checkDesubChildren_cons_of d285_ok d280_l2_ok
private def d286 : DesubTree := (DG 0 1)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl h278_st ((A0.setP 1 1).setS 0 0) d286 = true := rfl
private def d280_l0 : List DesubTree := d286 :: d280_l1
private theorem d280_l0_ok : checkDesubChildren certSigmaS10Tbl h278_st (A0.setP 1 1) 0 T 0 d280_l0 = true := checkDesubChildren_cons_of d286_ok d280_l1_ok
private def d280 : DesubTree := BS 0 d280_l0
private theorem d280_ok : checkDesubTree certSigmaS10Tbl h278_st (A0.setP 1 1) d280 = true := checkDesubTree_branchS_of rfl d280_l0_ok
private def d279_l1 : List DesubTree := d280 :: d279_tl
private theorem d279_l1_ok : checkDesubChildren certSigmaS10Tbl h278_st A0 1 F 1 d279_l1 = true := checkDesubChildren_cons_of d280_ok d279_tl_ok
private def d287 : DesubTree := (DR 8)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl h278_st (A0.setP 1 0) d287 = true := rfl
private def d279_l0 : List DesubTree := d287 :: d279_l1
private theorem d279_l0_ok : checkDesubChildren certSigmaS10Tbl h278_st A0 1 F 0 d279_l0 = true := checkDesubChildren_cons_of d287_ok d279_l1_ok
private def d279 : DesubTree := BP 1 d279_l0
private theorem d279_ok : checkDesubTree certSigmaS10Tbl h278_st A0 d279 = true := checkDesubTree_branchP_of rfl d279_l0_ok
private def h278 : HereWit := HD d279
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T] h278 = true := checkHereWit_deadDesub_of (st' := h278_st) rfl d279_ok
private def h289 : HereWit := (HS (SW 2607 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,T,T] h289 = true := rfl
private def h291 : HereWit := (DF 2)
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,T,T] h291 = true := rfl
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,T,T] t292 = true := rfl
private def h294 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h294_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,T,T] h294 = true := rfl
private def h296 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 3),(DR 8),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3)]))
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,F,F,T,F,T,T] h296 = true := rfl
private def h298 : HereWit := (DF 2)
private theorem h298_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,F,T,F,F,T,F,T,T] h298 = true := rfl
private def t299 : ShortTree := PF
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,F,T,F,F,T,F,T,T] t299 = true := rfl
private def h301 : HereWit := (DF 2)
private theorem h301_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,F,T,F,F,T,F,T,T] h301 = true := rfl
private def t302 : ShortTree := PF
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,F,T,F,T,T] t302 = true := rfl
private def h304_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 7)
private def d305_tl : List DesubTree := [(DR 3),(DR 8),(DR 3),(DR 3),(DR 8),(DR 8),(DR 3)]
private theorem d305_tl_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 1 F 2 d305_tl = true := rfl
private def d306_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d306_tl_ok : checkDesubChildren certSigmaS10Tbl h304_st (A0.setP 1 1) 0 T 6 d306_tl = true := rfl
private def d307 : DesubTree := (DG 0 1)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl h304_st ((A0.setP 1 1).setS 0 5) d307 = true := rfl
private def d306_l5 : List DesubTree := d307 :: d306_tl
private theorem d306_l5_ok : checkDesubChildren certSigmaS10Tbl h304_st (A0.setP 1 1) 0 T 5 d306_l5 = true := checkDesubChildren_cons_of d307_ok d306_tl_ok
private def d308 : DesubTree := (DG 0 1)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl h304_st ((A0.setP 1 1).setS 0 4) d308 = true := rfl
private def d306_l4 : List DesubTree := d308 :: d306_l5
private theorem d306_l4_ok : checkDesubChildren certSigmaS10Tbl h304_st (A0.setP 1 1) 0 T 4 d306_l4 = true := checkDesubChildren_cons_of d308_ok d306_l5_ok
private def d309 : DesubTree := (DG 0 1)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl h304_st ((A0.setP 1 1).setS 0 3) d309 = true := rfl
private def d306_l3 : List DesubTree := d309 :: d306_l4
private theorem d306_l3_ok : checkDesubChildren certSigmaS10Tbl h304_st (A0.setP 1 1) 0 T 3 d306_l3 = true := checkDesubChildren_cons_of d309_ok d306_l4_ok
private def d310 : DesubTree := (DG 0 1)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl h304_st ((A0.setP 1 1).setS 0 2) d310 = true := rfl
private def d306_l2 : List DesubTree := d310 :: d306_l3
private theorem d306_l2_ok : checkDesubChildren certSigmaS10Tbl h304_st (A0.setP 1 1) 0 T 2 d306_l2 = true := checkDesubChildren_cons_of d310_ok d306_l3_ok
private def d311 : DesubTree := (DG 0 1)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl h304_st ((A0.setP 1 1).setS 0 1) d311 = true := rfl
private def d306_l1 : List DesubTree := d311 :: d306_l2
private theorem d306_l1_ok : checkDesubChildren certSigmaS10Tbl h304_st (A0.setP 1 1) 0 T 1 d306_l1 = true := checkDesubChildren_cons_of d311_ok d306_l2_ok
private def d312 : DesubTree := (DG 0 1)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl h304_st ((A0.setP 1 1).setS 0 0) d312 = true := rfl
private def d306_l0 : List DesubTree := d312 :: d306_l1
private theorem d306_l0_ok : checkDesubChildren certSigmaS10Tbl h304_st (A0.setP 1 1) 0 T 0 d306_l0 = true := checkDesubChildren_cons_of d312_ok d306_l1_ok
private def d306 : DesubTree := BS 0 d306_l0
private theorem d306_ok : checkDesubTree certSigmaS10Tbl h304_st (A0.setP 1 1) d306 = true := checkDesubTree_branchS_of rfl d306_l0_ok
private def d305_l1 : List DesubTree := d306 :: d305_tl
private theorem d305_l1_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 1 F 1 d305_l1 = true := checkDesubChildren_cons_of d306_ok d305_tl_ok
private def d313 : DesubTree := (DR 8)
private theorem d313_ok : checkDesubTree certSigmaS10Tbl h304_st (A0.setP 1 0) d313 = true := rfl
private def d305_l0 : List DesubTree := d313 :: d305_l1
private theorem d305_l0_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 1 F 0 d305_l0 = true := checkDesubChildren_cons_of d313_ok d305_l1_ok
private def d305 : DesubTree := BP 1 d305_l0
private theorem d305_ok : checkDesubTree certSigmaS10Tbl h304_st A0 d305 = true := checkDesubTree_branchP_of rfl d305_l0_ok
private def h304 : HereWit := HD d305
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,F,F,T,F,T,T] h304 = true := checkHereWit_deadDesub_of (st' := h304_st) rfl d305_ok
private def t314 : ShortTree := (SL (HS (SW 2608 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,F,F,T,F,T,T] t314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,F,F,T,F,T,T] t315 = true := rfl
private def t303 : ShortTree := SN (some h304) t314 t315
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,F,T,F,T,T] t303 = true := checkShortTree_node_of h304_ok t314_ok t315_ok
private def t300 : ShortTree := SN (some h301) t302 t303
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,F,T,F,T,T] t300 = true := checkShortTree_node_of h301_ok t302_ok t303_ok
private def t297 : ShortTree := SN (some h298) t299 t300
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,F,T,F,T,T] t297 = true := checkShortTree_node_of h298_ok t299_ok t300_ok
private def t316 : ShortTree := PF
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,F,T,F,T,T] t316 = true := rfl
private def t295 : ShortTree := SN (some h296) t297 t316
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,F,T,F,T,T] t295 = true := checkShortTree_node_of h296_ok t297_ok t316_ok
private def h318 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,T,F,F,T,F,T,T] h318 = true := rfl
private def h320 : HereWit := (DF 2)
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_2593 3 [F,T,T,F,F,T,F,T,T] h320 = true := rfl
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,T,F,F,T,F,T,T] t321 = true := rfl
private def h323 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_2593 3 [T,F,T,T,F,F,T,F,T,T] h323 = true := rfl
private def t324 : ShortTree := (SN (some (HS (SW 2609 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (SL (DF 2)) PF)
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T,F,F,T,F,T,T] t324 = true := rfl
private def t325 : ShortTree := PF
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T,F,F,T,F,T,T] t325 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t325
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T,F,F,T,F,T,T] t322 = true := checkShortTree_node_of h323_ok t324_ok t325_ok
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T,F,F,T,F,T,T] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t326 : ShortTree := PF
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T,F,F,T,F,T,T] t326 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t326
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,F,T,F,T,T] t317 = true := checkShortTree_node_of h318_ok t319_ok t326_ok
private def t293 : ShortTree := SN (some h294) t295 t317
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,F,T,F,T,T] t293 = true := checkShortTree_node_of h294_ok t295_ok t317_ok
private def t290 : ShortTree := SN (some h291) t292 t293
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,F,T,F,T,T] t290 = true := checkShortTree_node_of h291_ok t292_ok t293_ok
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,F,T,T] t327 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t327
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,F,T,T] t288 = true := checkShortTree_node_of h289_ok t290_ok t327_ok
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,F,T,T] t328 = true := rfl
private def t277 : ShortTree := SN (some h278) t288 t328
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,F,T,T] t277 = true := checkShortTree_node_of h278_ok t288_ok t328_ok
private def t229 : ShortTree := SN (some h230) t237 t277
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [F,T,T] t229 = true := checkShortTree_node_of h230_ok t237_ok t277_ok
private def t329 : ShortTree := PF
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T,T] t329 = true := rfl
private def t218 : ShortTree := SN (some h219) t229 t329
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T,T] t218 = true := checkShortTree_node_of h219_ok t229_ok t329_ok
private def t125 : ShortTree := SN (some h126) t127 t218
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [T] t125 = true := checkShortTree_node_of h126_ok t127_ok t218_ok
private def t0 : ShortTree := SN none t1 t125
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2593 3 F [] t0 = true := checkShortTree_node_of rfl t1_ok t125_ok
private theorem st_2593_ok : ∃ st mv, certSigmaS10Tbl.get 2593 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2593) (mv := MF 3 F (LS (SW 3228 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2594 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def h332 : HereWit := (DF 3)
private theorem h332_ok : checkHereWit certSigmaS10Tbl st_2594 2 [F] h332 = true := rfl
private def t333 : ShortTree := (PR 3 2)
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_2594 2 F [F,F] t333 = true := rfl
private def h335 : HereWit := (DF 7)
private theorem h335_ok : checkHereWit certSigmaS10Tbl st_2594 2 [T,F] h335 = true := rfl
private def t336 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF))) (PR 3 2)) PF))) PF)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2594 2 F [F,T,F] t336 = true := rfl
private def t337 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 3230 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3231 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_2594 2 F [T,T,F] t337 = true := rfl
private def t334 : ShortTree := SN (some h335) t336 t337
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2594 2 F [T,F] t334 = true := checkShortTree_node_of h335_ok t336_ok t337_ok
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_2594 2 F [F] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t338 : ShortTree := (PR 7 0)
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2594 2 F [T] t338 = true := rfl
private def t330 : ShortTree := SN none t331 t338
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_2594 2 F [] t330 = true := checkShortTree_node_of rfl t331_ok t338_ok
private theorem st_2594_ok : ∃ st mv, certSigmaS10Tbl.get 2594 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2594) (mv := MF 2 F (LS (SW 3229 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t330) rfl (checkSigmaMove_freeze_of rfl rfl t330_ok)

private def st_2595 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def h341 : HereWit := (DF 3)
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_2595 2 [F] h341 = true := rfl
private def t342 : ShortTree := (PR 3 2)
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_2595 2 F [F,F] t342 = true := rfl
private def h344 : HereWit := (DF 7)
private theorem h344_ok : checkHereWit certSigmaS10Tbl st_2595 2 [T,F] h344 = true := rfl
private def t345 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_2595 2 F [F,T,F] t345 = true := rfl
private def t346 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 3233 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 3234 0 1 0 0 [0,1,3,2,7,4,5,6]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2595 2 F [T,T,F] t346 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t346
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2595 2 F [T,F] t343 = true := checkShortTree_node_of h344_ok t345_ok t346_ok
private def t340 : ShortTree := SN (some h341) t342 t343
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_2595 2 F [F] t340 = true := checkShortTree_node_of h341_ok t342_ok t343_ok
private def t347 : ShortTree := (PR 7 0)
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2595 2 F [T] t347 = true := rfl
private def t339 : ShortTree := SN none t340 t347
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_2595 2 F [] t339 = true := checkShortTree_node_of rfl t340_ok t347_ok
private theorem st_2595_ok : ∃ st mv, certSigmaS10Tbl.get 2595 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2595) (mv := MF 2 F (LS (SW 3232 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t339) rfl (checkSigmaMove_freeze_of rfl rfl t339_ok)

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 3235 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 9 1))) PF) PF))) (PL 9 1))) (PL 7 0)) (PL 7 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2596 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 3236 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2597 sl1 = true := rfl

private def st_2598 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F]] [] [F])] 3)
private def h350 : HereWit := (DF 3)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_2598 2 [F] h350 = true := rfl
private def t351 : ShortTree := (PR 3 2)
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2598 2 F [F,F] t351 = true := rfl
private def h353 : HereWit := (DF 7)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_2598 2 [T,F] h353 = true := rfl
private def t354 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 3230 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3233 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF))) (PR 3 2)) PF))) PF)
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2598 2 F [F,T,F] t354 = true := rfl
private def t355 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 3238 0 1 0 0 [0,1,3,2,7,4,5,6]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_2598 2 F [T,T,F] t355 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t355
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_2598 2 F [T,F] t352 = true := checkShortTree_node_of h353_ok t354_ok t355_ok
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2598 2 F [F] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t356 : ShortTree := (PR 7 0)
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2598 2 F [T] t356 = true := rfl
private def t348 : ShortTree := SN none t349 t356
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2598 2 F [] t348 = true := checkShortTree_node_of rfl t349_ok t356_ok
private theorem st_2598_ok : ∃ st mv, certSigmaS10Tbl.get 2598 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2598) (mv := MF 2 F (LS (SW 3237 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t348) rfl (checkSigmaMove_freeze_of rfl rfl t348_ok)

private def st_2599 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def h359 : HereWit := (DF 3)
private theorem h359_ok : checkHereWit certSigmaS10Tbl st_2599 2 [F] h359 = true := rfl
private def t360 : ShortTree := (PR 3 2)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2599 2 F [F,F] t360 = true := rfl
private def h362 : HereWit := (DF 7)
private theorem h362_ok : checkHereWit certSigmaS10Tbl st_2599 2 [T,F] h362 = true := rfl
private def t363 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3234 1 0 0 0 [7,6,5,4,0,2,3,1])))) PF))) (PR 3 2)) PF))) PF)
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2599 2 F [F,T,F] t363 = true := rfl
private def t364 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 3238 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2599 2 F [T,T,F] t364 = true := rfl
private def t361 : ShortTree := SN (some h362) t363 t364
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2599 2 F [T,F] t361 = true := checkShortTree_node_of h362_ok t363_ok t364_ok
private def t358 : ShortTree := SN (some h359) t360 t361
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_2599 2 F [F] t358 = true := checkShortTree_node_of h359_ok t360_ok t361_ok
private def t365 : ShortTree := (PR 7 0)
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2599 2 F [T] t365 = true := rfl
private def t357 : ShortTree := SN none t358 t365
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2599 2 F [] t357 = true := checkShortTree_node_of rfl t358_ok t365_ok
private theorem st_2599_ok : ∃ st mv, certSigmaS10Tbl.get 2599 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2599) (mv := MF 2 F (LS (SW 3239 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t357) rfl (checkSigmaMove_freeze_of rfl rfl t357_ok)

private def st_2600 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def t367 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 3231 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF) (PR 7 0)))
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_2600 2 F [F] t367 = true := rfl
private def t368 : ShortTree := (PR 7 0)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2600 2 F [T] t368 = true := rfl
private def t366 : ShortTree := SN none t367 t368
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2600 2 F [] t366 = true := checkShortTree_node_of rfl t367_ok t368_ok
private theorem st_2600_ok : ∃ st mv, certSigmaS10Tbl.get 2600 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2600) (mv := MF 2 F (LS (SW 3240 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t366) rfl (checkSigmaMove_freeze_of rfl rfl t366_ok)

private def st_2601 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def t369 : ShortTree := (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 3242 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 7 0)))
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2601 2 F [] t369 = true := rfl
private theorem st_2601_ok : ∃ st mv, certSigmaS10Tbl.get 2601 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2601) (mv := MF 2 F (LS (SW 3241 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t369) rfl (checkSigmaMove_freeze_of rfl rfl t369_ok)

private def st_2602 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F]] [] [F])] 3)
private def h372 : HereWit := (DF 3)
private theorem h372_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F] h372 = true := rfl
private def t373 : ShortTree := (PL 3 1)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,F] t373 = true := rfl
private def h375 : HereWit := (DF 9)
private theorem h375_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F,T] h375 = true := rfl
private def h377 : HereWit := (DF 7)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F,T,F] h377 = true := rfl
private def t378 : ShortTree := (PL 7 0)
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,F] t378 = true := rfl
private def h380 : HereWit := (DF 3)
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F,T,F,T] h380 = true := rfl
private def t381 : ShortTree := PF
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,F] t381 = true := rfl
private def h383 : HereWit := (DF 7)
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F,T,F,T,T] h383 = true := rfl
private def h385 : HereWit := (HD (BP 1 [(BS 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DR 7),(DR 4),(DR 7),(DR 4),(DR 4),(DR 7),(DR 7),(DR 4)]))
private theorem h385_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F,T,F,T,T,F] h385 = true := rfl
private def h387 : HereWit := (DF 3)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F,T,F,T,T,F,F] h387 = true := rfl
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,F,F,F] t388 = true := rfl
private def h390 : HereWit := (DF 7)
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_2602 2 [F,T,F,T,T,F,F,T] h390 = true := rfl
private def t391 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HD (BS 1 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 5 0),(DG 5 0),(DR 4),(DG 5 0),(DR 4),(DR 4),(DG 5 0),(DG 5 0),(DR 4)])]))) PF)))
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,F,F,T,F] t391 = true := rfl
private def t392 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,F,F,T,T] t392 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t392
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,F,F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t392_ok
private def t386 : ShortTree := SN (some h387) t388 t389
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,F,F] t386 = true := checkShortTree_node_of h387_ok t388_ok t389_ok
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,F,T] t393 = true := rfl
private def t384 : ShortTree := SN (some h385) t386 t393
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,F] t384 = true := checkShortTree_node_of h385_ok t386_ok t393_ok
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T,T] t394 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t394
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T,T] t382 = true := checkShortTree_node_of h383_ok t384_ok t394_ok
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,F] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t395 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T,T] t395 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t395
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F,T] t374 = true := checkShortTree_node_of h375_ok t376_ok t395_ok
private def t371 : ShortTree := SN (some h372) t373 t374
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [F] t371 = true := checkShortTree_node_of h372_ok t373_ok t374_ok
private def t396 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 3242 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF)) PF) PF))) PF) PF))
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [T] t396 = true := rfl
private def t370 : ShortTree := SN none t371 t396
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2602 2 T [] t370 = true := checkShortTree_node_of rfl t371_ok t396_ok
private theorem st_2602_ok : ∃ st mv, certSigmaS10Tbl.get 2602 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2602) (mv := MF 2 T (LS (SW 3243 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t370) rfl (checkSigmaMove_freeze_of rfl rfl t370_ok)

private def st_2603 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def h399 : HereWit := (DF 3)
private theorem h399_ok : checkHereWit certSigmaS10Tbl st_2603 2 [F] h399 = true := rfl
private def t400 : ShortTree := (PL 3 1)
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_2603 2 T [F,F] t400 = true := rfl
private def h402 : HereWit := (DF 7)
private theorem h402_ok : checkHereWit certSigmaS10Tbl st_2603 2 [F,T] h402 = true := rfl
private def t403 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 3245 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HS (SW 3246 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SL (DF 7)) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF))) PF) PF)))
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_2603 2 T [F,T,F] t403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2603 2 T [F,T,T] t404 = true := rfl
private def t401 : ShortTree := SN (some h402) t403 t404
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2603 2 T [F,T] t401 = true := checkShortTree_node_of h402_ok t403_ok t404_ok
private def t398 : ShortTree := SN (some h399) t400 t401
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_2603 2 T [F] t398 = true := checkShortTree_node_of h399_ok t400_ok t401_ok
private def t405 : ShortTree := (PL 9 1)
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_2603 2 T [T] t405 = true := rfl
private def t397 : ShortTree := SN none t398 t405
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2603 2 T [] t397 = true := checkShortTree_node_of rfl t398_ok t405_ok
private theorem st_2603_ok : ∃ st mv, certSigmaS10Tbl.get 2603 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2603) (mv := MF 2 T (LS (SW 3244 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t397) rfl (checkSigmaMove_freeze_of rfl rfl t397_ok)

private def st_2604 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def t407 : ShortTree := (PR 7 0)
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2604 2 F [F] t407 = true := rfl
private def h409 : HereWit := (DF 7)
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_2604 2 [T] h409 = true := rfl
private def t410 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) (PR 7 0)) PF))) (PR 3 2))
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_2604 2 F [F,T] t410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (HS (SW 3248 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HS (SW 3249 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2604 2 F [T,T] t411 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t411
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2604 2 F [T] t408 = true := checkShortTree_node_of h409_ok t410_ok t411_ok
private def t406 : ShortTree := SN none t407 t408
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2604 2 F [] t406 = true := checkShortTree_node_of rfl t407_ok t408_ok
private theorem st_2604_ok : ∃ st mv, certSigmaS10Tbl.get 2604 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2604) (mv := MF 2 F (LS (SW 3247 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t406) rfl (checkSigmaMove_freeze_of rfl rfl t406_ok)

private def sl2 : List SigmaMove := [
  (MF 2 T (LS (SW 3250 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2605 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 2 T (LS (SW 3251 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2606 sl3 = true := rfl

private def st_2607 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F]] [] [F])] 3)
private def h414 : HereWit := (DF 3)
private theorem h414_ok : checkHereWit certSigmaS10Tbl st_2607 2 [F] h414 = true := rfl
private def t415 : ShortTree := (PL 3 1)
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2607 2 T [F,F] t415 = true := rfl
private def h417 : HereWit := (DF 7)
private theorem h417_ok : checkHereWit certSigmaS10Tbl st_2607 2 [F,T] h417 = true := rfl
private def t418 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3248 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF))) PF) PF)))
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2607 2 T [F,T,F] t418 = true := rfl
private def t419 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3245 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 3253 0 1 0 0 [0,1,3,2,7,4,5,6]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2607 2 T [F,T,T] t419 = true := rfl
private def t416 : ShortTree := SN (some h417) t418 t419
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2607 2 T [F,T] t416 = true := checkShortTree_node_of h417_ok t418_ok t419_ok
private def t413 : ShortTree := SN (some h414) t415 t416
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_2607 2 T [F] t413 = true := checkShortTree_node_of h414_ok t415_ok t416_ok
private def t420 : ShortTree := (PL 7 0)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2607 2 T [T] t420 = true := rfl
private def t412 : ShortTree := SN none t413 t420
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2607 2 T [] t412 = true := checkShortTree_node_of rfl t413_ok t420_ok
private theorem st_2607_ok : ∃ st mv, certSigmaS10Tbl.get 2607 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2607) (mv := MF 2 T (LS (SW 3252 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t412) rfl (checkSigmaMove_freeze_of rfl rfl t412_ok)

private def st_2608 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def h423 : HereWit := (DF 3)
private theorem h423_ok : checkHereWit certSigmaS10Tbl st_2608 2 [F] h423 = true := rfl
private def t424 : ShortTree := (PL 3 1)
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_2608 2 T [F,F] t424 = true := rfl
private def h426 : HereWit := (DF 7)
private theorem h426_ok : checkHereWit certSigmaS10Tbl st_2608 2 [F,T] h426 = true := rfl
private def t427 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 3253 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3249 1 0 0 0 [7,6,5,4,0,2,3,1])))) PF) PF))) PF) PF)))
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2608 2 T [F,T,F] t427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2608 2 T [F,T,T] t428 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t428
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2608 2 T [F,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t428_ok
private def t422 : ShortTree := SN (some h423) t424 t425
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_2608 2 T [F] t422 = true := checkShortTree_node_of h423_ok t424_ok t425_ok
private def t429 : ShortTree := (PL 7 0)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2608 2 T [T] t429 = true := rfl
private def t421 : ShortTree := SN none t422 t429
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2608 2 T [] t421 = true := checkShortTree_node_of rfl t422_ok t429_ok
private theorem st_2608_ok : ∃ st mv, certSigmaS10Tbl.get 2608 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2608) (mv := MF 2 T (LS (SW 3254 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t421) rfl (checkSigmaMove_freeze_of rfl rfl t421_ok)

private def st_2609 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def t431 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3246 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)))
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2609 2 T [F] t431 = true := rfl
private def t432 : ShortTree := (PL 7 0)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2609 2 T [T] t432 = true := rfl
private def t430 : ShortTree := SN none t431 t432
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2609 2 T [] t430 = true := checkShortTree_node_of rfl t431_ok t432_ok
private theorem st_2609_ok : ∃ st mv, certSigmaS10Tbl.get 2609 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2609) (mv := MF 2 T (LS (SW 3255 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t430) rfl (checkSigmaMove_freeze_of rfl rfl t430_ok)

private def st_2610 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F])] 3)
private def h435 : HereWit := (DF 3)
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_2610 2 [F] h435 = true := rfl
private def t436 : ShortTree := (PR 3 2)
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2610 2 F [F,F] t436 = true := rfl
private def h438 : HereWit := (DF 7)
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_2610 2 [T,F] h438 = true := rfl
private def t439 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3257 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF))) (PR 3 2)) PF))) PF)
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2610 2 F [F,T,F] t439 = true := rfl
private def t440 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2625 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2633 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_2610 2 F [T,T,F] t440 = true := rfl
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_2610 2 F [T,F] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t434 : ShortTree := SN (some h435) t436 t437
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2610 2 F [F] t434 = true := checkShortTree_node_of h435_ok t436_ok t437_ok
private def t441 : ShortTree := (PR 7 0)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2610 2 F [T] t441 = true := rfl
private def t433 : ShortTree := SN none t434 t441
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2610 2 F [] t433 = true := checkShortTree_node_of rfl t434_ok t441_ok
private theorem st_2610_ok : ∃ st mv, certSigmaS10Tbl.get 2610 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2610) (mv := MF 2 F (LS (SW 3256 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t433) rfl (checkSigmaMove_freeze_of rfl rfl t433_ok)

private def st_2611 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F])] 1)
private def h444 : HereWit := (DF 3)
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_2611 1 [F] h444 = true := rfl
private def t445 : ShortTree := (PR 3 2)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2611 1 F [F,F] t445 = true := rfl
private def h447 : HereWit := (DF 4)
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_2611 1 [T,F] h447 = true := rfl
private def t448 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 3259 0 0 0 0 [4,0,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_2611 1 F [F,T,F] t448 = true := rfl
private def t449 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_2611 1 F [T,T,F] t449 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t449
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_2611 1 F [T,F] t446 = true := checkShortTree_node_of h447_ok t448_ok t449_ok
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2611 1 F [F] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t450 : ShortTree := (PR 4 0)
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_2611 1 F [T] t450 = true := rfl
private def t442 : ShortTree := SN none t443 t450
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2611 1 F [] t442 = true := checkShortTree_node_of rfl t443_ok t450_ok
private theorem st_2611_ok : ∃ st mv, certSigmaS10Tbl.get 2611 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2611) (mv := MF 1 F (LS (SW 3258 1 0 0 0 [4,5,7,6,0,3,1,2])) t442) rfl (checkSigmaMove_freeze_of rfl rfl t442_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 3260 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2612 sl4 = true := rfl

private def st_2613 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F])] 1)
private def h453 : HereWit := (DF 3)
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_2613 1 [F] h453 = true := rfl
private def t454 : ShortTree := (PR 3 2)
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2613 1 F [F,F] t454 = true := rfl
private def h456 : HereWit := (DF 4)
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_2613 1 [T,F] h456 = true := rfl
private def t457 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 3262 0 0 0 0 [0,4,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2613 1 F [F,T,F] t457 = true := rfl
private def t458 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2613 1 F [T,T,F] t458 = true := rfl
private def t455 : ShortTree := SN (some h456) t457 t458
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_2613 1 F [T,F] t455 = true := checkShortTree_node_of h456_ok t457_ok t458_ok
private def t452 : ShortTree := SN (some h453) t454 t455
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_2613 1 F [F] t452 = true := checkShortTree_node_of h453_ok t454_ok t455_ok
private def t459 : ShortTree := (PR 4 0)
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_2613 1 F [T] t459 = true := rfl
private def t451 : ShortTree := SN none t452 t459
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2613 1 F [] t451 = true := checkShortTree_node_of rfl t452_ok t459_ok
private theorem st_2613_ok : ∃ st mv, certSigmaS10Tbl.get 2613 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2613) (mv := MF 1 F (LS (SW 3261 1 0 0 0 [4,5,7,6,0,1,3,2])) t451) rfl (checkSigmaMove_freeze_of rfl rfl t451_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 3263 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2614 sl5 = true := rfl

private def st_2615 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def h462 : HereWit := (DF 3)
private theorem h462_ok : checkHereWit certSigmaS10Tbl st_2615 2 [F] h462 = true := rfl
private def t463 : ShortTree := (PR 3 2)
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_2615 2 F [F,F] t463 = true := rfl
private def h465 : HereWit := (DF 7)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_2615 2 [T,F] h465 = true := rfl
private def t466 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2615 2 F [F,T,F] t466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 3265 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 3266 1 0 0 0 [4,7,6,5,0,2,1,3]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2615 2 F [T,T,F] t467 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_2615 2 F [T,F] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t461 : ShortTree := SN (some h462) t463 t464
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_2615 2 F [F] t461 = true := checkShortTree_node_of h462_ok t463_ok t464_ok
private def t468 : ShortTree := (PR 7 0)
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2615 2 F [T] t468 = true := rfl
private def t460 : ShortTree := SN none t461 t468
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_2615 2 F [] t460 = true := checkShortTree_node_of rfl t461_ok t468_ok
private theorem st_2615_ok : ∃ st mv, certSigmaS10Tbl.get 2615 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2615) (mv := MF 2 F (LS (SW 3264 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t460) rfl (checkSigmaMove_freeze_of rfl rfl t460_ok)

private def st_2616 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def h471 : HereWit := (DF 4)
private theorem h471_ok : checkHereWit certSigmaS10Tbl st_2616 1 [F] h471 = true := rfl
private def t472 : ShortTree := (PR 4 2)
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_2616 1 F [F,F] t472 = true := rfl
private def h474 : HereWit := (DF 5)
private theorem h474_ok : checkHereWit certSigmaS10Tbl st_2616 1 [T,F] h474 = true := rfl
private def t475 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF))) (PR 4 2)) PF))) PF)
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2616 1 F [F,T,F] t475 = true := rfl
private def t476 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 3268 0 0 0 0 [0,1,2,3,4]))))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_2616 1 F [T,T,F] t476 = true := rfl
private def t473 : ShortTree := SN (some h474) t475 t476
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_2616 1 F [T,F] t473 = true := checkShortTree_node_of h474_ok t475_ok t476_ok
private def t470 : ShortTree := SN (some h471) t472 t473
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_2616 1 F [F] t470 = true := checkShortTree_node_of h471_ok t472_ok t473_ok
private def t477 : ShortTree := (PR 5 0)
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2616 1 F [T] t477 = true := rfl
private def t469 : ShortTree := SN none t470 t477
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2616 1 F [] t469 = true := checkShortTree_node_of rfl t470_ok t477_ok
private theorem st_2616_ok : ∃ st mv, certSigmaS10Tbl.get 2616 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2616) (mv := MF 1 F (LS (SW 3267 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t469) rfl (checkSigmaMove_freeze_of rfl rfl t469_ok)

private def st_2617 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def h480 : HereWit := (DF 4)
private theorem h480_ok : checkHereWit certSigmaS10Tbl st_2617 1 [F] h480 = true := rfl
private def t481 : ShortTree := (PR 4 2)
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_2617 1 F [F,F] t481 = true := rfl
private def h483 : HereWit := (DF 5)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_2617 1 [T,F] h483 = true := rfl
private def t484 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 5))) PF))) (PR 4 2)) PF))) PF)
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_2617 1 F [F,T,F] t484 = true := rfl
private def t485 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (HS (SW 3270 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2617 1 F [T,T,F] t485 = true := rfl
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_2617 1 F [T,F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t479 : ShortTree := SN (some h480) t481 t482
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_2617 1 F [F] t479 = true := checkShortTree_node_of h480_ok t481_ok t482_ok
private def t486 : ShortTree := (PR 5 0)
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_2617 1 F [T] t486 = true := rfl
private def t478 : ShortTree := SN none t479 t486
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2617 1 F [] t478 = true := checkShortTree_node_of rfl t479_ok t486_ok
private theorem st_2617_ok : ∃ st mv, certSigmaS10Tbl.get 2617 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2617) (mv := MF 1 F (LS (SW 3269 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t478) rfl (checkSigmaMove_freeze_of rfl rfl t478_ok)

private def st_2618 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def h489 : HereWit := (DF 3)
private theorem h489_ok : checkHereWit certSigmaS10Tbl st_2618 1 [F] h489 = true := rfl
private def t490 : ShortTree := (PR 3 2)
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_2618 1 F [F,F] t490 = true := rfl
private def h492 : HereWit := (DF 4)
private theorem h492_ok : checkHereWit certSigmaS10Tbl st_2618 1 [T,F] h492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 5))) PF))) (PR 3 2)) PF))) PF)
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_2618 1 F [F,T,F] t493 = true := rfl
private def t494 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2621 0 0 0 0 [0,1,4,2,3]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_2618 1 F [T,T,F] t494 = true := rfl
private def t491 : ShortTree := SN (some h492) t493 t494
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_2618 1 F [T,F] t491 = true := checkShortTree_node_of h492_ok t493_ok t494_ok
private def t488 : ShortTree := SN (some h489) t490 t491
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_2618 1 F [F] t488 = true := checkShortTree_node_of h489_ok t490_ok t491_ok
private def t495 : ShortTree := (PR 4 0)
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_2618 1 F [T] t495 = true := rfl
private def t487 : ShortTree := SN none t488 t495
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2618 1 F [] t487 = true := checkShortTree_node_of rfl t488_ok t495_ok
private theorem st_2618_ok : ∃ st mv, certSigmaS10Tbl.get 2618 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2618) (mv := MF 1 F (LS (SW 3271 0 1 0 0 [0,1,2,3,4,5,6,7])) t487) rfl (checkSigmaMove_freeze_of rfl rfl t487_ok)

private def st_2619 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def h498 : HereWit := (DF 0)
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_2619 0 [F] h498 = true := rfl
private def t499 : ShortTree := (PR 0 0)
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_2619 0 F [F,F] t499 = true := rfl
private def h501 : HereWit := (DF 0)
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_2619 0 [T,F] h501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_2619 0 F [F,T,F] t502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_2619 0 F [T,T,F] t503 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_2619 0 F [T,F] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t497 : ShortTree := SN (some h498) t499 t500
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_2619 0 F [F] t497 = true := checkShortTree_node_of h498_ok t499_ok t500_ok
private def t504 : ShortTree := (PR 0 0)
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_2619 0 F [T] t504 = true := rfl
private def t496 : ShortTree := SN none t497 t504
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_2619 0 F [] t496 = true := checkShortTree_node_of rfl t497_ok t504_ok
private theorem st_2619_ok : ∃ st mv, certSigmaS10Tbl.get 2619 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2619) (mv := MF 0 F (LS (SW 3272 0 0 0 0 [0,1,2,3,4])) t496) rfl (checkSigmaMove_freeze_of rfl rfl t496_ok)

private def st_2620 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def h507 : HereWit := (DF 3)
private theorem h507_ok : checkHereWit certSigmaS10Tbl st_2620 1 [F] h507 = true := rfl
private def t508 : ShortTree := (PR 3 2)
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_2620 1 F [F,F] t508 = true := rfl
private def h510 : HereWit := (DF 4)
private theorem h510_ok : checkHereWit certSigmaS10Tbl st_2620 1 [T,F] h510 = true := rfl
private def t511 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 4))) PF))) (PR 3 2)) PF))) PF)
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_2620 1 F [F,T,F] t511 = true := rfl
private def t512 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 2628 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_2620 1 F [T,T,F] t512 = true := rfl
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_2620 1 F [T,F] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t506 : ShortTree := SN (some h507) t508 t509
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_2620 1 F [F] t506 = true := checkShortTree_node_of h507_ok t508_ok t509_ok
private def t513 : ShortTree := (PR 4 0)
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_2620 1 F [T] t513 = true := rfl
private def t505 : ShortTree := SN none t506 t513
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_2620 1 F [] t505 = true := checkShortTree_node_of rfl t506_ok t513_ok
private theorem st_2620_ok : ∃ st mv, certSigmaS10Tbl.get 2620 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2620) (mv := MF 1 F (LS (SW 3273 0 1 0 0 [0,1,2,3,4,5,6,7])) t505) rfl (checkSigmaMove_freeze_of rfl rfl t505_ok)

private def st_2621 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def h516 : HereWit := (DF 0)
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_2621 0 [F] h516 = true := rfl
private def t517 : ShortTree := (PR 0 0)
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_2621 0 F [F,F] t517 = true := rfl
private def h519 : HereWit := (DF 0)
private theorem h519_ok : checkHereWit certSigmaS10Tbl st_2621 0 [T,F] h519 = true := rfl
private def t520 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_2621 0 F [F,T,F] t520 = true := rfl
private def t521 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_2621 0 F [T,T,F] t521 = true := rfl
private def t518 : ShortTree := SN (some h519) t520 t521
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_2621 0 F [T,F] t518 = true := checkShortTree_node_of h519_ok t520_ok t521_ok
private def t515 : ShortTree := SN (some h516) t517 t518
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_2621 0 F [F] t515 = true := checkShortTree_node_of h516_ok t517_ok t518_ok
private def t522 : ShortTree := (PR 0 0)
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_2621 0 F [T] t522 = true := rfl
private def t514 : ShortTree := SN none t515 t522
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2621 0 F [] t514 = true := checkShortTree_node_of rfl t515_ok t522_ok
private theorem st_2621_ok : ∃ st mv, certSigmaS10Tbl.get 2621 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2621) (mv := MF 0 F (LS (SW 3274 0 0 0 0 [0,1,2,3,4])) t514) rfl (checkSigmaMove_freeze_of rfl rfl t514_ok)

private def st_2622 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F])] 3)
private def t523 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3276 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF))) (PR 7 0)) PF))) (PR 7 0))
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_2622 2 F [] t523 = true := rfl
private theorem st_2622_ok : ∃ st mv, certSigmaS10Tbl.get 2622 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2622) (mv := MF 2 F (LS (SW 3275 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def sl6 : List SigmaMove := [
  (MF 2 T (LS (SW 3277 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2623 sl6 = true := rfl

private def st_2624 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F]] [] [F])] 3)
private def h526 : HereWit := (DF 3)
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_2624 2 [F] h526 = true := rfl
private def t527 : ShortTree := (PR 3 2)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_2624 2 F [F,F] t527 = true := rfl
private def h529 : HereWit := (DF 7)
private theorem h529_ok : checkHereWit certSigmaS10Tbl st_2624 2 [T,F] h529 = true := rfl
private def t530 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 3279 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3280 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF))) (PR 3 2)) PF))) PF)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_2624 2 F [F,T,F] t530 = true := rfl
private def t531 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 3281 1 0 0 0 [4,7,6,5,0,2,1,3]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_2624 2 F [T,T,F] t531 = true := rfl
private def t528 : ShortTree := SN (some h529) t530 t531
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_2624 2 F [T,F] t528 = true := checkShortTree_node_of h529_ok t530_ok t531_ok
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_2624 2 F [F] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t532 : ShortTree := (PR 7 0)
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_2624 2 F [T] t532 = true := rfl
private def t524 : ShortTree := SN none t525 t532
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_2624 2 F [] t524 = true := checkShortTree_node_of rfl t525_ok t532_ok
private theorem st_2624_ok : ∃ st mv, certSigmaS10Tbl.get 2624 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2624) (mv := MF 2 F (LS (SW 3278 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t524) rfl (checkSigmaMove_freeze_of rfl rfl t524_ok)

private def st_2625 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 1)
private def h535 : HereWit := (DF 4)
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_2625 1 [F] h535 = true := rfl
private def t536 : ShortTree := (PR 4 2)
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_2625 1 F [F,F] t536 = true := rfl
private def h538 : HereWit := (DF 5)
private theorem h538_ok : checkHereWit certSigmaS10Tbl st_2625 1 [T,F] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 8))) PF))) (PR 4 2)) PF))) PF)
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_2625 1 F [F,T,F] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_2625 1 F [T,T,F] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2625 1 F [T,F] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_2625 1 F [F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PR 5 0)
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_2625 1 F [T] t541 = true := rfl
private def t533 : ShortTree := SN none t534 t541
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_2625 1 F [] t533 = true := checkShortTree_node_of rfl t534_ok t541_ok
private theorem st_2625_ok : ∃ st mv, certSigmaS10Tbl.get 2625 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2625) (mv := MF 1 F (LS (SW 3282 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t533) rfl (checkSigmaMove_freeze_of rfl rfl t533_ok)

private def st_2626 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def h544 : HereWit := (DF 4)
private theorem h544_ok : checkHereWit certSigmaS10Tbl st_2626 1 [F] h544 = true := rfl
private def t545 : ShortTree := (PR 4 2)
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_2626 1 F [F,F] t545 = true := rfl
private def h547 : HereWit := (DF 5)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_2626 1 [T,F] h547 = true := rfl
private def t548 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 8)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 3284 0 0 0 0 [0,1,2,4,3])))) PF))) (PR 4 2)) PF))) PF)
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2626 1 F [F,T,F] t548 = true := rfl
private def t549 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2626 1 F [T,T,F] t549 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2626 1 F [T,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t543 : ShortTree := SN (some h544) t545 t546
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_2626 1 F [F] t543 = true := checkShortTree_node_of h544_ok t545_ok t546_ok
private def t550 : ShortTree := (PR 5 0)
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_2626 1 F [T] t550 = true := rfl
private def t542 : ShortTree := SN none t543 t550
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_2626 1 F [] t542 = true := checkShortTree_node_of rfl t543_ok t550_ok
private theorem st_2626_ok : ∃ st mv, certSigmaS10Tbl.get 2626 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2626) (mv := MF 1 F (LS (SW 3283 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t542) rfl (checkSigmaMove_freeze_of rfl rfl t542_ok)

private def st_2627 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F])] 1)
private def h553 : HereWit := (DF 3)
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_2627 1 [F] h553 = true := rfl
private def t554 : ShortTree := (PR 3 2)
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_2627 1 F [F,F] t554 = true := rfl
private def h556 : HereWit := (DF 4)
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_2627 1 [T,F] h556 = true := rfl
private def t557 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 3286 0 0 0 0 [0,4,1,3,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2619 0 0 0 0 [0,4,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_2627 1 F [F,T,F] t557 = true := rfl
private def t558 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_2627 1 F [T,T,F] t558 = true := rfl
private def t555 : ShortTree := SN (some h556) t557 t558
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_2627 1 F [T,F] t555 = true := checkShortTree_node_of h556_ok t557_ok t558_ok
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_2627 1 F [F] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t559 : ShortTree := (PR 4 0)
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_2627 1 F [T] t559 = true := rfl
private def t551 : ShortTree := SN none t552 t559
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_2627 1 F [] t551 = true := checkShortTree_node_of rfl t552_ok t559_ok
private theorem st_2627_ok : ∃ st mv, certSigmaS10Tbl.get 2627 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2627) (mv := MF 1 F (LS (SW 3285 1 0 0 0 [4,5,7,6,0,1,3,2])) t551) rfl (checkSigmaMove_freeze_of rfl rfl t551_ok)

private def st_2628 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 0)
private def h562 : HereWit := (DF 0)
private theorem h562_ok : checkHereWit certSigmaS10Tbl st_2628 0 [F] h562 = true := rfl
private def t563 : ShortTree := (PR 0 0)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_2628 0 F [F,F] t563 = true := rfl
private def h565 : HereWit := (DF 0)
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_2628 0 [T,F] h565 = true := rfl
private def t566 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_2628 0 F [F,T,F] t566 = true := rfl
private def t567 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_2628 0 F [T,T,F] t567 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t567
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_2628 0 F [T,F] t564 = true := checkShortTree_node_of h565_ok t566_ok t567_ok
private def t561 : ShortTree := SN (some h562) t563 t564
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_2628 0 F [F] t561 = true := checkShortTree_node_of h562_ok t563_ok t564_ok
private def t568 : ShortTree := (PR 0 0)
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_2628 0 F [T] t568 = true := rfl
private def t560 : ShortTree := SN none t561 t568
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_2628 0 F [] t560 = true := checkShortTree_node_of rfl t561_ok t568_ok
private theorem st_2628_ok : ∃ st mv, certSigmaS10Tbl.get 2628 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2628) (mv := MF 0 F (LS (SW 3287 0 0 0 0 [0,1,2,3,4])) t560) rfl (checkSigmaMove_freeze_of rfl rfl t560_ok)

private def st_2629 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F])] 3)
private def h571 : HereWit := (DF 3)
private theorem h571_ok : checkHereWit certSigmaS10Tbl st_2629 2 [F] h571 = true := rfl
private def t572 : ShortTree := (PR 3 2)
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_2629 2 F [F,F] t572 = true := rfl
private def h574 : HereWit := (DF 7)
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_2629 2 [T,F] h574 = true := rfl
private def t575 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 3289 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2617 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF))) (PR 3 2)) PF))) PF)
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2629 2 F [F,T,F] t575 = true := rfl
private def t576 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2626 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_2629 2 F [T,T,F] t576 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t576
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2629 2 F [T,F] t573 = true := checkShortTree_node_of h574_ok t575_ok t576_ok
private def t570 : ShortTree := SN (some h571) t572 t573
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_2629 2 F [F] t570 = true := checkShortTree_node_of h571_ok t572_ok t573_ok
private def t577 : ShortTree := (PR 7 0)
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2629 2 F [T] t577 = true := rfl
private def t569 : ShortTree := SN none t570 t577
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_2629 2 F [] t569 = true := checkShortTree_node_of rfl t570_ok t577_ok
private theorem st_2629_ok : ∃ st mv, certSigmaS10Tbl.get 2629 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2629) (mv := MF 2 F (LS (SW 3288 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t569) rfl (checkSigmaMove_freeze_of rfl rfl t569_ok)

private def st_2630 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def h580 : HereWit := (DF 3)
private theorem h580_ok : checkHereWit certSigmaS10Tbl st_2630 1 [F] h580 = true := rfl
private def t581 : ShortTree := (PR 3 2)
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_2630 1 F [F,F] t581 = true := rfl
private def h583 : HereWit := (DF 4)
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_2630 1 [T,F] h583 = true := rfl
private def t584 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 4))) PF))) (PR 3 2)) PF))) PF)
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2630 1 F [F,T,F] t584 = true := rfl
private def t585 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 3284 0 0 0 0 [4,0,3,1,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2630 1 F [T,T,F] t585 = true := rfl
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_2630 1 F [T,F] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t579 : ShortTree := SN (some h580) t581 t582
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2630 1 F [F] t579 = true := checkShortTree_node_of h580_ok t581_ok t582_ok
private def t586 : ShortTree := (PR 4 0)
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2630 1 F [T] t586 = true := rfl
private def t578 : ShortTree := SN none t579 t586
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2630 1 F [] t578 = true := checkShortTree_node_of rfl t579_ok t586_ok
private theorem st_2630_ok : ∃ st mv, certSigmaS10Tbl.get 2630 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2630) (mv := MF 1 F (LS (SW 3290 1 0 0 0 [4,5,7,6,0,3,1,2])) t578) rfl (checkSigmaMove_freeze_of rfl rfl t578_ok)

private def st_2631 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F])] 1)
private def h589 : HereWit := (DF 3)
private theorem h589_ok : checkHereWit certSigmaS10Tbl st_2631 1 [F] h589 = true := rfl
private def t590 : ShortTree := (PR 3 2)
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_2631 1 F [F,F] t590 = true := rfl
private def h592 : HereWit := (DF 4)
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_2631 1 [T,F] h592 = true := rfl
private def t593 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 3292 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 3270 0 0 0 0 [4,0,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_2631 1 F [F,T,F] t593 = true := rfl
private def t594 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2631 1 F [T,T,F] t594 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t594
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2631 1 F [T,F] t591 = true := checkShortTree_node_of h592_ok t593_ok t594_ok
private def t588 : ShortTree := SN (some h589) t590 t591
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_2631 1 F [F] t588 = true := checkShortTree_node_of h589_ok t590_ok t591_ok
private def t595 : ShortTree := (PR 4 0)
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_2631 1 F [T] t595 = true := rfl
private def t587 : ShortTree := SN none t588 t595
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2631 1 F [] t587 = true := checkShortTree_node_of rfl t588_ok t595_ok
private theorem st_2631_ok : ∃ st mv, certSigmaS10Tbl.get 2631 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2631) (mv := MF 1 F (LS (SW 3291 1 0 0 0 [4,5,7,6,0,3,1,2])) t587) rfl (checkSigmaMove_freeze_of rfl rfl t587_ok)

private def st_2632 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def t597 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 3294 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF) (PR 7 0)))
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_2632 2 F [F] t597 = true := rfl
private def t598 : ShortTree := (PR 7 0)
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_2632 2 F [T] t598 = true := rfl
private def t596 : ShortTree := SN none t597 t598
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2632 2 F [] t596 = true := checkShortTree_node_of rfl t597_ok t598_ok
private theorem st_2632_ok : ∃ st mv, certSigmaS10Tbl.get 2632 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2632) (mv := MF 2 F (LS (SW 3293 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t596) rfl (checkSigmaMove_freeze_of rfl rfl t596_ok)

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 3295 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2633 sl7 = true := rfl

private def st_2634 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def t599 : ShortTree := (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 3297 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 7 0)))
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_2634 2 F [] t599 = true := rfl
private theorem st_2634_ok : ∃ st mv, certSigmaS10Tbl.get 2634 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2634) (mv := MF 2 F (LS (SW 3296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t599) rfl (checkSigmaMove_freeze_of rfl rfl t599_ok)

private def sl8 : List SigmaMove := [
  (MF 1 F (LS (SW 3298 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 6 0) (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) (PR 4 2)) (PR 5 0)))),
  (MF 1 F (LS (SW 3299 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) (PR 3 2)) (PR 4 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2635 sl8 = true := rfl

private def st_2637 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F])] 3)
private def h602 : HereWit := (DF 3)
private theorem h602_ok : checkHereWit certSigmaS10Tbl st_2637 2 [F] h602 = true := rfl
private def t603 : ShortTree := (PL 3 1)
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,F] t603 = true := rfl
private def h605 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_2637 2 [F,T] h605 = true := rfl
private def h607 : HereWit := (DF 7)
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_2637 2 [F,T,F] h607 = true := rfl
private def t608 : ShortTree := (PL 7 0)
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,F] t608 = true := rfl
private def h610 : HereWit := (DF 3)
private theorem h610_ok : checkHereWit certSigmaS10Tbl st_2637 2 [F,T,F,T] h610 = true := rfl
private def t611 : ShortTree := PF
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,T,F] t611 = true := rfl
private def h613 : HereWit := (DF 7)
private theorem h613_ok : checkHereWit certSigmaS10Tbl st_2637 2 [F,T,F,T,T] h613 = true := rfl
private def h615 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h615_ok : checkHereWit certSigmaS10Tbl st_2637 2 [F,T,F,T,T,F] h615 = true := rfl
private def t616 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)))
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,T,T,F,F] t616 = true := rfl
private def t617 : ShortTree := PF
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,T,T,F,T] t617 = true := rfl
private def t614 : ShortTree := SN (some h615) t616 t617
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,T,T,F] t614 = true := checkShortTree_node_of h615_ok t616_ok t617_ok
private def t618 : ShortTree := PF
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,T,T,T] t618 = true := rfl
private def t612 : ShortTree := SN (some h613) t614 t618
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,T,T] t612 = true := checkShortTree_node_of h613_ok t614_ok t618_ok
private def t609 : ShortTree := SN (some h610) t611 t612
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F,T] t609 = true := checkShortTree_node_of h610_ok t611_ok t612_ok
private def t606 : ShortTree := SN (some h607) t608 t609
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,F] t606 = true := checkShortTree_node_of h607_ok t608_ok t609_ok
private def t619 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T,T] t619 = true := rfl
private def t604 : ShortTree := SN (some h605) t606 t619
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F,T] t604 = true := checkShortTree_node_of h605_ok t606_ok t619_ok
private def t601 : ShortTree := SN (some h602) t603 t604
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [F] t601 = true := checkShortTree_node_of h602_ok t603_ok t604_ok
private def h621 : HereWit := (DF 7)
private theorem h621_ok : checkHereWit certSigmaS10Tbl st_2637 2 [T] h621 = true := rfl
private def t622 : ShortTree := (PL 7 0)
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [T,F] t622 = true := rfl
private def h624 : HereWit := (DF 7)
private theorem h624_ok : checkHereWit certSigmaS10Tbl st_2637 2 [T,T] h624 = true := rfl
private def h626 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_2637 2 [T,T,F] h626 = true := rfl
private def t627 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) (SN (some (DF 3)) PF (SL (HS (SW 2635 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF)) PF) PF)))
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [T,T,F,F] t627 = true := rfl
private def t628 : ShortTree := PF
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [T,T,F,T] t628 = true := rfl
private def t625 : ShortTree := SN (some h626) t627 t628
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [T,T,F] t625 = true := checkShortTree_node_of h626_ok t627_ok t628_ok
private def t629 : ShortTree := PF
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [T,T,T] t629 = true := rfl
private def t623 : ShortTree := SN (some h624) t625 t629
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [T,T] t623 = true := checkShortTree_node_of h624_ok t625_ok t629_ok
private def t620 : ShortTree := SN (some h621) t622 t623
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [T] t620 = true := checkShortTree_node_of h621_ok t622_ok t623_ok
private def t600 : ShortTree := SN none t601 t620
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_2637 2 T [] t600 = true := checkShortTree_node_of rfl t601_ok t620_ok
private theorem st_2637_ok : ∃ st mv, certSigmaS10Tbl.get 2637 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2637) (mv := MF 2 T (LS (SW 3300 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t600) rfl (checkSigmaMove_freeze_of rfl rfl t600_ok)

private def sl9 : List SigmaMove := [
  (MF 1 F (LS (SW 3301 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) (PR 3 2)) (PR 4 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2638 sl9 = true := rfl

private def st_2639 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F])] 3)
private def t631 : ShortTree := (PR 7 0)
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [F] t631 = true := rfl
private def h633 : HereWit := (DF 7)
private theorem h633_ok : checkHereWit certSigmaS10Tbl st_2639 2 [T] h633 = true := rfl
private def h635 : HereWit := (DF 7)
private theorem h635_ok : checkHereWit certSigmaS10Tbl st_2639 2 [F,T] h635 = true := rfl
private def t636 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (HD (BP 0 [(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HS (SW 3303 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF)) PF))) (PR 7 0)) PF)))
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [F,F,T] t636 = true := rfl
private def t637 : ShortTree := (PR 3 2)
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [T,F,T] t637 = true := rfl
private def t634 : ShortTree := SN (some h635) t636 t637
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [F,T] t634 = true := checkShortTree_node_of h635_ok t636_ok t637_ok
private def h639 : HereWit := (HD (BP 0 [(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_2639 2 [T,T] h639 = true := rfl
private def h641 : HereWit := (DF 7)
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_2639 2 [F,T,T] h641 = true := rfl
private def t642 : ShortTree := (PR 7 0)
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [F,F,T,T] t642 = true := rfl
private def t643 : ShortTree := (SN (some (DF 7)) (SN (some (HS (SW 2654 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HS (SW 2662 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SL (DF 3)) PF) PF)) PF))) PF) PF)
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [T,F,T,T] t643 = true := rfl
private def t640 : ShortTree := SN (some h641) t642 t643
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [F,T,T] t640 = true := checkShortTree_node_of h641_ok t642_ok t643_ok
private def t644 : ShortTree := PF
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [T,T,T] t644 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t644
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [T,T] t638 = true := checkShortTree_node_of h639_ok t640_ok t644_ok
private def t632 : ShortTree := SN (some h633) t634 t638
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [T] t632 = true := checkShortTree_node_of h633_ok t634_ok t638_ok
private def t630 : ShortTree := SN none t631 t632
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_2639 2 F [] t630 = true := checkShortTree_node_of rfl t631_ok t632_ok
private theorem st_2639_ok : ∃ st mv, certSigmaS10Tbl.get 2639 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2639) (mv := MF 2 F (LS (SW 3302 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def st_2640 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F])] 1)
private def h647 : HereWit := (DF 3)
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_2640 1 [F] h647 = true := rfl
private def t648 : ShortTree := (PL 3 1)
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_2640 1 T [F,F] t648 = true := rfl
private def h650 : HereWit := (DF 4)
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_2640 1 [F,T] h650 = true := rfl
private def t651 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 3305 0 0 0 0 [4,0,1,3,2])))) PF) PF))) PF) PF)))
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_2640 1 T [F,T,F] t651 = true := rfl
private def t652 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2640 1 T [F,T,T] t652 = true := rfl
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_2640 1 T [F,T] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t646 : ShortTree := SN (some h647) t648 t649
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_2640 1 T [F] t646 = true := checkShortTree_node_of h647_ok t648_ok t649_ok
private def t653 : ShortTree := (PL 4 0)
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2640 1 T [T] t653 = true := rfl
private def t645 : ShortTree := SN none t646 t653
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_2640 1 T [] t645 = true := checkShortTree_node_of rfl t646_ok t653_ok
private theorem st_2640_ok : ∃ st mv, certSigmaS10Tbl.get 2640 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2640) (mv := MF 1 T (LS (SW 3304 1 0 0 0 [4,5,7,6,0,3,1,2])) t645) rfl (checkSigmaMove_freeze_of rfl rfl t645_ok)

private def sl10 : List SigmaMove := [
  (MF 1 T (LS (SW 3306 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 4)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF))) (PL 4 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2641 sl10 = true := rfl

private def st_2642 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F])] 1)
private def h656 : HereWit := (DF 3)
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_2642 1 [F] h656 = true := rfl
private def t657 : ShortTree := (PL 3 1)
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2642 1 T [F,F] t657 = true := rfl
private def h659 : HereWit := (DF 4)
private theorem h659_ok : checkHereWit certSigmaS10Tbl st_2642 1 [F,T] h659 = true := rfl
private def t660 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 3308 0 0 0 0 [0,4,1,3,2])))) PF) PF))) PF) PF)))
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2642 1 T [F,T,F] t660 = true := rfl
private def t661 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_2642 1 T [F,T,T] t661 = true := rfl
private def t658 : ShortTree := SN (some h659) t660 t661
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_2642 1 T [F,T] t658 = true := checkShortTree_node_of h659_ok t660_ok t661_ok
private def t655 : ShortTree := SN (some h656) t657 t658
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2642 1 T [F] t655 = true := checkShortTree_node_of h656_ok t657_ok t658_ok
private def t662 : ShortTree := (PL 4 0)
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2642 1 T [T] t662 = true := rfl
private def t654 : ShortTree := SN none t655 t662
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_2642 1 T [] t654 = true := checkShortTree_node_of rfl t655_ok t662_ok
private theorem st_2642_ok : ∃ st mv, certSigmaS10Tbl.get 2642 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2642) (mv := MF 1 T (LS (SW 3307 1 0 0 0 [4,5,7,6,0,1,3,2])) t654) rfl (checkSigmaMove_freeze_of rfl rfl t654_ok)

private def sl11 : List SigmaMove := [
  (MF 1 T (LS (SW 3309 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 4)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF))) (PL 4 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2643 sl11 = true := rfl

private def st_2644 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def t664 : ShortTree := (PR 7 0)
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_2644 2 F [F] t664 = true := rfl
private def h666 : HereWit := (DF 7)
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_2644 2 [T] h666 = true := rfl
private def t667 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) (PR 7 0)) PF))) (PR 3 2))
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2644 2 F [F,T] t667 = true := rfl
private def t668 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (HS (SW 3311 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HS (SW 3312 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2644 2 F [T,T] t668 = true := rfl
private def t665 : ShortTree := SN (some h666) t667 t668
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2644 2 F [T] t665 = true := checkShortTree_node_of h666_ok t667_ok t668_ok
private def t663 : ShortTree := SN none t664 t665
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_2644 2 F [] t663 = true := checkShortTree_node_of rfl t664_ok t665_ok
private theorem st_2644_ok : ∃ st mv, certSigmaS10Tbl.get 2644 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2644) (mv := MF 2 F (LS (SW 3310 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t663) rfl (checkSigmaMove_freeze_of rfl rfl t663_ok)

private def st_2645 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def h671 : HereWit := (DF 4)
private theorem h671_ok : checkHereWit certSigmaS10Tbl st_2645 1 [F] h671 = true := rfl
private def t672 : ShortTree := (PL 4 1)
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_2645 1 T [F,F] t672 = true := rfl
private def h674 : HereWit := (DF 5)
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_2645 1 [F,T] h674 = true := rfl
private def t675 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) PF)))
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2645 1 T [F,T,F] t675 = true := rfl
private def t676 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 3314 0 0 0 0 [0,1,2,3,4]))))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2645 1 T [F,T,T] t676 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_2645 1 T [F,T] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t670 : ShortTree := SN (some h671) t672 t673
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2645 1 T [F] t670 = true := checkShortTree_node_of h671_ok t672_ok t673_ok
private def t677 : ShortTree := (PL 5 0)
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2645 1 T [T] t677 = true := rfl
private def t669 : ShortTree := SN none t670 t677
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2645 1 T [] t669 = true := checkShortTree_node_of rfl t670_ok t677_ok
private theorem st_2645_ok : ∃ st mv, certSigmaS10Tbl.get 2645 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2645) (mv := MF 1 T (LS (SW 3313 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t669) rfl (checkSigmaMove_freeze_of rfl rfl t669_ok)

private def st_2646 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def t679 : ShortTree := (PR 5 0)
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_2646 1 F [F] t679 = true := rfl
private def h681 : HereWit := (DF 5)
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_2646 1 [T] h681 = true := rfl
private def t682 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2646 1 F [F,T] t682 = true := rfl
private def t683 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (HS (SW 3316 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_2646 1 F [T,T] t683 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t683
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2646 1 F [T] t680 = true := checkShortTree_node_of h681_ok t682_ok t683_ok
private def t678 : ShortTree := SN none t679 t680
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_2646 1 F [] t678 = true := checkShortTree_node_of rfl t679_ok t680_ok
private theorem st_2646_ok : ∃ st mv, certSigmaS10Tbl.get 2646 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2646) (mv := MF 1 F (LS (SW 3315 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t678) rfl (checkSigmaMove_freeze_of rfl rfl t678_ok)

private def st_2647 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def h686 : HereWit := (DF 3)
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_2647 1 [F] h686 = true := rfl
private def t687 : ShortTree := (PL 3 1)
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2647 1 T [F,F] t687 = true := rfl
private def h689 : HereWit := (DF 4)
private theorem h689_ok : checkHereWit certSigmaS10Tbl st_2647 1 [F,T] h689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF))) PF) PF)))
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2647 1 T [F,T,F] t690 = true := rfl
private def t691 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2650 0 0 0 0 [0,1,4,2,3]))))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2647 1 T [F,T,T] t691 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_2647 1 T [F,T] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2647 1 T [F] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t692 : ShortTree := (PL 4 0)
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_2647 1 T [T] t692 = true := rfl
private def t684 : ShortTree := SN none t685 t692
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2647 1 T [] t684 = true := checkShortTree_node_of rfl t685_ok t692_ok
private theorem st_2647_ok : ∃ st mv, certSigmaS10Tbl.get 2647 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2647) (mv := MF 1 T (LS (SW 3317 0 1 0 0 [0,1,2,3,4,5,6,7])) t684) rfl (checkSigmaMove_freeze_of rfl rfl t684_ok)

private def st_2648 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t694 : ShortTree := (PR 0 0)
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_2648 0 F [F] t694 = true := rfl
private def h696 : HereWit := (DF 0)
private theorem h696_ok : checkHereWit certSigmaS10Tbl st_2648 0 [T] h696 = true := rfl
private def t697 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_2648 0 F [F,T] t697 = true := rfl
private def t698 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2648 0 F [T,T] t698 = true := rfl
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2648 0 F [T] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t693 : ShortTree := SN none t694 t695
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2648 0 F [] t693 = true := checkShortTree_node_of rfl t694_ok t695_ok
private theorem st_2648_ok : ∃ st mv, certSigmaS10Tbl.get 2648 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2648) (mv := MF 0 F (LS (SW 3318 0 0 0 0 [0,1,2,3,4])) t693) rfl (checkSigmaMove_freeze_of rfl rfl t693_ok)

private def st_2649 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def t700 : ShortTree := (PR 4 0)
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2649 1 F [F] t700 = true := rfl
private def h702 : HereWit := (DF 4)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_2649 1 [T] h702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_2649 1 F [F,T] t703 = true := rfl
private def t704 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 2657 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_2649 1 F [T,T] t704 = true := rfl
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2649 1 F [T] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def t699 : ShortTree := SN none t700 t701
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_2649 1 F [] t699 = true := checkShortTree_node_of rfl t700_ok t701_ok
private theorem st_2649_ok : ∃ st mv, certSigmaS10Tbl.get 2649 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2649) (mv := MF 1 F (LS (SW 3319 0 1 0 0 [0,1,2,3,4,5,6,7])) t699) rfl (checkSigmaMove_freeze_of rfl rfl t699_ok)

private def st_2650 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t706 : ShortTree := (PR 0 0)
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_2650 0 F [F] t706 = true := rfl
private def h708 : HereWit := (DF 0)
private theorem h708_ok : checkHereWit certSigmaS10Tbl st_2650 0 [T] h708 = true := rfl
private def t709 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_2650 0 F [F,T] t709 = true := rfl
private def t710 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_2650 0 F [T,T] t710 = true := rfl
private def t707 : ShortTree := SN (some h708) t709 t710
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_2650 0 F [T] t707 = true := checkShortTree_node_of h708_ok t709_ok t710_ok
private def t705 : ShortTree := SN none t706 t707
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2650 0 F [] t705 = true := checkShortTree_node_of rfl t706_ok t707_ok
private theorem st_2650_ok : ∃ st mv, certSigmaS10Tbl.get 2650 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2650) (mv := MF 0 F (LS (SW 3320 0 0 0 0 [0,1,2,3,4])) t705) rfl (checkSigmaMove_freeze_of rfl rfl t705_ok)

private def sl12 : List SigmaMove := [
  (MF 2 T (LS (SW 3321 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 2651 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 2 T (LS (SW 3322 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 2652 sl13 = true := rfl

private def st_2653 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F]] [] [F])] 3)
private def h713 : HereWit := (DF 3)
private theorem h713_ok : checkHereWit certSigmaS10Tbl st_2653 2 [F] h713 = true := rfl
private def t714 : ShortTree := (PL 3 1)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_2653 2 T [F,F] t714 = true := rfl
private def h716 : HereWit := (DF 7)
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_2653 2 [F,T] h716 = true := rfl
private def t717 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 3324 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF) PF))) PF) PF)))
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_2653 2 T [F,T,F] t717 = true := rfl
private def t718 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3325 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 3326 1 0 0 0 [4,7,6,5,0,2,1,3]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_2653 2 T [F,T,T] t718 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2653 2 T [F,T] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t712 : ShortTree := SN (some h713) t714 t715
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2653 2 T [F] t712 = true := checkShortTree_node_of h713_ok t714_ok t715_ok
private def t719 : ShortTree := (PL 7 0)
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_2653 2 T [T] t719 = true := rfl
private def t711 : ShortTree := SN none t712 t719
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_2653 2 T [] t711 = true := checkShortTree_node_of rfl t712_ok t719_ok
private theorem st_2653_ok : ∃ st mv, certSigmaS10Tbl.get 2653 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2653) (mv := MF 2 T (LS (SW 3323 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t711) rfl (checkSigmaMove_freeze_of rfl rfl t711_ok)

private def st_2654 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 1)
private def h722 : HereWit := (DF 4)
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_2654 1 [F] h722 = true := rfl
private def t723 : ShortTree := (PL 4 1)
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_2654 1 T [F,F] t723 = true := rfl
private def h725 : HereWit := (DF 5)
private theorem h725_ok : checkHereWit certSigmaS10Tbl st_2654 1 [F,T] h725 = true := rfl
private def t726 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 8))) PF) PF))) PF) PF)))
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2654 1 T [F,T,F] t726 = true := rfl
private def t727 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_2654 1 T [F,T,T] t727 = true := rfl
private def t724 : ShortTree := SN (some h725) t726 t727
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2654 1 T [F,T] t724 = true := checkShortTree_node_of h725_ok t726_ok t727_ok
private def t721 : ShortTree := SN (some h722) t723 t724
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_2654 1 T [F] t721 = true := checkShortTree_node_of h722_ok t723_ok t724_ok
private def t728 : ShortTree := (PL 5 0)
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2654 1 T [T] t728 = true := rfl
private def t720 : ShortTree := SN none t721 t728
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2654 1 T [] t720 = true := checkShortTree_node_of rfl t721_ok t728_ok
private theorem st_2654_ok : ∃ st mv, certSigmaS10Tbl.get 2654 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2654) (mv := MF 1 T (LS (SW 3327 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t720) rfl (checkSigmaMove_freeze_of rfl rfl t720_ok)

private def st_2655 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def t730 : ShortTree := (PR 5 0)
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2655 1 F [F] t730 = true := rfl
private def h732 : HereWit := (DF 5)
private theorem h732_ok : checkHereWit certSigmaS10Tbl st_2655 1 [T] h732 = true := rfl
private def t733 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (HS (SW 3329 0 0 0 0 [0,1,2,4,3]))) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_2655 1 F [F,T] t733 = true := rfl
private def t734 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2655 1 F [T,T] t734 = true := rfl
private def t731 : ShortTree := SN (some h732) t733 t734
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2655 1 F [T] t731 = true := checkShortTree_node_of h732_ok t733_ok t734_ok
private def t729 : ShortTree := SN none t730 t731
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_2655 1 F [] t729 = true := checkShortTree_node_of rfl t730_ok t731_ok
private theorem st_2655_ok : ∃ st mv, certSigmaS10Tbl.get 2655 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2655) (mv := MF 1 F (LS (SW 3328 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t729) rfl (checkSigmaMove_freeze_of rfl rfl t729_ok)

private def st_2656 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F])] 1)
private def t736 : ShortTree := (PR 4 0)
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_2656 1 F [F] t736 = true := rfl
private def h738 : HereWit := (DF 4)
private theorem h738_ok : checkHereWit certSigmaS10Tbl st_2656 1 [T] h738 = true := rfl
private def t739 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 3331 0 0 0 0 [0,4,1,3,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (HS (SW 2648 0 0 0 0 [0,4,1,3,2]))) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_2656 1 F [F,T] t739 = true := rfl
private def t740 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_2656 1 F [T,T] t740 = true := rfl
private def t737 : ShortTree := SN (some h738) t739 t740
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_2656 1 F [T] t737 = true := checkShortTree_node_of h738_ok t739_ok t740_ok
private def t735 : ShortTree := SN none t736 t737
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_2656 1 F [] t735 = true := checkShortTree_node_of rfl t736_ok t737_ok
private theorem st_2656_ok : ∃ st mv, certSigmaS10Tbl.get 2656 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2656) (mv := MF 1 F (LS (SW 3330 1 0 0 0 [4,5,7,6,0,1,3,2])) t735) rfl (checkSigmaMove_freeze_of rfl rfl t735_ok)

private def st_2657 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 0)
private def t742 : ShortTree := (PR 0 0)
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2657 0 F [F] t742 = true := rfl
private def h744 : HereWit := (DF 0)
private theorem h744_ok : checkHereWit certSigmaS10Tbl st_2657 0 [T] h744 = true := rfl
private def t745 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2657 0 F [F,T] t745 = true := rfl
private def t746 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_2657 0 F [T,T] t746 = true := rfl
private def t743 : ShortTree := SN (some h744) t745 t746
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2657 0 F [T] t743 = true := checkShortTree_node_of h744_ok t745_ok t746_ok
private def t741 : ShortTree := SN none t742 t743
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_2657 0 F [] t741 = true := checkShortTree_node_of rfl t742_ok t743_ok
private theorem st_2657_ok : ∃ st mv, certSigmaS10Tbl.get 2657 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2657) (mv := MF 0 F (LS (SW 3332 0 0 0 0 [0,1,2,3,4])) t741) rfl (checkSigmaMove_freeze_of rfl rfl t741_ok)

private def st_2658 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F])] 3)
private def h749 : HereWit := (DF 3)
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_2658 2 [F] h749 = true := rfl
private def t750 : ShortTree := (PL 3 1)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_2658 2 T [F,F] t750 = true := rfl
private def h752 : HereWit := (DF 7)
private theorem h752_ok : checkHereWit certSigmaS10Tbl st_2658 2 [F,T] h752 = true := rfl
private def t753 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2655 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2646 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF))) PF) PF)))
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2658 2 T [F,T,F] t753 = true := rfl
private def t754 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3334 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2658 2 T [F,T,T] t754 = true := rfl
private def t751 : ShortTree := SN (some h752) t753 t754
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2658 2 T [F,T] t751 = true := checkShortTree_node_of h752_ok t753_ok t754_ok
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2658 2 T [F] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t755 : ShortTree := (PL 7 0)
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_2658 2 T [T] t755 = true := rfl
private def t747 : ShortTree := SN none t748 t755
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2658 2 T [] t747 = true := checkShortTree_node_of rfl t748_ok t755_ok
private theorem st_2658_ok : ∃ st mv, certSigmaS10Tbl.get 2658 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2658) (mv := MF 2 T (LS (SW 3333 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t747) rfl (checkSigmaMove_freeze_of rfl rfl t747_ok)

private def st_2659 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F])] 1)
private def t757 : ShortTree := (PR 4 0)
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_2659 1 F [F] t757 = true := rfl
private def h759 : HereWit := (DF 4)
private theorem h759_ok : checkHereWit certSigmaS10Tbl st_2659 1 [T] h759 = true := rfl
private def t760 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 3336 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (HS (SW 3316 0 0 0 0 [4,0,1,3,2]))) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_2659 1 F [F,T] t760 = true := rfl
private def t761 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_2659 1 F [T,T] t761 = true := rfl
private def t758 : ShortTree := SN (some h759) t760 t761
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_2659 1 F [T] t758 = true := checkShortTree_node_of h759_ok t760_ok t761_ok
private def t756 : ShortTree := SN none t757 t758
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2659 1 F [] t756 = true := checkShortTree_node_of rfl t757_ok t758_ok
private theorem st_2659_ok : ∃ st mv, certSigmaS10Tbl.get 2659 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2659) (mv := MF 1 F (LS (SW 3335 1 0 0 0 [4,5,7,6,0,3,1,2])) t756) rfl (checkSigmaMove_freeze_of rfl rfl t756_ok)

private def st_2660 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def t763 : ShortTree := (PR 4 0)
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_2660 1 F [F] t763 = true := rfl
private def h765 : HereWit := (DF 4)
private theorem h765_ok : checkHereWit certSigmaS10Tbl st_2660 1 [T] h765 = true := rfl
private def t766 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_2660 1 F [F,T] t766 = true := rfl
private def t767 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 3329 0 0 0 0 [4,0,3,1,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_2660 1 F [T,T] t767 = true := rfl
private def t764 : ShortTree := SN (some h765) t766 t767
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_2660 1 F [T] t764 = true := checkShortTree_node_of h765_ok t766_ok t767_ok
private def t762 : ShortTree := SN none t763 t764
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_2660 1 F [] t762 = true := checkShortTree_node_of rfl t763_ok t764_ok
private theorem st_2660_ok : ∃ st mv, certSigmaS10Tbl.get 2660 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2660) (mv := MF 1 F (LS (SW 3337 1 0 0 0 [4,5,7,6,0,3,1,2])) t762) rfl (checkSigmaMove_freeze_of rfl rfl t762_ok)

private def st_2661 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def t769 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 3339 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)))
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_2661 2 T [F] t769 = true := rfl
private def t770 : ShortTree := (PL 7 0)
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_2661 2 T [T] t770 = true := rfl
private def t768 : ShortTree := SN none t769 t770
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_2661 2 T [] t768 = true := checkShortTree_node_of rfl t769_ok t770_ok
private theorem st_2661_ok : ∃ st mv, certSigmaS10Tbl.get 2661 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2661) (mv := MF 2 T (LS (SW 3338 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t768) rfl (checkSigmaMove_freeze_of rfl rfl t768_ok)

private def sl14 : List SigmaMove := [
  (MF 1 T (LS (SW 3340 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (PL 4 1) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 5)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF))) (PL 5 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 2662 sl14 = true := rfl

theorem sigmaS10P29_ok :
    ∀ i, 2593 ≤ i → i < 2663 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2627
  · 
    by_cases h1 : i < 2610
    · 
      by_cases h2 : i < 2601
      · 
        by_cases h3 : i < 2597
        · 
          by_cases h4 : i < 2595
          · 
            by_cases h5 : i < 2594
            · exact (by omega : 2593 = i) ▸ st_2593_ok
            · exact (by omega : 2594 = i) ▸ st_2594_ok
          · 
            by_cases h6 : i < 2596
            · exact (by omega : 2595 = i) ▸ st_2595_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2597; omega)
        · 
          by_cases h7 : i < 2599
          · 
            by_cases h8 : i < 2598
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2598; omega)
            · exact (by omega : 2598 = i) ▸ st_2598_ok
          · 
            by_cases h9 : i < 2600
            · exact (by omega : 2599 = i) ▸ st_2599_ok
            · exact (by omega : 2600 = i) ▸ st_2600_ok
      · 
        by_cases h10 : i < 2605
        · 
          by_cases h11 : i < 2603
          · 
            by_cases h12 : i < 2602
            · exact (by omega : 2601 = i) ▸ st_2601_ok
            · exact (by omega : 2602 = i) ▸ st_2602_ok
          · 
            by_cases h13 : i < 2604
            · exact (by omega : 2603 = i) ▸ st_2603_ok
            · exact (by omega : 2604 = i) ▸ st_2604_ok
        · 
          by_cases h14 : i < 2607
          · 
            by_cases h15 : i < 2606
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2606; omega)
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2607; omega)
          · 
            by_cases h16 : i < 2608
            · exact (by omega : 2607 = i) ▸ st_2607_ok
            · 
              by_cases h17 : i < 2609
              · exact (by omega : 2608 = i) ▸ st_2608_ok
              · exact (by omega : 2609 = i) ▸ st_2609_ok
    · 
      by_cases h18 : i < 2618
      · 
        by_cases h19 : i < 2614
        · 
          by_cases h20 : i < 2612
          · 
            by_cases h21 : i < 2611
            · exact (by omega : 2610 = i) ▸ st_2610_ok
            · exact (by omega : 2611 = i) ▸ st_2611_ok
          · 
            by_cases h22 : i < 2613
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2613; omega)
            · exact (by omega : 2613 = i) ▸ st_2613_ok
        · 
          by_cases h23 : i < 2616
          · 
            by_cases h24 : i < 2615
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2615; omega)
            · exact (by omega : 2615 = i) ▸ st_2615_ok
          · 
            by_cases h25 : i < 2617
            · exact (by omega : 2616 = i) ▸ st_2616_ok
            · exact (by omega : 2617 = i) ▸ st_2617_ok
      · 
        by_cases h26 : i < 2622
        · 
          by_cases h27 : i < 2620
          · 
            by_cases h28 : i < 2619
            · exact (by omega : 2618 = i) ▸ st_2618_ok
            · exact (by omega : 2619 = i) ▸ st_2619_ok
          · 
            by_cases h29 : i < 2621
            · exact (by omega : 2620 = i) ▸ st_2620_ok
            · exact (by omega : 2621 = i) ▸ st_2621_ok
        · 
          by_cases h30 : i < 2624
          · 
            by_cases h31 : i < 2623
            · exact (by omega : 2622 = i) ▸ st_2622_ok
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2624; omega)
          · 
            by_cases h32 : i < 2625
            · exact (by omega : 2624 = i) ▸ st_2624_ok
            · 
              by_cases h33 : i < 2626
              · exact (by omega : 2625 = i) ▸ st_2625_ok
              · exact (by omega : 2626 = i) ▸ st_2626_ok
  · 
    by_cases h34 : i < 2645
    · 
      by_cases h35 : i < 2635
      · 
        by_cases h36 : i < 2631
        · 
          by_cases h37 : i < 2629
          · 
            by_cases h38 : i < 2628
            · exact (by omega : 2627 = i) ▸ st_2627_ok
            · exact (by omega : 2628 = i) ▸ st_2628_ok
          · 
            by_cases h39 : i < 2630
            · exact (by omega : 2629 = i) ▸ st_2629_ok
            · exact (by omega : 2630 = i) ▸ st_2630_ok
        · 
          by_cases h40 : i < 2633
          · 
            by_cases h41 : i < 2632
            · exact (by omega : 2631 = i) ▸ st_2631_ok
            · exact (by omega : 2632 = i) ▸ st_2632_ok
          · 
            by_cases h42 : i < 2634
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2634; omega)
            · exact (by omega : 2634 = i) ▸ st_2634_ok
      · 
        by_cases h43 : i < 2640
        · 
          by_cases h44 : i < 2638
          · 
            by_cases h45 : i < 2637
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2637; omega)
            · exact (by omega : 2637 = i) ▸ st_2637_ok
          · 
            by_cases h46 : i < 2639
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2639; omega)
            · exact (by omega : 2639 = i) ▸ st_2639_ok
        · 
          by_cases h47 : i < 2642
          · 
            by_cases h48 : i < 2641
            · exact (by omega : 2640 = i) ▸ st_2640_ok
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2642; omega)
          · 
            by_cases h49 : i < 2643
            · exact (by omega : 2642 = i) ▸ st_2642_ok
            · 
              by_cases h50 : i < 2644
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2644; omega)
              · exact (by omega : 2644 = i) ▸ st_2644_ok
    · 
      by_cases h51 : i < 2654
      · 
        by_cases h52 : i < 2649
        · 
          by_cases h53 : i < 2647
          · 
            by_cases h54 : i < 2646
            · exact (by omega : 2645 = i) ▸ st_2645_ok
            · exact (by omega : 2646 = i) ▸ st_2646_ok
          · 
            by_cases h55 : i < 2648
            · exact (by omega : 2647 = i) ▸ st_2647_ok
            · exact (by omega : 2648 = i) ▸ st_2648_ok
        · 
          by_cases h56 : i < 2651
          · 
            by_cases h57 : i < 2650
            · exact (by omega : 2649 = i) ▸ st_2649_ok
            · exact (by omega : 2650 = i) ▸ st_2650_ok
          · 
            by_cases h58 : i < 2652
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2652; omega)
            · 
              by_cases h59 : i < 2653
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2653; omega)
              · exact (by omega : 2653 = i) ▸ st_2653_ok
      · 
        by_cases h60 : i < 2658
        · 
          by_cases h61 : i < 2656
          · 
            by_cases h62 : i < 2655
            · exact (by omega : 2654 = i) ▸ st_2654_ok
            · exact (by omega : 2655 = i) ▸ st_2655_ok
          · 
            by_cases h63 : i < 2657
            · exact (by omega : 2656 = i) ▸ st_2656_ok
            · exact (by omega : 2657 = i) ▸ st_2657_ok
        · 
          by_cases h64 : i < 2660
          · 
            by_cases h65 : i < 2659
            · exact (by omega : 2658 = i) ▸ st_2658_ok
            · exact (by omega : 2659 = i) ▸ st_2659_ok
          · 
            by_cases h66 : i < 2661
            · exact (by omega : 2660 = i) ▸ st_2660_ok
            · 
              by_cases h67 : i < 2662
              · exact (by omega : 2661 = i) ▸ st_2661_ok
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2663; omega)

end SigmaS10P29

end XYXAvoid
