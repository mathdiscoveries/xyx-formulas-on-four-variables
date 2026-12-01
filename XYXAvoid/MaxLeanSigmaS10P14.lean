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
# Pure-Kernel `W_sigma` Verification Part 14 for `S10` (states 1293..1393)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P14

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

private def st_1293 : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,1] [[T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def lst_1293 : SState := ⟨st_1293.frags, setBit4 st_1293.lmask 1⟩
private def d0_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1293 A0 0 T 6 d0_tl = true := rfl
private def d1 : DesubTree := (DL 0)
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_1293 (A0.setS 0 5) d1 = true := rfl
private def d0_l5 : List DesubTree := d1 :: d0_tl
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1293 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_1293 (A0.setS 0 4) d2 = true := rfl
private def d0_l4 : List DesubTree := d2 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1293 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d2_ok d0_l5_ok
private def d3 : DesubTree := (DL 0)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl lst_1293 (A0.setS 0 3) d3 = true := rfl
private def d0_l3 : List DesubTree := d3 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1293 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d3_ok d0_l4_ok
private def d4 : DesubTree := (DL 0)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl lst_1293 (A0.setS 0 2) d4 = true := rfl
private def d0_l2 : List DesubTree := d4 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1293 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d4_ok d0_l3_ok
private def d5 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d5_ok : checkDesubTree certSigmaS10Tbl lst_1293 (A0.setS 0 1) d5 = true := rfl
private def d0_l1 : List DesubTree := d5 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1293 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d5_ok d0_l2_ok
private def d6_tl : List DesubTree := [(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d6_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1293 (A0.setS 0 0) 0 F 4 d6_tl = true := rfl
private def d7 : DesubTree := (DG 1 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl lst_1293 ((A0.setS 0 0).setP 0 3) d7 = true := rfl
private def d6_l3 : List DesubTree := d7 :: d6_tl
private theorem d6_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1293 (A0.setS 0 0) 0 F 3 d6_l3 = true := checkDesubChildren_cons_of d7_ok d6_tl_ok
private def d8 : DesubTree := (DG 1 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl lst_1293 ((A0.setS 0 0).setP 0 2) d8 = true := rfl
private def d6_l2 : List DesubTree := d8 :: d6_l3
private theorem d6_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1293 (A0.setS 0 0) 0 F 2 d6_l2 = true := checkDesubChildren_cons_of d8_ok d6_l3_ok
private def d9 : DesubTree := (DR 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl lst_1293 ((A0.setS 0 0).setP 0 1) d9 = true := rfl
private def d6_l1 : List DesubTree := d9 :: d6_l2
private theorem d6_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1293 (A0.setS 0 0) 0 F 1 d6_l1 = true := checkDesubChildren_cons_of d9_ok d6_l2_ok
private def d10 : DesubTree := (DR 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl lst_1293 ((A0.setS 0 0).setP 0 0) d10 = true := rfl
private def d6_l0 : List DesubTree := d10 :: d6_l1
private theorem d6_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1293 (A0.setS 0 0) 0 F 0 d6_l0 = true := checkDesubChildren_cons_of d10_ok d6_l1_ok
private def d6 : DesubTree := BP 0 d6_l0
private theorem d6_ok : checkDesubTree certSigmaS10Tbl lst_1293 (A0.setS 0 0) d6 = true := checkDesubTree_branchP_of rfl d6_l0_ok
private def d0_l0 : List DesubTree := d6 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1293 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d6_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_1293 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private def h13 : HereWit := (HS (SW 682 2 0 0 0 [4,6,7,5,0,3,2,1]))
private theorem h13_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F] h13 = true := rfl
private def h15 : HereWit := (HS (SW 684 2 0 0 0 [4,6,7,5,0,3,2,1]))
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F] h15 = true := rfl
private def t16 : ShortTree := PF
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,F] t16 = true := rfl
private def h18_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[F,F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,F,T] [F,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d19_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 T 2 d19_tl = true := rfl
private def d20 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h18_st (A0.setS 0 1) d20 = true := rfl
private def d19_l1 : List DesubTree := d20 :: d19_tl
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 T 1 d19_l1 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d21_ok : checkDesubTree certSigmaS10Tbl h18_st (A0.setS 0 0) d21 = true := rfl
private def d19_l0 : List DesubTree := d21 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 T 0 d19_l0 = true := checkDesubChildren_cons_of d21_ok d19_l1_ok
private def d19 : DesubTree := BS 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h18_st A0 d19 = true := checkDesubTree_branchS_of rfl d19_l0_ok
private def h18 : HereWit := HD d19
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T] h18 = true := checkHereWit_deadDesub_of (st' := h18_st) rfl d19_ok
private def h23 : HereWit := (DF 5)
private theorem h23_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F] h23 = true := rfl
private def h25 : HereWit := (DF 5)
private theorem h25_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,F] h25 = true := rfl
private def t26 : ShortTree := PF
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,F,F] t26 = true := rfl
private def h28_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[F,F,T,F,F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d29_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d29_tl_ok : checkDesubChildren certSigmaS10Tbl h28_st A0 0 T 2 d29_tl = true := rfl
private def d30 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h28_st (A0.setS 0 1) d30 = true := rfl
private def d29_l1 : List DesubTree := d30 :: d29_tl
private theorem d29_l1_ok : checkDesubChildren certSigmaS10Tbl h28_st A0 0 T 1 d29_l1 = true := checkDesubChildren_cons_of d30_ok d29_tl_ok
private def d31 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h28_st (A0.setS 0 0) d31 = true := rfl
private def d29_l0 : List DesubTree := d31 :: d29_l1
private theorem d29_l0_ok : checkDesubChildren certSigmaS10Tbl h28_st A0 0 T 0 d29_l0 = true := checkDesubChildren_cons_of d31_ok d29_l1_ok
private def d29 : DesubTree := BS 0 d29_l0
private theorem d29_ok : checkDesubTree certSigmaS10Tbl h28_st A0 d29 = true := checkDesubTree_branchS_of rfl d29_l0_ok
private def h28 : HereWit := HD d29
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,F,T] h28 = true := checkHereWit_deadDesub_of (st' := h28_st) rfl d29_ok
private def t32 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 5))) PF) PF)))
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,F,T,F] t32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF)) PF) PF)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,F,T,T] t33 = true := rfl
private def t27 : ShortTree := SN (some h28) t32 t33
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,F,T] t27 = true := checkShortTree_node_of h28_ok t32_ok t33_ok
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,F] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def h35_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[F,F,T,F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d36_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d36_tl_ok : checkDesubChildren certSigmaS10Tbl h35_st A0 0 T 2 d36_tl = true := rfl
private def d37 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d37_ok : checkDesubTree certSigmaS10Tbl h35_st (A0.setS 0 1) d37 = true := rfl
private def d36_l1 : List DesubTree := d37 :: d36_tl
private theorem d36_l1_ok : checkDesubChildren certSigmaS10Tbl h35_st A0 0 T 1 d36_l1 = true := checkDesubChildren_cons_of d37_ok d36_tl_ok
private def d38 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d38_ok : checkDesubTree certSigmaS10Tbl h35_st (A0.setS 0 0) d38 = true := rfl
private def d36_l0 : List DesubTree := d38 :: d36_l1
private theorem d36_l0_ok : checkDesubChildren certSigmaS10Tbl h35_st A0 0 T 0 d36_l0 = true := checkDesubChildren_cons_of d38_ok d36_l1_ok
private def d36 : DesubTree := BS 0 d36_l0
private theorem d36_ok : checkDesubTree certSigmaS10Tbl h35_st A0 d36 = true := checkDesubTree_branchS_of rfl d36_l0_ok
private def h35 : HereWit := HD d36
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T] h35 = true := checkHereWit_deadDesub_of (st' := h35_st) rfl d36_ok
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,F] t39 = true := rfl
private def h41 : HereWit := (DF 4)
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T,T] h41 = true := rfl
private def h43 : HereWit := (DF 4)
private theorem h43_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T,T,F] h43 = true := rfl
private def h45 : HereWit := (DF 5)
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T,T,F,F] h45 = true := rfl
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,F] t46 = true := rfl
private def h48 : HereWit := (DF 5)
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T,T,F,F,T] h48 = true := rfl
private def t49 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (DF 4))))
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,T,F] t49 = true := rfl
private def h51 : HereWit := (DF 4)
private theorem h51_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T,T,F,F,T,T] h51 = true := rfl
private def h53 : HereWit := (DF 4)
private theorem h53_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T,T,F,F,T,T,F] h53 = true := rfl
private def h55_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d56_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d56_tl_ok : checkDesubChildren certSigmaS10Tbl h55_st A0 0 T 2 d56_tl = true := rfl
private def d57 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d57_ok : checkDesubTree certSigmaS10Tbl h55_st (A0.setS 0 1) d57 = true := rfl
private def d56_l1 : List DesubTree := d57 :: d56_tl
private theorem d56_l1_ok : checkDesubChildren certSigmaS10Tbl h55_st A0 0 T 1 d56_l1 = true := checkDesubChildren_cons_of d57_ok d56_tl_ok
private def d58 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d58_ok : checkDesubTree certSigmaS10Tbl h55_st (A0.setS 0 0) d58 = true := rfl
private def d56_l0 : List DesubTree := d58 :: d56_l1
private theorem d56_l0_ok : checkDesubChildren certSigmaS10Tbl h55_st A0 0 T 0 d56_l0 = true := checkDesubChildren_cons_of d58_ok d56_l1_ok
private def d56 : DesubTree := BS 0 d56_l0
private theorem d56_ok : checkDesubTree certSigmaS10Tbl h55_st A0 d56 = true := checkDesubTree_branchS_of rfl d56_l0_ok
private def h55 : HereWit := HD d56
private theorem h55_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,F,T,T,F,F,T,T,F,F] h55 = true := checkHereWit_deadDesub_of (st' := h55_st) rfl d56_ok
private def t54 : ShortTree := SL h55
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,T,T,F,F] t54 = true := checkShortTree_leaf_of rfl h55_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,T,T,F,T] t59 = true := rfl
private def t52 : ShortTree := SN (some h53) t54 t59
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,T,T,F] t52 = true := checkShortTree_node_of h53_ok t54_ok t59_ok
private def t60 : ShortTree := PF
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,T,T,T] t60 = true := rfl
private def t50 : ShortTree := SN (some h51) t52 t60
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,T,T] t50 = true := checkShortTree_node_of h51_ok t52_ok t60_ok
private def t47 : ShortTree := SN (some h48) t49 t50
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F,T] t47 = true := checkShortTree_node_of h48_ok t49_ok t50_ok
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t61 : ShortTree := PF
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F,T] t61 = true := rfl
private def t42 : ShortTree := SN (some h43) t44 t61
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t61_ok
private def t62 : ShortTree := PF
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T,T] t62 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t62
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T,T] t40 = true := checkShortTree_node_of h41_ok t42_ok t62_ok
private def t34 : ShortTree := SN (some h35) t39 t40
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F,T] t34 = true := checkShortTree_node_of h35_ok t39_ok t40_ok
private def t22 : ShortTree := SN (some h23) t24 t34
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,F] t22 = true := checkShortTree_node_of h23_ok t24_ok t34_ok
private def h64 : HereWit := (DF 4)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,T] h64 = true := rfl
private def h66 : HereWit := (DF 4)
private theorem h66_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,T,F] h66 = true := rfl
private def h68_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[F,F,T,T,F,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d69_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d69_tl_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 T 2 d69_tl = true := rfl
private def d70 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d70_ok : checkDesubTree certSigmaS10Tbl h68_st (A0.setS 0 1) d70 = true := rfl
private def d69_l1 : List DesubTree := d70 :: d69_tl
private theorem d69_l1_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 T 1 d69_l1 = true := checkDesubChildren_cons_of d70_ok d69_tl_ok
private def d71 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d71_ok : checkDesubTree certSigmaS10Tbl h68_st (A0.setS 0 0) d71 = true := rfl
private def d69_l0 : List DesubTree := d71 :: d69_l1
private theorem d69_l0_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 T 0 d69_l0 = true := checkDesubChildren_cons_of d71_ok d69_l1_ok
private def d69 : DesubTree := BS 0 d69_l0
private theorem d69_ok : checkDesubTree certSigmaS10Tbl h68_st A0 d69 = true := checkDesubTree_branchS_of rfl d69_l0_ok
private def h68 : HereWit := HD d69
private theorem h68_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,F,T,T,F,F] h68 = true := checkHereWit_deadDesub_of (st' := h68_st) rfl d69_ok
private def t72 : ShortTree := PF
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,T,F,F,F] t72 = true := rfl
private def t73 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,T,F,F,T] t73 = true := rfl
private def t67 : ShortTree := SN (some h68) t72 t73
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,T,F,F] t67 = true := checkShortTree_node_of h68_ok t72_ok t73_ok
private def t74 : ShortTree := PF
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,T,F,T] t74 = true := rfl
private def t65 : ShortTree := SN (some h66) t67 t74
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,T,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t74_ok
private def t75 : ShortTree := PF
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,T,T] t75 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t75
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T,T] t63 = true := checkShortTree_node_of h64_ok t65_ok t75_ok
private def t17 : ShortTree := SN (some h18) t22 t63
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F,T] t17 = true := checkShortTree_node_of h18_ok t22_ok t63_ok
private def t14 : ShortTree := SN (some h15) t16 t17
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,F] t14 = true := checkShortTree_node_of h15_ok t16_ok t17_ok
private def h77 : HereWit := (DF 5)
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T] h77 = true := rfl
private def t78 : ShortTree := (PL 4 0)
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,F] t78 = true := rfl
private def h80 : HereWit := (DF 4)
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T] h80 = true := rfl
private def h82 : HereWit := (DF 4)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F] h82 = true := rfl
private def h84_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d85_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d85_tl_ok : checkDesubChildren certSigmaS10Tbl h84_st A0 0 T 2 d85_tl = true := rfl
private def d86 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d86_ok : checkDesubTree certSigmaS10Tbl h84_st (A0.setS 0 1) d86 = true := rfl
private def d85_l1 : List DesubTree := d86 :: d85_tl
private theorem d85_l1_ok : checkDesubChildren certSigmaS10Tbl h84_st A0 0 T 1 d85_l1 = true := checkDesubChildren_cons_of d86_ok d85_tl_ok
private def d87 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d87_ok : checkDesubTree certSigmaS10Tbl h84_st (A0.setS 0 0) d87 = true := rfl
private def d85_l0 : List DesubTree := d87 :: d85_l1
private theorem d85_l0_ok : checkDesubChildren certSigmaS10Tbl h84_st A0 0 T 0 d85_l0 = true := checkDesubChildren_cons_of d87_ok d85_l1_ok
private def d85 : DesubTree := BS 0 d85_l0
private theorem d85_ok : checkDesubTree certSigmaS10Tbl h84_st A0 d85 = true := checkDesubTree_branchS_of rfl d85_l0_ok
private def h84 : HereWit := HD d85
private theorem h84_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F] h84 = true := checkHereWit_deadDesub_of (st' := h84_st) rfl d85_ok
private def t88 : ShortTree := PF
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,F] t88 = true := rfl
private def h90 : HereWit := (DF 5)
private theorem h90_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F,T] h90 = true := rfl
private def t91 : ShortTree := (SN (some (DF 5)) (PL 4 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 5))) PF) PF)))
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,F] t91 = true := rfl
private def h93 : HereWit := (DF 4)
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F,T,T] h93 = true := rfl
private def h95 : HereWit := (DF 4)
private theorem h95_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F,T,T,F] h95 = true := rfl
private def h97 : HereWit := (DF 5)
private theorem h97_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F,T,T,F,F] h97 = true := rfl
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,F,F] t98 = true := rfl
private def h100 : HereWit := (DF 4)
private theorem h100_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F,T,T,F,F,T] h100 = true := rfl
private def h102 : HereWit := (DF 4)
private theorem h102_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F,T,T,F,F,T,F] h102 = true := rfl
private def h104_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d105_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d105_tl_ok : checkDesubChildren certSigmaS10Tbl h104_st A0 0 T 2 d105_tl = true := rfl
private def d106 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d106_ok : checkDesubTree certSigmaS10Tbl h104_st (A0.setS 0 1) d106 = true := rfl
private def d105_l1 : List DesubTree := d106 :: d105_tl
private theorem d105_l1_ok : checkDesubChildren certSigmaS10Tbl h104_st A0 0 T 1 d105_l1 = true := checkDesubChildren_cons_of d106_ok d105_tl_ok
private def d107 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d107_ok : checkDesubTree certSigmaS10Tbl h104_st (A0.setS 0 0) d107 = true := rfl
private def d105_l0 : List DesubTree := d107 :: d105_l1
private theorem d105_l0_ok : checkDesubChildren certSigmaS10Tbl h104_st A0 0 T 0 d105_l0 = true := checkDesubChildren_cons_of d107_ok d105_l1_ok
private def d105 : DesubTree := BS 0 d105_l0
private theorem d105_ok : checkDesubTree certSigmaS10Tbl h104_st A0 d105 = true := checkDesubTree_branchS_of rfl d105_l0_ok
private def h104 : HereWit := HD d105
private theorem h104_ok : checkHereWit certSigmaS10Tbl st_1293 1 [F,T,T,F,F,T,T,F,F,T,F,F] h104 = true := checkHereWit_deadDesub_of (st' := h104_st) rfl d105_ok
private def t103 : ShortTree := SL h104
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,F,T,F,F] t103 = true := checkShortTree_leaf_of rfl h104_ok
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,F,T,F,T] t108 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t108
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,F,T,F] t101 = true := checkShortTree_node_of h102_ok t103_ok t108_ok
private def t109 : ShortTree := PF
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,F,T,T] t109 = true := rfl
private def t99 : ShortTree := SN (some h100) t101 t109
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,F,T] t99 = true := checkShortTree_node_of h100_ok t101_ok t109_ok
private def t96 : ShortTree := SN (some h97) t98 t99
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,F] t96 = true := checkShortTree_node_of h97_ok t98_ok t99_ok
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F,T] t110 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t110
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,F] t94 = true := checkShortTree_node_of h95_ok t96_ok t110_ok
private def t111 : ShortTree := PF
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T,T] t111 = true := rfl
private def t92 : ShortTree := SN (some h93) t94 t111
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T,T] t92 = true := checkShortTree_node_of h93_ok t94_ok t111_ok
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F,T] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t83 : ShortTree := SN (some h84) t88 t89
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,F] t83 = true := checkShortTree_node_of h84_ok t88_ok t89_ok
private def t112 : ShortTree := PF
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F,T] t112 = true := rfl
private def t81 : ShortTree := SN (some h82) t83 t112
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,F] t81 = true := checkShortTree_node_of h82_ok t83_ok t112_ok
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T,T] t113 = true := rfl
private def t79 : ShortTree := SN (some h80) t81 t113
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T,T] t79 = true := checkShortTree_node_of h80_ok t81_ok t113_ok
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F,T] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t12 : ShortTree := SN (some h13) t14 t76
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [F] t12 = true := checkShortTree_node_of h13_ok t14_ok t76_ok
private def h115 : HereWit := (DF 4)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_1293 1 [T] h115 = true := rfl
private def h117 : HereWit := (DF 4)
private theorem h117_ok : checkHereWit certSigmaS10Tbl st_1293 1 [T,F] h117 = true := rfl
private def h119_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F,F] [T,F,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d120_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d120_tl_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 0 T 2 d120_tl = true := rfl
private def d121 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d121_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 0 1) d121 = true := rfl
private def d120_l1 : List DesubTree := d121 :: d120_tl
private theorem d120_l1_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 0 T 1 d120_l1 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d122_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 0 0) d122 = true := rfl
private def d120_l0 : List DesubTree := d122 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 0 T 0 d120_l0 = true := checkDesubChildren_cons_of d122_ok d120_l1_ok
private def d120 : DesubTree := BS 0 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS10Tbl h119_st A0 d120 = true := checkDesubTree_branchS_of rfl d120_l0_ok
private def h119 : HereWit := HD d120
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_1293 1 [T,F,F] h119 = true := checkHereWit_deadDesub_of (st' := h119_st) rfl d120_ok
private def t123 : ShortTree := PF
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,F] t123 = true := rfl
private def h125 : HereWit := (DF 5)
private theorem h125_ok : checkHereWit certSigmaS10Tbl st_1293 1 [T,F,F,T] h125 = true := rfl
private def h127_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d128_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d128_tl_ok : checkDesubChildren certSigmaS10Tbl h127_st A0 0 T 2 d128_tl = true := rfl
private def d129 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d129_ok : checkDesubTree certSigmaS10Tbl h127_st (A0.setS 0 1) d129 = true := rfl
private def d128_l1 : List DesubTree := d129 :: d128_tl
private theorem d128_l1_ok : checkDesubChildren certSigmaS10Tbl h127_st A0 0 T 1 d128_l1 = true := checkDesubChildren_cons_of d129_ok d128_tl_ok
private def d130 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d130_ok : checkDesubTree certSigmaS10Tbl h127_st (A0.setS 0 0) d130 = true := rfl
private def d128_l0 : List DesubTree := d130 :: d128_l1
private theorem d128_l0_ok : checkDesubChildren certSigmaS10Tbl h127_st A0 0 T 0 d128_l0 = true := checkDesubChildren_cons_of d130_ok d128_l1_ok
private def d128 : DesubTree := BS 0 d128_l0
private theorem d128_ok : checkDesubTree certSigmaS10Tbl h127_st A0 d128 = true := checkDesubTree_branchS_of rfl d128_l0_ok
private def h127 : HereWit := HD d128
private theorem h127_ok : checkHereWit certSigmaS10Tbl st_1293 1 [T,F,F,T,F] h127 = true := checkHereWit_deadDesub_of (st' := h127_st) rfl d128_ok
private def h132_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def d133_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d133_tl_ok : checkDesubChildren certSigmaS10Tbl h132_st A0 0 T 2 d133_tl = true := rfl
private def d134 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d134_ok : checkDesubTree certSigmaS10Tbl h132_st (A0.setS 0 1) d134 = true := rfl
private def d133_l1 : List DesubTree := d134 :: d133_tl
private theorem d133_l1_ok : checkDesubChildren certSigmaS10Tbl h132_st A0 0 T 1 d133_l1 = true := checkDesubChildren_cons_of d134_ok d133_tl_ok
private def d135 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])
private theorem d135_ok : checkDesubTree certSigmaS10Tbl h132_st (A0.setS 0 0) d135 = true := rfl
private def d133_l0 : List DesubTree := d135 :: d133_l1
private theorem d133_l0_ok : checkDesubChildren certSigmaS10Tbl h132_st A0 0 T 0 d133_l0 = true := checkDesubChildren_cons_of d135_ok d133_l1_ok
private def d133 : DesubTree := BS 0 d133_l0
private theorem d133_ok : checkDesubTree certSigmaS10Tbl h132_st A0 d133 = true := checkDesubTree_branchS_of rfl d133_l0_ok
private def h132 : HereWit := HD d133
private theorem h132_ok : checkHereWit certSigmaS10Tbl st_1293 1 [T,F,F,T,F,F] h132 = true := checkHereWit_deadDesub_of (st' := h132_st) rfl d133_ok
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,T,F,F,F] t136 = true := rfl
private def t137 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF))
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,T,F,F,T] t137 = true := rfl
private def t131 : ShortTree := SN (some h132) t136 t137
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,T,F,F] t131 = true := checkShortTree_node_of h132_ok t136_ok t137_ok
private def t138 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,T,F,T] t138 = true := rfl
private def t126 : ShortTree := SN (some h127) t131 t138
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,T,F] t126 = true := checkShortTree_node_of h127_ok t131_ok t138_ok
private def t139 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (DF 5)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,T,T] t139 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t139
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F,T] t124 = true := checkShortTree_node_of h125_ok t126_ok t139_ok
private def t118 : ShortTree := SN (some h119) t123 t124
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,F] t118 = true := checkShortTree_node_of h119_ok t123_ok t124_ok
private def t140 : ShortTree := (PL 4 0)
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F,T] t140 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t140
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,F] t116 = true := checkShortTree_node_of h117_ok t118_ok t140_ok
private def t141 : ShortTree := (PL 4 0)
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T,T] t141 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t141
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [T] t114 = true := checkShortTree_node_of h115_ok t116_ok t141_ok
private def t11 : ShortTree := SN none t12 t114
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_1293 1 T [] t11 = true := checkShortTree_node_of rfl t12_ok t114_ok
private theorem st_1293_ok : ∃ st mv, certSigmaS10Tbl.get 1293 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1293) (mv := MF 1 T (LD d0) t11) rfl (checkSigmaMove_freeze_of rfl d0_ok t11_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (PR 0 0) (PR 1 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1294 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1296 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1297 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1298 sl3 = true := rfl

private def st_1299 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t143 : ShortTree := (PL 0 0)
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [F] t143 = true := rfl
private def h145 : HereWit := (DF 1)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1299 0 [T] h145 = true := rfl
private def h147 : HereWit := (DF 1)
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_1299 0 [T,F] h147 = true := rfl
private def h149 : HereWit := (DF 0)
private theorem h149_ok : checkHereWit certSigmaS10Tbl st_1299 0 [T,F,F] h149 = true := rfl
private def t150 : ShortTree := PF
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,F,F,F] t150 = true := rfl
private def h152 : HereWit := (DF 2)
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_1299 0 [T,F,F,T] h152 = true := rfl
private def t153 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 1 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,F,F,T,F] t153 = true := rfl
private def t154 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,F,F,T,T] t154 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,F,F,T] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,F,F] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def t155 : ShortTree := (PL 1 0)
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,F,T] t155 = true := rfl
private def t146 : ShortTree := SN (some h147) t148 t155
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,F] t146 = true := checkShortTree_node_of h147_ok t148_ok t155_ok
private def t156 : ShortTree := (PL 1 0)
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T,T] t156 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t156
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [T] t144 = true := checkShortTree_node_of h145_ok t146_ok t156_ok
private def t142 : ShortTree := SN none t143 t144
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_1299 0 T [] t142 = true := checkShortTree_node_of rfl t143_ok t144_ok
private theorem st_1299_ok : ∃ st mv, certSigmaS10Tbl.get 1299 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1299) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 0),(DL 1)])) t142) rfl (checkSigmaMove_freeze_of rfl rfl t142_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1300 sl4 = true := rfl

private def st_1301 : SState := (SS [(SF [0] [] [T] [T]),(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,1] [[T,F,F]] [] [])] 0)
private def t158 : ShortTree := (PL 1 0)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [F] t158 = true := rfl
private def h160 : HereWit := (DF 0)
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_1301 0 [T] h160 = true := rfl
private def h162 : HereWit := (DF 0)
private theorem h162_ok : checkHereWit certSigmaS10Tbl st_1301 0 [T,F] h162 = true := rfl
private def h164 : HereWit := (DF 1)
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_1301 0 [T,F,F] h164 = true := rfl
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,F,F,F] t165 = true := rfl
private def h167 : HereWit := (DF 2)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_1301 0 [T,F,F,T] h167 = true := rfl
private def t168 : ShortTree := (SN (some (DF 1)) (PL 1 0) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,F,F,T,F] t168 = true := rfl
private def t169 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 1)) (PL 1 0))) PF) PF)) PF) PF)
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,F,F,T,T] t169 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,F,F,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,F,F] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t170 : ShortTree := (PL 0 0)
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,F,T] t170 = true := rfl
private def t161 : ShortTree := SN (some h162) t163 t170
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,F] t161 = true := checkShortTree_node_of h162_ok t163_ok t170_ok
private def t171 : ShortTree := (PL 0 0)
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T,T] t171 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t171
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [T] t159 = true := checkShortTree_node_of h160_ok t161_ok t171_ok
private def t157 : ShortTree := SN none t158 t159
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_1301 0 T [] t157 = true := checkShortTree_node_of rfl t158_ok t159_ok
private theorem st_1301_ok : ∃ st mv, certSigmaS10Tbl.get 1301 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1301) (mv := MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 1),(DG 2 0),(DR 1),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) t157) rfl (checkSigmaMove_freeze_of rfl rfl t157_ok)

private def st_1302 : SState := (SS [(SF [0] [] [T] [T]),(SF [0] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,1] [[T,F,F,T,F]] [] [])] 0)
private def t172 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 6)) (PL 6 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 7)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 1) (PL 4 0)) (PL 4 0))) PF) PF))) (SN (some (DF 6)) (PL 4 0) (PL 6 1)))
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_1302 1 T [] t172 = true := rfl
private theorem st_1302_ok : ∃ st mv, certSigmaS10Tbl.get 1302 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1302) (mv := MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4)])) t172) rfl (checkSigmaMove_freeze_of rfl rfl t172_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 0) (PL 0 0)) (PL 0 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1303 sl5 = true := rfl

private def st_1304 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F]] [F] [])] 1)
private def lst_1304 : SState := ⟨st_1304.frags, setBit4 st_1304.lmask 1⟩
private def d173_tl : List DesubTree := [(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d173_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 7 d173_tl = true := rfl
private def d174 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)])
private theorem d174_ok : checkDesubTree certSigmaS10Tbl lst_1304 (A0.setS 0 6) d174 = true := rfl
private def d173_l6 : List DesubTree := d174 :: d173_tl
private theorem d173_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 6 d173_l6 = true := checkDesubChildren_cons_of d174_ok d173_tl_ok
private def d175 : DesubTree := (DL 0)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl lst_1304 (A0.setS 0 5) d175 = true := rfl
private def d173_l5 : List DesubTree := d175 :: d173_l6
private theorem d173_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 5 d173_l5 = true := checkDesubChildren_cons_of d175_ok d173_l6_ok
private def d176 : DesubTree := (DL 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl lst_1304 (A0.setS 0 4) d176 = true := rfl
private def d173_l4 : List DesubTree := d176 :: d173_l5
private theorem d173_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 4 d173_l4 = true := checkDesubChildren_cons_of d176_ok d173_l5_ok
private def d177 : DesubTree := (DL 0)
private theorem d177_ok : checkDesubTree certSigmaS10Tbl lst_1304 (A0.setS 0 3) d177 = true := rfl
private def d173_l3 : List DesubTree := d177 :: d173_l4
private theorem d173_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 3 d173_l3 = true := checkDesubChildren_cons_of d177_ok d173_l4_ok
private def d178 : DesubTree := (DL 0)
private theorem d178_ok : checkDesubTree certSigmaS10Tbl lst_1304 (A0.setS 0 2) d178 = true := rfl
private def d173_l2 : List DesubTree := d178 :: d173_l3
private theorem d173_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 2 d173_l2 = true := checkDesubChildren_cons_of d178_ok d173_l3_ok
private def d179 : DesubTree := (DL 0)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl lst_1304 (A0.setS 0 1) d179 = true := rfl
private def d173_l1 : List DesubTree := d179 :: d173_l2
private theorem d173_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 1 d173_l1 = true := checkDesubChildren_cons_of d179_ok d173_l2_ok
private def d180 : DesubTree := (DL 0)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl lst_1304 (A0.setS 0 0) d180 = true := rfl
private def d173_l0 : List DesubTree := d180 :: d173_l1
private theorem d173_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1304 A0 0 T 0 d173_l0 = true := checkDesubChildren_cons_of d180_ok d173_l1_ok
private def d173 : DesubTree := BS 0 d173_l0
private theorem d173_ok : checkDesubTree certSigmaS10Tbl lst_1304 A0 d173 = true := checkDesubTree_branchS_of rfl d173_l0_ok
private def t182 : ShortTree := (PR 5 1)
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F] t182 = true := rfl
private def h184 : HereWit := (HS (SW 3630 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h184_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T] h184 = true := rfl
private def h186 : HereWit := (DF 4)
private theorem h186_ok : checkHereWit certSigmaS10Tbl st_1304 1 [F,T] h186 = true := rfl
private def h188 : HereWit := (DF 2)
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_1304 1 [F,F,T] h188 = true := rfl
private def t189 : ShortTree := PF
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,F,F,T] t189 = true := rfl
private def h191 : HereWit := (DF 5)
private theorem h191_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T,F,F,T] h191 = true := rfl
private def t192 : ShortTree := (PR 5 1)
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T,F,F,T] t192 = true := rfl
private def h194 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T,T,F,F,T] h194 = true := rfl
private def h196 : HereWit := (DF 4)
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_1304 1 [F,T,T,F,F,T] h196 = true := rfl
private def h198 : HereWit := (DF 2)
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_1304 1 [F,F,T,T,F,F,T] h198 = true := rfl
private def t199 : ShortTree := PF
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,F,F,T,T,F,F,T] t199 = true := rfl
private def h201 : HereWit := (DF 5)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T,F,F,T,T,F,F,T] h201 = true := rfl
private def t202 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 5)))) PF)
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T,F,F,T,T,F,F,T] t202 = true := rfl
private def h204 : HereWit := (DF 4)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T,T,F,F,T,T,F,F,T] h204 = true := rfl
private def h206 : HereWit := (DF 2)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_1304 1 [F,T,T,F,F,T,T,F,F,T] h206 = true := rfl
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,F,T,T,F,F,T,T,F,F,T] t207 = true := rfl
private def h209 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h209_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T,F,T,T,F,F,T,T,F,F,T] h209 = true := rfl
private def t210 : ShortTree := (SL (DF 4))
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T,F,T,T,F,F,T,T,F,F,T] t210 = true := rfl
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T,F,T,T,F,F,T,T,F,F,T] t211 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t211
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,F,T,T,F,F,T,T,F,F,T] t208 = true := checkShortTree_node_of h209_ok t210_ok t211_ok
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T,T,F,F,T,T,F,F,T] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T,T,F,F,T,T,F,F,T] t212 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t212
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T,F,F,T,T,F,F,T] t203 = true := checkShortTree_node_of h204_ok t205_ok t212_ok
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,F,F,T,T,F,F,T] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,F,T,T,F,F,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t213 : ShortTree := (PR 5 1)
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,F,T,T,F,F,T] t213 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t213
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T,T,F,F,T] t195 = true := checkShortTree_node_of h196_ok t197_ok t213_ok
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T,T,F,F,T] t214 = true := rfl
private def t193 : ShortTree := SN (some h194) t195 t214
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T,F,F,T] t193 = true := checkShortTree_node_of h194_ok t195_ok t214_ok
private def t190 : ShortTree := SN (some h191) t192 t193
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,F,F,T] t190 = true := checkShortTree_node_of h191_ok t192_ok t193_ok
private def t187 : ShortTree := SN (some h188) t189 t190
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,F,T] t187 = true := checkShortTree_node_of h188_ok t189_ok t190_ok
private def t215 : ShortTree := (PR 2 2)
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,F,T] t215 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t215
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T] t185 = true := checkShortTree_node_of h186_ok t187_ok t215_ok
private def h217 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T,T] h217 = true := rfl
private def h219 : HereWit := (DF 4)
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_1304 1 [F,T,T] h219 = true := rfl
private def h221 : HereWit := (DF 2)
private theorem h221_ok : checkHereWit certSigmaS10Tbl st_1304 1 [F,F,T,T] h221 = true := rfl
private def t222 : ShortTree := PF
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,F,F,T,T] t222 = true := rfl
private def t223 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF))
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,F,F,T,T] t223 = true := rfl
private def t220 : ShortTree := SN (some h221) t222 t223
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,F,T,T] t220 = true := checkShortTree_node_of h221_ok t222_ok t223_ok
private def h225 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_1304 1 [T,F,T,T] h225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SL (DF 2)) PF) PF)) PF))) PF)
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T,F,T,T] t226 = true := rfl
private def t227 : ShortTree := PF
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T,F,T,T] t227 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,F,T,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t218 : ShortTree := SN (some h219) t220 t224
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [F,T,T] t218 = true := checkShortTree_node_of h219_ok t220_ok t224_ok
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T,T] t228 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t228
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t228_ok
private def t183 : ShortTree := SN (some h184) t185 t216
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [T] t183 = true := checkShortTree_node_of h184_ok t185_ok t216_ok
private def t181 : ShortTree := SN none t182 t183
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_1304 1 F [] t181 = true := checkShortTree_node_of rfl t182_ok t183_ok
private theorem st_1304_ok : ∃ st mv, certSigmaS10Tbl.get 1304 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1304) (mv := MF 1 F (LD d173) t181) rfl (checkSigmaMove_freeze_of rfl d173_ok t181_ok)

private def sl6 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4)])) (SN none (PR 6 1) (PR 7 1)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1305 sl6 = true := rfl

private def st_1306 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] [])] 0)
private def t229 : ShortTree := (SN none (PR 6 1) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 6 1) (PR 7 1))) (PR 3 2)) (PR 4 0)))
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_1306 1 F [] t229 = true := rfl
private theorem st_1306_ok : ∃ st mv, certSigmaS10Tbl.get 1306 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1306) (mv := MF 1 F (LD (BP 1 [(DR 4),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) t229) rfl (checkSigmaMove_freeze_of rfl rfl t229_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1307 sl7 = true := rfl

private def st_1310 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1310 : SState := ⟨st_1310.frags, setBit4 st_1310.lmask 1⟩
private def d230_tl : List DesubTree := [(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d230_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 7 d230_tl = true := rfl
private def d231 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)])
private theorem d231_ok : checkDesubTree certSigmaS10Tbl lst_1310 (A0.setS 0 6) d231 = true := rfl
private def d230_l6 : List DesubTree := d231 :: d230_tl
private theorem d230_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 6 d230_l6 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl lst_1310 (A0.setS 0 5) d232 = true := rfl
private def d230_l5 : List DesubTree := d232 :: d230_l6
private theorem d230_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 5 d230_l5 = true := checkDesubChildren_cons_of d232_ok d230_l6_ok
private def d233 : DesubTree := (DL 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl lst_1310 (A0.setS 0 4) d233 = true := rfl
private def d230_l4 : List DesubTree := d233 :: d230_l5
private theorem d230_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 4 d230_l4 = true := checkDesubChildren_cons_of d233_ok d230_l5_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl lst_1310 (A0.setS 0 3) d234 = true := rfl
private def d230_l3 : List DesubTree := d234 :: d230_l4
private theorem d230_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 3 d230_l3 = true := checkDesubChildren_cons_of d234_ok d230_l4_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl lst_1310 (A0.setS 0 2) d235 = true := rfl
private def d230_l2 : List DesubTree := d235 :: d230_l3
private theorem d230_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 2 d230_l2 = true := checkDesubChildren_cons_of d235_ok d230_l3_ok
private def d236 : DesubTree := (DL 0)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl lst_1310 (A0.setS 0 1) d236 = true := rfl
private def d230_l1 : List DesubTree := d236 :: d230_l2
private theorem d230_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 1 d230_l1 = true := checkDesubChildren_cons_of d236_ok d230_l2_ok
private def d237 : DesubTree := (DL 0)
private theorem d237_ok : checkDesubTree certSigmaS10Tbl lst_1310 (A0.setS 0 0) d237 = true := rfl
private def d230_l0 : List DesubTree := d237 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1310 A0 0 T 0 d230_l0 = true := checkDesubChildren_cons_of d237_ok d230_l1_ok
private def d230 : DesubTree := BS 0 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS10Tbl lst_1310 A0 d230 = true := checkDesubTree_branchS_of rfl d230_l0_ok
private def t239 : ShortTree := (PR 5 1)
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [F] t239 = true := rfl
private def h241 : HereWit := (HS (SW 3631 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h241_ok : checkHereWit certSigmaS10Tbl st_1310 1 [T] h241 = true := rfl
private def h243 : HereWit := (DF 4)
private theorem h243_ok : checkHereWit certSigmaS10Tbl st_1310 1 [F,T] h243 = true := rfl
private def h245 : HereWit := (DF 2)
private theorem h245_ok : checkHereWit certSigmaS10Tbl st_1310 1 [F,F,T] h245 = true := rfl
private def t246 : ShortTree := PF
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [F,F,F,T] t246 = true := rfl
private def h248 : HereWit := (DF 5)
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_1310 1 [T,F,F,T] h248 = true := rfl
private def t249 : ShortTree := (PR 5 1)
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [F,T,F,F,T] t249 = true := rfl
private def h251 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_1310 1 [T,T,F,F,T] h251 = true := rfl
private def t252 : ShortTree := (SN (some (DF 4)) (PR 6 1) (PR 5 1))
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [F,T,T,F,F,T] t252 = true := rfl
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [T,T,T,F,F,T] t253 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [T,T,F,F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [T,F,F,T] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t244 : ShortTree := SN (some h245) t246 t247
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [F,F,T] t244 = true := checkShortTree_node_of h245_ok t246_ok t247_ok
private def t254 : ShortTree := (PR 2 2)
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [T,F,T] t254 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t254
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t254_ok
private def t255 : ShortTree := (PR 6 1)
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [T,T] t255 = true := rfl
private def t240 : ShortTree := SN (some h241) t242 t255
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [T] t240 = true := checkShortTree_node_of h241_ok t242_ok t255_ok
private def t238 : ShortTree := SN none t239 t240
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_1310 1 F [] t238 = true := checkShortTree_node_of rfl t239_ok t240_ok
private theorem st_1310_ok : ∃ st mv, certSigmaS10Tbl.get 1310 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1310) (mv := MF 1 F (LD d230) t238) rfl (checkSigmaMove_freeze_of rfl d230_ok t238_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (HS (SW 2339 1 0 0 0 [0,0,3,4,2]))) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1311 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 6)) (PL 6 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1312 sl9 = true := rfl

private def st_1313 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T] [F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1313 : SState := ⟨st_1313.frags, setBit4 st_1313.lmask 1⟩
private def d256_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d256_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 9 d256_tl = true := rfl
private def d257 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d257_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 8) d257 = true := rfl
private def d256_l8 : List DesubTree := d257 :: d256_tl
private theorem d256_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 8 d256_l8 = true := checkDesubChildren_cons_of d257_ok d256_tl_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 7) d258 = true := rfl
private def d256_l7 : List DesubTree := d258 :: d256_l8
private theorem d256_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 7 d256_l7 = true := checkDesubChildren_cons_of d258_ok d256_l8_ok
private def d259 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)]),(DG 2 1)])
private theorem d259_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 6) d259 = true := rfl
private def d256_l6 : List DesubTree := d259 :: d256_l7
private theorem d256_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 6 d256_l6 = true := checkDesubChildren_cons_of d259_ok d256_l7_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 5) d260 = true := rfl
private def d256_l5 : List DesubTree := d260 :: d256_l6
private theorem d256_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 5 d256_l5 = true := checkDesubChildren_cons_of d260_ok d256_l6_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 4) d261 = true := rfl
private def d256_l4 : List DesubTree := d261 :: d256_l5
private theorem d256_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 4 d256_l4 = true := checkDesubChildren_cons_of d261_ok d256_l5_ok
private def d262 : DesubTree := (DL 0)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 3) d262 = true := rfl
private def d256_l3 : List DesubTree := d262 :: d256_l4
private theorem d256_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 3 d256_l3 = true := checkDesubChildren_cons_of d262_ok d256_l4_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 2) d263 = true := rfl
private def d256_l2 : List DesubTree := d263 :: d256_l3
private theorem d256_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 2 d256_l2 = true := checkDesubChildren_cons_of d263_ok d256_l3_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 1) d264 = true := rfl
private def d256_l1 : List DesubTree := d264 :: d256_l2
private theorem d256_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 1 d256_l1 = true := checkDesubChildren_cons_of d264_ok d256_l2_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl lst_1313 (A0.setS 0 0) d265 = true := rfl
private def d256_l0 : List DesubTree := d265 :: d256_l1
private theorem d256_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1313 A0 0 T 0 d256_l0 = true := checkDesubChildren_cons_of d265_ok d256_l1_ok
private def d256 : DesubTree := BS 0 d256_l0
private theorem d256_ok : checkDesubTree certSigmaS10Tbl lst_1313 A0 d256 = true := checkDesubTree_branchS_of rfl d256_l0_ok
private def t266 : ShortTree := (SN none (PR 5 1) (SN (some (HS (SW 3667 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (PR 5 1) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 5)) (PR 6 1) (PR 5 1)) PF))) (PR 2 2)) (PR 6 1)))
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_1313 1 F [] t266 = true := rfl
private theorem st_1313_ok : ∃ st mv, certSigmaS10Tbl.get 1313 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1313) (mv := MF 1 F (LD d256) t266) rfl (checkSigmaMove_freeze_of rfl d256_ok t266_ok)

private def sl10 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4)])) (SN none (PR 6 1) (PR 7 1)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1314 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1315 sl11 = true := rfl

private def st_1316 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1316 : SState := ⟨st_1316.frags, setBit4 st_1316.lmask 1⟩
private def d267_tl : List DesubTree := [(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d267_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 7 d267_tl = true := rfl
private def d268 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)])
private theorem d268_ok : checkDesubTree certSigmaS10Tbl lst_1316 (A0.setS 0 6) d268 = true := rfl
private def d267_l6 : List DesubTree := d268 :: d267_tl
private theorem d267_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 6 d267_l6 = true := checkDesubChildren_cons_of d268_ok d267_tl_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl lst_1316 (A0.setS 0 5) d269 = true := rfl
private def d267_l5 : List DesubTree := d269 :: d267_l6
private theorem d267_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 5 d267_l5 = true := checkDesubChildren_cons_of d269_ok d267_l6_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl lst_1316 (A0.setS 0 4) d270 = true := rfl
private def d267_l4 : List DesubTree := d270 :: d267_l5
private theorem d267_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 4 d267_l4 = true := checkDesubChildren_cons_of d270_ok d267_l5_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl lst_1316 (A0.setS 0 3) d271 = true := rfl
private def d267_l3 : List DesubTree := d271 :: d267_l4
private theorem d267_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 3 d267_l3 = true := checkDesubChildren_cons_of d271_ok d267_l4_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl lst_1316 (A0.setS 0 2) d272 = true := rfl
private def d267_l2 : List DesubTree := d272 :: d267_l3
private theorem d267_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 2 d267_l2 = true := checkDesubChildren_cons_of d272_ok d267_l3_ok
private def d273 : DesubTree := (DL 0)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl lst_1316 (A0.setS 0 1) d273 = true := rfl
private def d267_l1 : List DesubTree := d273 :: d267_l2
private theorem d267_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 1 d267_l1 = true := checkDesubChildren_cons_of d273_ok d267_l2_ok
private def d274 : DesubTree := (DL 0)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl lst_1316 (A0.setS 0 0) d274 = true := rfl
private def d267_l0 : List DesubTree := d274 :: d267_l1
private theorem d267_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1316 A0 0 T 0 d267_l0 = true := checkDesubChildren_cons_of d274_ok d267_l1_ok
private def d267 : DesubTree := BS 0 d267_l0
private theorem d267_ok : checkDesubTree certSigmaS10Tbl lst_1316 A0 d267 = true := checkDesubTree_branchS_of rfl d267_l0_ok
private def h277 : HereWit := (HS (SW 3638 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h277_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F] h277 = true := rfl
private def t278 : ShortTree := (PR 2 2)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F] t278 = true := rfl
private def h280 : HereWit := (DF 6)
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_1316 1 [T,F] h280 = true := rfl
private def h282 : HereWit := (DF 2)
private theorem h282_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,T,F] h282 = true := rfl
private def h284 : HereWit := (DF 4)
private theorem h284_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,F,T,F] h284 = true := rfl
private def t285 : ShortTree := PF
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,F,T,F] t285 = true := rfl
private def h287 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_1316 1 [T,F,F,T,F] h287 = true := rfl
private def t288 : ShortTree := (PR 2 2)
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,T,F,F,T,F] t288 = true := rfl
private def t289 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (PR 6 1) (PR 2 2)) PF)
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,T,F,F,T,F] t289 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t289
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,F,T,F] t286 = true := checkShortTree_node_of h287_ok t288_ok t289_ok
private def t283 : ShortTree := SN (some h284) t285 t286
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,T,F] t283 = true := checkShortTree_node_of h284_ok t285_ok t286_ok
private def t290 : ShortTree := PF
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,T,F] t290 = true := rfl
private def t281 : ShortTree := SN (some h282) t283 t290
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,T,F] t281 = true := checkShortTree_node_of h282_ok t283_ok t290_ok
private def t291 : ShortTree := (PR 6 1)
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,T,F] t291 = true := rfl
private def t279 : ShortTree := SN (some h280) t281 t291
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F] t279 = true := checkShortTree_node_of h280_ok t281_ok t291_ok
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def h293 : HereWit := (DF 5)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_1316 1 [T] h293 = true := rfl
private def h295 : HereWit := (DF 2)
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,T] h295 = true := rfl
private def h297 : HereWit := (DF 5)
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,F,T] h297 = true := rfl
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,F,T] t298 = true := rfl
private def h300 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_1316 1 [T,F,F,T] h300 = true := rfl
private def h302 : HereWit := (DF 2)
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,T,F,F,T] h302 = true := rfl
private def h304 : HereWit := (DF 4)
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,F,T,F,F,T] h304 = true := rfl
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,F,T,F,F,T] t305 = true := rfl
private def h307 : HereWit := (DF 5)
private theorem h307_ok : checkHereWit certSigmaS10Tbl st_1316 1 [T,F,F,T,F,F,T] h307 = true := rfl
private def t308 : ShortTree := PF
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,T,F,F,T,F,F,T] t308 = true := rfl
private def h310 : HereWit := (DF 2)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_1316 1 [T,T,F,F,T,F,F,T] h310 = true := rfl
private def h312 : HereWit := (DF 2)
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,T,T,F,F,T,F,F,T] h312 = true := rfl
private def h314 : HereWit := (DF 5)
private theorem h314_ok : checkHereWit certSigmaS10Tbl st_1316 1 [F,F,T,T,F,F,T,F,F,T] h314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,F,T,T,F,F,T,F,F,T] t315 = true := rfl
private def h317 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_1316 1 [T,F,F,T,T,F,F,T,F,F,T] h317 = true := rfl
private def t318 : ShortTree := (PR 6 1)
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,T,F,F,T,T,F,F,T,F,F,T] t318 = true := rfl
private def t319 : ShortTree := (SL (DF 2))
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,T,F,F,T,T,F,F,T,F,F,T] t319 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,F,T,T,F,F,T,F,F,T] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,T,T,F,F,T,F,F,T] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,T,T,F,F,T,F,F,T] t320 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t320
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,T,T,F,F,T,F,F,T] t311 = true := checkShortTree_node_of h312_ok t313_ok t320_ok
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,T,T,F,F,T,F,F,T] t321 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t321
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,T,F,F,T,F,F,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t321_ok
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,F,T,F,F,T] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t303 : ShortTree := SN (some h304) t305 t306
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,T,F,F,T] t303 = true := checkShortTree_node_of h304_ok t305_ok t306_ok
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,T,F,F,T] t322 = true := rfl
private def t301 : ShortTree := SN (some h302) t303 t322
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,T,F,F,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t322_ok
private def t323 : ShortTree := (SN (some (DF 2)) (SN (some (DF 5)) (PR 5 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,T,F,F,T] t323 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t323
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,F,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t323_ok
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,F,T] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def t324 : ShortTree := (PR 2 2)
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,F,T] t324 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t324
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [F,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t324_ok
private def t325 : ShortTree := (PR 5 1)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T,T] t325 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t325
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [T] t292 = true := checkShortTree_node_of h293_ok t294_ok t325_ok
private def t275 : ShortTree := SN none t276 t292
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_1316 1 F [] t275 = true := checkShortTree_node_of rfl t276_ok t292_ok
private theorem st_1316_ok : ∃ st mv, certSigmaS10Tbl.get 1316 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1316) (mv := MF 1 F (LD d267) t275) rfl (checkSigmaMove_freeze_of rfl d267_ok t275_ok)

private def st_1317 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def h328 : HereWit := (HS (SW 2341 1 0 0 0 [1,0,3,4,2]))
private theorem h328_ok : checkHereWit certSigmaS10Tbl st_1317 0 [F] h328 = true := rfl
private def h330 : HereWit := (DF 0)
private theorem h330_ok : checkHereWit certSigmaS10Tbl st_1317 0 [F,F] h330 = true := rfl
private def t331 : ShortTree := PF
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [F,F,F] t331 = true := rfl
private def h333 : HereWit := (DF 2)
private theorem h333_ok : checkHereWit certSigmaS10Tbl st_1317 0 [F,F,T] h333 = true := rfl
private def t334 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 3)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [F,F,T,F] t334 = true := rfl
private def t335 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [F,F,T,T] t335 = true := rfl
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [F,F,T] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t329 : ShortTree := SN (some h330) t331 t332
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [F,F] t329 = true := checkShortTree_node_of h330_ok t331_ok t332_ok
private def t336 : ShortTree := (PL 1 0)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [F,T] t336 = true := rfl
private def t327 : ShortTree := SN (some h328) t329 t336
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [F] t327 = true := checkShortTree_node_of h328_ok t329_ok t336_ok
private def t337 : ShortTree := (PL 1 0)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [T] t337 = true := rfl
private def t326 : ShortTree := SN none t327 t337
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1317 0 T [] t326 = true := checkShortTree_node_of rfl t327_ok t337_ok
private theorem st_1317_ok : ∃ st mv, certSigmaS10Tbl.get 1317 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1317) (mv := MF 0 T (LS (SW 2340 0 1 0 0 [0,1,2,3,4,5,6,7])) t326) rfl (checkSigmaMove_freeze_of rfl rfl t326_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1318 sl12 = true := rfl

private def st_1319 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1319 : SState := ⟨st_1319.frags, setBit4 st_1319.lmask 1⟩
private def d338_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d338_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 9 d338_tl = true := rfl
private def d339 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d339_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 8) d339 = true := rfl
private def d338_l8 : List DesubTree := d339 :: d338_tl
private theorem d338_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 8 d338_l8 = true := checkDesubChildren_cons_of d339_ok d338_tl_ok
private def d340 : DesubTree := (DL 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 7) d340 = true := rfl
private def d338_l7 : List DesubTree := d340 :: d338_l8
private theorem d338_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 7 d338_l7 = true := checkDesubChildren_cons_of d340_ok d338_l8_ok
private def d341 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)]),(DG 2 1)])
private theorem d341_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 6) d341 = true := rfl
private def d338_l6 : List DesubTree := d341 :: d338_l7
private theorem d338_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 6 d338_l6 = true := checkDesubChildren_cons_of d341_ok d338_l7_ok
private def d342 : DesubTree := (DL 0)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 5) d342 = true := rfl
private def d338_l5 : List DesubTree := d342 :: d338_l6
private theorem d338_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 5 d338_l5 = true := checkDesubChildren_cons_of d342_ok d338_l6_ok
private def d343 : DesubTree := (DL 0)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 4) d343 = true := rfl
private def d338_l4 : List DesubTree := d343 :: d338_l5
private theorem d338_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 4 d338_l4 = true := checkDesubChildren_cons_of d343_ok d338_l5_ok
private def d344 : DesubTree := (DL 0)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 3) d344 = true := rfl
private def d338_l3 : List DesubTree := d344 :: d338_l4
private theorem d338_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 3 d338_l3 = true := checkDesubChildren_cons_of d344_ok d338_l4_ok
private def d345 : DesubTree := (DL 0)
private theorem d345_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 2) d345 = true := rfl
private def d338_l2 : List DesubTree := d345 :: d338_l3
private theorem d338_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 2 d338_l2 = true := checkDesubChildren_cons_of d345_ok d338_l3_ok
private def d346 : DesubTree := (DL 0)
private theorem d346_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 1) d346 = true := rfl
private def d338_l1 : List DesubTree := d346 :: d338_l2
private theorem d338_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 1 d338_l1 = true := checkDesubChildren_cons_of d346_ok d338_l2_ok
private def d347 : DesubTree := (DL 0)
private theorem d347_ok : checkDesubTree certSigmaS10Tbl lst_1319 (A0.setS 0 0) d347 = true := rfl
private def d338_l0 : List DesubTree := d347 :: d338_l1
private theorem d338_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1319 A0 0 T 0 d338_l0 = true := checkDesubChildren_cons_of d347_ok d338_l1_ok
private def d338 : DesubTree := BS 0 d338_l0
private theorem d338_ok : checkDesubTree certSigmaS10Tbl lst_1319 A0 d338 = true := checkDesubTree_branchS_of rfl d338_l0_ok
private def t348 : ShortTree := (SN none (PR 4 1) (SN (some (HS (SW 3668 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))) (SN (some (DF 4)) (PR 5 1) (PR 4 1)) PF))) (PR 2 2)) (PR 5 1)))
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_1319 1 F [] t348 = true := rfl
private theorem st_1319_ok : ∃ st mv, certSigmaS10Tbl.get 1319 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1319) (mv := MF 1 F (LD d338) t348) rfl (checkSigmaMove_freeze_of rfl d338_ok t348_ok)

private def sl13 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4)])) (SN none (PR 6 1) (PR 7 1)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1320 sl13 = true := rfl

private def st_1321 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] [])] 0)
private def lst_1321 : SState := ⟨st_1321.frags, setBit4 st_1321.lmask 0⟩
private def d349_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d349_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1321 A0 0 T 1 d349_tl = true := rfl
private def d350 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d350_ok : checkDesubTree certSigmaS10Tbl lst_1321 (A0.setS 0 0) d350 = true := rfl
private def d349_l0 : List DesubTree := d350 :: d349_tl
private theorem d349_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1321 A0 0 T 0 d349_l0 = true := checkDesubChildren_cons_of d350_ok d349_tl_ok
private def d349 : DesubTree := BS 0 d349_l0
private theorem d349_ok : checkDesubTree certSigmaS10Tbl lst_1321 A0 d349 = true := checkDesubTree_branchS_of rfl d349_l0_ok
private def t351 : ShortTree := (SN none (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 1)) (PL 2 1))) (PL 2 1)) (PL 2 1))
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1321 0 T [] t351 = true := rfl
private theorem st_1321_ok : ∃ st mv, certSigmaS10Tbl.get 1321 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1321) (mv := MF 0 T (LD d349) t351) rfl (checkSigmaMove_freeze_of rfl d349_ok t351_ok)

private def st_1322 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1322 : SState := ⟨st_1322.frags, setBit4 st_1322.lmask 1⟩
private def d352_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 3),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d352_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 9 d352_tl = true := rfl
private def d353 : DesubTree := (BP 1 [(DG 2 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 3),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d353_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 8) d353 = true := rfl
private def d352_l8 : List DesubTree := d353 :: d352_tl
private theorem d352_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 8 d352_l8 = true := checkDesubChildren_cons_of d353_ok d352_tl_ok
private def d354 : DesubTree := (DL 0)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 7) d354 = true := rfl
private def d352_l7 : List DesubTree := d354 :: d352_l8
private theorem d352_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 7 d352_l7 = true := checkDesubChildren_cons_of d354_ok d352_l8_ok
private def d355 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 2 1)])
private theorem d355_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 6) d355 = true := rfl
private def d352_l6 : List DesubTree := d355 :: d352_l7
private theorem d352_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 6 d352_l6 = true := checkDesubChildren_cons_of d355_ok d352_l7_ok
private def d356 : DesubTree := (DL 0)
private theorem d356_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 5) d356 = true := rfl
private def d352_l5 : List DesubTree := d356 :: d352_l6
private theorem d352_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 5 d352_l5 = true := checkDesubChildren_cons_of d356_ok d352_l6_ok
private def d357 : DesubTree := (DL 0)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 4) d357 = true := rfl
private def d352_l4 : List DesubTree := d357 :: d352_l5
private theorem d352_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 4 d352_l4 = true := checkDesubChildren_cons_of d357_ok d352_l5_ok
private def d358 : DesubTree := (DL 0)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 3) d358 = true := rfl
private def d352_l3 : List DesubTree := d358 :: d352_l4
private theorem d352_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 3 d352_l3 = true := checkDesubChildren_cons_of d358_ok d352_l4_ok
private def d359 : DesubTree := (DL 0)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 2) d359 = true := rfl
private def d352_l2 : List DesubTree := d359 :: d352_l3
private theorem d352_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 2 d352_l2 = true := checkDesubChildren_cons_of d359_ok d352_l3_ok
private def d360 : DesubTree := (DL 0)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 1) d360 = true := rfl
private def d352_l1 : List DesubTree := d360 :: d352_l2
private theorem d352_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 1 d352_l1 = true := checkDesubChildren_cons_of d360_ok d352_l2_ok
private def d361 : DesubTree := (DL 0)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl lst_1322 (A0.setS 0 0) d361 = true := rfl
private def d352_l0 : List DesubTree := d361 :: d352_l1
private theorem d352_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1322 A0 0 T 0 d352_l0 = true := checkDesubChildren_cons_of d361_ok d352_l1_ok
private def d352 : DesubTree := BS 0 d352_l0
private theorem d352_ok : checkDesubTree certSigmaS10Tbl lst_1322 A0 d352 = true := checkDesubTree_branchS_of rfl d352_l0_ok
private def t363 : ShortTree := (SN (some (HS (SW 3691 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (PR 2 2) (SN (some (DF 5)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HD (BP 0 [(DR 3),(DR 3),(DR 0),(DR 3),(DR 0),(DR 0),(DR 3),(DR 3),(DR 0)]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 5 1) (PR 2 2)) PF))) PF) (PR 5 1)))
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [F] t363 = true := rfl
private def h365 : HereWit := (DF 4)
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_1322 1 [T] h365 = true := rfl
private def h367 : HereWit := (DF 2)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_1322 1 [F,T] h367 = true := rfl
private def h369 : HereWit := (DF 4)
private theorem h369_ok : checkHereWit certSigmaS10Tbl st_1322 1 [F,F,T] h369 = true := rfl
private def t370 : ShortTree := PF
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [F,F,F,T] t370 = true := rfl
private def h372 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))
private theorem h372_ok : checkHereWit certSigmaS10Tbl st_1322 1 [T,F,F,T] h372 = true := rfl
private def t373 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))) (PR 5 1) (SL (DF 2)))) PF) PF))) PF)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [F,T,F,F,T] t373 = true := rfl
private def t374 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [T,T,F,F,T] t374 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t374
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [T,F,F,T] t371 = true := checkShortTree_node_of h372_ok t373_ok t374_ok
private def t368 : ShortTree := SN (some h369) t370 t371
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [F,F,T] t368 = true := checkShortTree_node_of h369_ok t370_ok t371_ok
private def t375 : ShortTree := (PR 2 2)
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [T,F,T] t375 = true := rfl
private def t366 : ShortTree := SN (some h367) t368 t375
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [F,T] t366 = true := checkShortTree_node_of h367_ok t368_ok t375_ok
private def t376 : ShortTree := (PR 4 1)
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [T,T] t376 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t376
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [T] t364 = true := checkShortTree_node_of h365_ok t366_ok t376_ok
private def t362 : ShortTree := SN none t363 t364
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1322 1 F [] t362 = true := checkShortTree_node_of rfl t363_ok t364_ok
private theorem st_1322_ok : ∃ st mv, certSigmaS10Tbl.get 1322 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1322) (mv := MF 1 F (LD d352) t362) rfl (checkSigmaMove_freeze_of rfl d352_ok t362_ok)

private def st_1323 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def lst_1323 : SState := ⟨st_1323.frags, setBit4 st_1323.lmask 0⟩
private def d377_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d377_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1323 A0 0 T 1 d377_tl = true := rfl
private def d378 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d378_ok : checkDesubTree certSigmaS10Tbl lst_1323 (A0.setS 0 0) d378 = true := rfl
private def d377_l0 : List DesubTree := d378 :: d377_tl
private theorem d377_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1323 A0 0 T 0 d377_l0 = true := checkDesubChildren_cons_of d378_ok d377_tl_ok
private def d377 : DesubTree := BS 0 d377_l0
private theorem d377_ok : checkDesubTree certSigmaS10Tbl lst_1323 A0 d377 = true := checkDesubTree_branchS_of rfl d377_l0_ok
private def h381 : HereWit := (HS (SW 2341 1 0 0 0 [1,0,3,4,2]))
private theorem h381_ok : checkHereWit certSigmaS10Tbl st_1323 0 [F] h381 = true := rfl
private def h383 : HereWit := (DF 0)
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_1323 0 [F,F] h383 = true := rfl
private def t384 : ShortTree := PF
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [F,F,F] t384 = true := rfl
private def h386 : HereWit := (DF 1)
private theorem h386_ok : checkHereWit certSigmaS10Tbl st_1323 0 [F,F,T] h386 = true := rfl
private def t387 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 2 1) (SN (some (DF 1)) (SN (some (DF 2)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [F,F,T,F] t387 = true := rfl
private def t388 : ShortTree := (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [F,F,T,T] t388 = true := rfl
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [F,F,T] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [F,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t389 : ShortTree := (PL 2 1)
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [F,T] t389 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t389
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [F] t380 = true := checkShortTree_node_of h381_ok t382_ok t389_ok
private def t390 : ShortTree := (PL 2 1)
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [T] t390 = true := rfl
private def t379 : ShortTree := SN none t380 t390
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_1323 0 T [] t379 = true := checkShortTree_node_of rfl t380_ok t390_ok
private theorem st_1323_ok : ∃ st mv, certSigmaS10Tbl.get 1323 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1323) (mv := MF 0 T (LD d377) t379) rfl (checkSigmaMove_freeze_of rfl d377_ok t379_ok)

private def st_1324 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 0)
private def lst_1324 : SState := ⟨st_1324.frags, setBit4 st_1324.lmask 0⟩
private def d391_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d391_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1324 A0 0 T 1 d391_tl = true := rfl
private def d392 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d392_ok : checkDesubTree certSigmaS10Tbl lst_1324 (A0.setS 0 0) d392 = true := rfl
private def d391_l0 : List DesubTree := d392 :: d391_tl
private theorem d391_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1324 A0 0 T 0 d391_l0 = true := checkDesubChildren_cons_of d392_ok d391_tl_ok
private def d391 : DesubTree := BS 0 d391_l0
private theorem d391_ok : checkDesubTree certSigmaS10Tbl lst_1324 A0 d391 = true := checkDesubTree_branchS_of rfl d391_l0_ok
private def t393 : ShortTree := (SN none (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 1)) (PL 2 1))) (PL 2 1)) (PL 2 1))
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1324 0 T [] t393 = true := rfl
private theorem st_1324_ok : ∃ st mv, certSigmaS10Tbl.get 1324 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1324) (mv := MF 0 T (LD d391) t393) rfl (checkSigmaMove_freeze_of rfl d391_ok t393_ok)

private def st_1325 : SState := (SS [(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1325 : SState := ⟨st_1325.frags, setBit4 st_1325.lmask 1⟩
private def d394_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d394_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 7 d394_tl = true := rfl
private def d395 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 5 0),(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d395_ok : checkDesubTree certSigmaS10Tbl lst_1325 (A0.setS 1 6) d395 = true := rfl
private def d394_l6 : List DesubTree := d395 :: d394_tl
private theorem d394_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 6 d394_l6 = true := checkDesubChildren_cons_of d395_ok d394_tl_ok
private def d396 : DesubTree := (DL 3)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl lst_1325 (A0.setS 1 5) d396 = true := rfl
private def d394_l5 : List DesubTree := d396 :: d394_l6
private theorem d394_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 5 d394_l5 = true := checkDesubChildren_cons_of d396_ok d394_l6_ok
private def d397 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d397_ok : checkDesubTree certSigmaS10Tbl lst_1325 (A0.setS 1 4) d397 = true := rfl
private def d394_l4 : List DesubTree := d397 :: d394_l5
private theorem d394_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 4 d394_l4 = true := checkDesubChildren_cons_of d397_ok d394_l5_ok
private def d398 : DesubTree := (DL 3)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl lst_1325 (A0.setS 1 3) d398 = true := rfl
private def d394_l3 : List DesubTree := d398 :: d394_l4
private theorem d394_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 3 d394_l3 = true := checkDesubChildren_cons_of d398_ok d394_l4_ok
private def d399 : DesubTree := (DL 3)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl lst_1325 (A0.setS 1 2) d399 = true := rfl
private def d394_l2 : List DesubTree := d399 :: d394_l3
private theorem d394_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 2 d394_l2 = true := checkDesubChildren_cons_of d399_ok d394_l3_ok
private def d400 : DesubTree := (DL 3)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl lst_1325 (A0.setS 1 1) d400 = true := rfl
private def d394_l1 : List DesubTree := d400 :: d394_l2
private theorem d394_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 1 d394_l1 = true := checkDesubChildren_cons_of d400_ok d394_l2_ok
private def d401_tl : List DesubTree := [(DG 1 0),(BP 1 [(DG 5 0),(DG 5 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 5 0),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)])]
private theorem d401_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1325 (A0.setS 1 0) 0 F 4 d401_tl = true := rfl
private def d402 : DesubTree := (DG 1 0)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl lst_1325 ((A0.setS 1 0).setP 0 3) d402 = true := rfl
private def d401_l3 : List DesubTree := d402 :: d401_tl
private theorem d401_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1325 (A0.setS 1 0) 0 F 3 d401_l3 = true := checkDesubChildren_cons_of d402_ok d401_tl_ok
private def d403 : DesubTree := (DG 1 0)
private theorem d403_ok : checkDesubTree certSigmaS10Tbl lst_1325 ((A0.setS 1 0).setP 0 2) d403 = true := rfl
private def d401_l2 : List DesubTree := d403 :: d401_l3
private theorem d401_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1325 (A0.setS 1 0) 0 F 2 d401_l2 = true := checkDesubChildren_cons_of d403_ok d401_l3_ok
private def d404 : DesubTree := (DG 1 0)
private theorem d404_ok : checkDesubTree certSigmaS10Tbl lst_1325 ((A0.setS 1 0).setP 0 1) d404 = true := rfl
private def d401_l1 : List DesubTree := d404 :: d401_l2
private theorem d401_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1325 (A0.setS 1 0) 0 F 1 d401_l1 = true := checkDesubChildren_cons_of d404_ok d401_l2_ok
private def d405 : DesubTree := (DG 1 0)
private theorem d405_ok : checkDesubTree certSigmaS10Tbl lst_1325 ((A0.setS 1 0).setP 0 0) d405 = true := rfl
private def d401_l0 : List DesubTree := d405 :: d401_l1
private theorem d401_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1325 (A0.setS 1 0) 0 F 0 d401_l0 = true := checkDesubChildren_cons_of d405_ok d401_l1_ok
private def d401 : DesubTree := BP 0 d401_l0
private theorem d401_ok : checkDesubTree certSigmaS10Tbl lst_1325 (A0.setS 1 0) d401 = true := checkDesubTree_branchP_of rfl d401_l0_ok
private def d394_l0 : List DesubTree := d401 :: d394_l1
private theorem d394_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1325 A0 1 T 0 d394_l0 = true := checkDesubChildren_cons_of d401_ok d394_l1_ok
private def d394 : DesubTree := BS 1 d394_l0
private theorem d394_ok : checkDesubTree certSigmaS10Tbl lst_1325 A0 d394 = true := checkDesubTree_branchS_of rfl d394_l0_ok
private def h408 : HereWit := (HS (SW 3712 2 0 0 0 [5,4,7,6,3,2,0,1]))
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_1325 1 [F] h408 = true := rfl
private def t409 : ShortTree := (PR 1 2)
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,F] t409 = true := rfl
private def h411 : HereWit := (DF 6)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_1325 1 [T,F] h411 = true := rfl
private def h413 : HereWit := (DF 1)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_1325 1 [F,T,F] h413 = true := rfl
private def t414 : ShortTree := (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 6 1) (PR 1 2)) PF)))
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,F,T,F] t414 = true := rfl
private def t415 : ShortTree := PF
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,F,T,F] t415 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t415
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,T,F] t412 = true := checkShortTree_node_of h413_ok t414_ok t415_ok
private def t416 : ShortTree := (PR 6 1)
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,T,F] t416 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t416
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,F] t410 = true := checkShortTree_node_of h411_ok t412_ok t416_ok
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def h418 : HereWit := (DF 5)
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_1325 1 [T] h418 = true := rfl
private def h420 : HereWit := (DF 1)
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_1325 1 [F,T] h420 = true := rfl
private def h422 : HereWit := (DF 5)
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_1325 1 [F,F,T] h422 = true := rfl
private def t423 : ShortTree := PF
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,F,F,T] t423 = true := rfl
private def h425 : HereWit := (HD (BP 0 [(DR 3),(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 3)]))
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_1325 1 [T,F,F,T] h425 = true := rfl
private def h427 : HereWit := (DF 1)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_1325 1 [F,T,F,F,T] h427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 5)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 5)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3)]))) (PR 6 1) (SL (DF 1)))) PF) PF)))
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,F,T,F,F,T] t428 = true := rfl
private def t429 : ShortTree := PF
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,F,T,F,F,T] t429 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,T,F,F,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t430 : ShortTree := (SN (some (DF 1)) (SN (some (DF 5)) (PR 5 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 5)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 3)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,T,F,F,T] t430 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t430
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,F,F,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t430_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,F,T] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t431 : ShortTree := (PR 1 2)
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,F,T] t431 = true := rfl
private def t419 : ShortTree := SN (some h420) t421 t431
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [F,T] t419 = true := checkShortTree_node_of h420_ok t421_ok t431_ok
private def t432 : ShortTree := (PR 5 1)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T,T] t432 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t432
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [T] t417 = true := checkShortTree_node_of h418_ok t419_ok t432_ok
private def t406 : ShortTree := SN none t407 t417
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_1325 1 F [] t406 = true := checkShortTree_node_of rfl t407_ok t417_ok
private theorem st_1325_ok : ∃ st mv, certSigmaS10Tbl.get 1325 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1325) (mv := MF 1 F (LD d394) t406) rfl (checkSigmaMove_freeze_of rfl d394_ok t406_ok)

private def st_1326 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1] [] [F,T,T] [F,T]),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def h435 : HereWit := (HS (SW 2342 1 0 0 0 [1,2,0,3,4]))
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_1326 0 [F] h435 = true := rfl
private def h437 : HereWit := (DF 0)
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_1326 0 [F,F] h437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [F,F,F] t438 = true := rfl
private def h440 : HereWit := (DF 2)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_1326 0 [F,F,T] h440 = true := rfl
private def t441 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 3)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [F,F,T,F] t441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [F,F,T,T] t442 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [F,F,T] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [F,F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t443 : ShortTree := (PL 1 0)
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [F,T] t443 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t443
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [F] t434 = true := checkShortTree_node_of h435_ok t436_ok t443_ok
private def t444 : ShortTree := (PL 1 0)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [T] t444 = true := rfl
private def t433 : ShortTree := SN none t434 t444
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_1326 0 T [] t433 = true := checkShortTree_node_of rfl t434_ok t444_ok
private theorem st_1326_ok : ∃ st mv, certSigmaS10Tbl.get 1326 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1326) (mv := MF 0 T (LD (BS 0 [(BP 0 [(DR 1),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t433) rfl (checkSigmaMove_freeze_of rfl rfl t433_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1327 sl14 = true := rfl

private def st_1328 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1328 : SState := ⟨st_1328.frags, setBit4 st_1328.lmask 1⟩
private def d445_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1328 A0 0 T 6 d445_tl = true := rfl
private def d446 : DesubTree := (DL 0)
private theorem d446_ok : checkDesubTree certSigmaS10Tbl lst_1328 (A0.setS 0 5) d446 = true := rfl
private def d445_l5 : List DesubTree := d446 :: d445_tl
private theorem d445_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1328 A0 0 T 5 d445_l5 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d447 : DesubTree := (BP 0 [(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])
private theorem d447_ok : checkDesubTree certSigmaS10Tbl lst_1328 (A0.setS 0 4) d447 = true := rfl
private def d445_l4 : List DesubTree := d447 :: d445_l5
private theorem d445_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1328 A0 0 T 4 d445_l4 = true := checkDesubChildren_cons_of d447_ok d445_l5_ok
private def d448 : DesubTree := (DL 0)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl lst_1328 (A0.setS 0 3) d448 = true := rfl
private def d445_l3 : List DesubTree := d448 :: d445_l4
private theorem d445_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1328 A0 0 T 3 d445_l3 = true := checkDesubChildren_cons_of d448_ok d445_l4_ok
private def d449 : DesubTree := (DL 0)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl lst_1328 (A0.setS 0 2) d449 = true := rfl
private def d445_l2 : List DesubTree := d449 :: d445_l3
private theorem d445_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1328 A0 0 T 2 d445_l2 = true := checkDesubChildren_cons_of d449_ok d445_l3_ok
private def d450 : DesubTree := (DL 0)
private theorem d450_ok : checkDesubTree certSigmaS10Tbl lst_1328 (A0.setS 0 1) d450 = true := rfl
private def d445_l1 : List DesubTree := d450 :: d445_l2
private theorem d445_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1328 A0 0 T 1 d445_l1 = true := checkDesubChildren_cons_of d450_ok d445_l2_ok
private def d451 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])
private theorem d451_ok : checkDesubTree certSigmaS10Tbl lst_1328 (A0.setS 0 0) d451 = true := rfl
private def d445_l0 : List DesubTree := d451 :: d445_l1
private theorem d445_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1328 A0 0 T 0 d445_l0 = true := checkDesubChildren_cons_of d451_ok d445_l1_ok
private def d445 : DesubTree := BS 0 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS10Tbl lst_1328 A0 d445 = true := checkDesubTree_branchS_of rfl d445_l0_ok
private def h454 : HereWit := (HS (SW 3640 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h454_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F] h454 = true := rfl
private def t455 : ShortTree := (PR 4 0)
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F] t455 = true := rfl
private def h457 : HereWit := (DF 2)
private theorem h457_ok : checkHereWit certSigmaS10Tbl st_1328 1 [T,F] h457 = true := rfl
private def h459 : HereWit := (DF 2)
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,T,F] h459 = true := rfl
private def h461 : HereWit := (DF 4)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,F,T,F] h461 = true := rfl
private def t462 : ShortTree := PF
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,F,T,F] t462 = true := rfl
private def h464_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def d465_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d465_tl_ok : checkDesubChildren certSigmaS10Tbl h464_st A0 0 T 1 d465_tl = true := rfl
private def d466 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d466_ok : checkDesubTree certSigmaS10Tbl h464_st (A0.setS 0 0) d466 = true := rfl
private def d465_l0 : List DesubTree := d466 :: d465_tl
private theorem d465_l0_ok : checkDesubChildren certSigmaS10Tbl h464_st A0 0 T 0 d465_l0 = true := checkDesubChildren_cons_of d466_ok d465_tl_ok
private def d465 : DesubTree := BS 0 d465_l0
private theorem d465_ok : checkDesubTree certSigmaS10Tbl h464_st A0 d465 = true := checkDesubTree_branchS_of rfl d465_l0_ok
private def h464 : HereWit := HD d465
private theorem h464_ok : checkHereWit certSigmaS10Tbl st_1328 1 [T,F,F,T,F] h464 = true := checkHereWit_deadDesub_of (st' := h464_st) rfl d465_ok
private def t467 : ShortTree := (PR 4 0)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,T,F,F,T,F] t467 = true := rfl
private def t468 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF)
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,T,F,F,T,F] t468 = true := rfl
private def t463 : ShortTree := SN (some h464) t467 t468
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,F,T,F] t463 = true := checkShortTree_node_of h464_ok t467_ok t468_ok
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,T,F] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t469 : ShortTree := PF
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,T,F] t469 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t469
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,T,F] t458 = true := checkShortTree_node_of h459_ok t460_ok t469_ok
private def t470 : ShortTree := (PR 2 2)
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,T,F] t470 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t470
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F] t456 = true := checkShortTree_node_of h457_ok t458_ok t470_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def h472 : HereWit := (DF 2)
private theorem h472_ok : checkHereWit certSigmaS10Tbl st_1328 1 [T] h472 = true := rfl
private def h474 : HereWit := (DF 4)
private theorem h474_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,T] h474 = true := rfl
private def h476 : HereWit := (DF 5)
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,F,T] h476 = true := rfl
private def t477 : ShortTree := PF
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,F,T] t477 = true := rfl
private def h479_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def d480_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d480_tl_ok : checkDesubChildren certSigmaS10Tbl h479_st A0 0 T 1 d480_tl = true := rfl
private def d481 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d481_ok : checkDesubTree certSigmaS10Tbl h479_st (A0.setS 0 0) d481 = true := rfl
private def d480_l0 : List DesubTree := d481 :: d480_tl
private theorem d480_l0_ok : checkDesubChildren certSigmaS10Tbl h479_st A0 0 T 0 d480_l0 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d480 : DesubTree := BS 0 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS10Tbl h479_st A0 d480 = true := checkDesubTree_branchS_of rfl d480_l0_ok
private def h479 : HereWit := HD d480
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_1328 1 [T,F,F,T] h479 = true := checkHereWit_deadDesub_of (st' := h479_st) rfl d480_ok
private def h483 : HereWit := (DF 2)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,T,F,F,T] h483 = true := rfl
private def h485 : HereWit := (DF 4)
private theorem h485_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,F,T,F,F,T] h485 = true := rfl
private def t486 : ShortTree := PF
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,F,T,F,F,T] t486 = true := rfl
private def h488 : HereWit := (DF 5)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_1328 1 [T,F,F,T,F,F,T] h488 = true := rfl
private def t489 : ShortTree := PF
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,T,F,F,T,F,F,T] t489 = true := rfl
private def h491 : HereWit := (DF 2)
private theorem h491_ok : checkHereWit certSigmaS10Tbl st_1328 1 [T,T,F,F,T,F,F,T] h491 = true := rfl
private def h493 : HereWit := (DF 2)
private theorem h493_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,T,T,F,F,T,F,F,T] h493 = true := rfl
private def h495 : HereWit := (DF 5)
private theorem h495_ok : checkHereWit certSigmaS10Tbl st_1328 1 [F,F,T,T,F,F,T,F,F,T] h495 = true := rfl
private def t496 : ShortTree := PF
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,F,T,T,F,F,T,F,F,T] t496 = true := rfl
private def h498_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def d499_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d499_tl_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 0 T 1 d499_tl = true := rfl
private def d500 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d500_ok : checkDesubTree certSigmaS10Tbl h498_st (A0.setS 0 0) d500 = true := rfl
private def d499_l0 : List DesubTree := d500 :: d499_tl
private theorem d499_l0_ok : checkDesubChildren certSigmaS10Tbl h498_st A0 0 T 0 d499_l0 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d499 : DesubTree := BS 0 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS10Tbl h498_st A0 d499 = true := checkDesubTree_branchS_of rfl d499_l0_ok
private def h498 : HereWit := HD d499
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_1328 1 [T,F,F,T,T,F,F,T,F,F,T] h498 = true := checkHereWit_deadDesub_of (st' := h498_st) rfl d499_ok
private def t501 : ShortTree := (PR 2 2)
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,T,F,F,T,T,F,F,T,F,F,T] t501 = true := rfl
private def t502 : ShortTree := (SL (DF 2))
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,T,F,F,T,T,F,F,T,F,F,T] t502 = true := rfl
private def t497 : ShortTree := SN (some h498) t501 t502
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,F,T,T,F,F,T,F,F,T] t497 = true := checkShortTree_node_of h498_ok t501_ok t502_ok
private def t494 : ShortTree := SN (some h495) t496 t497
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,T,T,F,F,T,F,F,T] t494 = true := checkShortTree_node_of h495_ok t496_ok t497_ok
private def t503 : ShortTree := PF
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,T,T,F,F,T,F,F,T] t503 = true := rfl
private def t492 : ShortTree := SN (some h493) t494 t503
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,T,T,F,F,T,F,F,T] t492 = true := checkShortTree_node_of h493_ok t494_ok t503_ok
private def t504 : ShortTree := PF
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,T,T,F,F,T,F,F,T] t504 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t504
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,T,F,F,T,F,F,T] t490 = true := checkShortTree_node_of h491_ok t492_ok t504_ok
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,F,T,F,F,T] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t484 : ShortTree := SN (some h485) t486 t487
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,T,F,F,T] t484 = true := checkShortTree_node_of h485_ok t486_ok t487_ok
private def t505 : ShortTree := PF
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,T,F,F,T] t505 = true := rfl
private def t482 : ShortTree := SN (some h483) t484 t505
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,T,F,F,T] t482 = true := checkShortTree_node_of h483_ok t484_ok t505_ok
private def t506 : ShortTree := (SN (some (DF 2)) (SN (some (DF 5)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,T,F,F,T] t506 = true := rfl
private def t478 : ShortTree := SN (some h479) t482 t506
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,F,T] t478 = true := checkShortTree_node_of h479_ok t482_ok t506_ok
private def t475 : ShortTree := SN (some h476) t477 t478
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,F,T] t475 = true := checkShortTree_node_of h476_ok t477_ok t478_ok
private def t507 : ShortTree := (PR 4 0)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,F,T] t507 = true := rfl
private def t473 : ShortTree := SN (some h474) t475 t507
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [F,T] t473 = true := checkShortTree_node_of h474_ok t475_ok t507_ok
private def t508 : ShortTree := (PR 2 2)
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T,T] t508 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t508
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [T] t471 = true := checkShortTree_node_of h472_ok t473_ok t508_ok
private def t452 : ShortTree := SN none t453 t471
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1328 1 F [] t452 = true := checkShortTree_node_of rfl t453_ok t471_ok
private theorem st_1328_ok : ∃ st mv, certSigmaS10Tbl.get 1328 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1328) (mv := MF 1 F (LD d445) t452) rfl (checkSigmaMove_freeze_of rfl d445_ok t452_ok)

private def sl15 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 4)) (PR 6 1) (PR 4 0)) (PR 7 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (PR 1 0))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1329 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1331 sl16 = true := rfl

private def st_1333 : SState := (SS [(SF [0] [] [F,F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T]] [T] [])] 1)
private def lst_1333 : SState := ⟨st_1333.frags, setBit4 st_1333.lmask 1⟩
private def d509_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]
private theorem d509_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1333 A0 0 F 1 d509_tl = true := rfl
private def d510 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d510_ok : checkDesubTree certSigmaS10Tbl lst_1333 (A0.setP 0 0) d510 = true := rfl
private def d509_l0 : List DesubTree := d510 :: d509_tl
private theorem d509_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1333 A0 0 F 0 d509_l0 = true := checkDesubChildren_cons_of d510_ok d509_tl_ok
private def d509 : DesubTree := BP 0 d509_l0
private theorem d509_ok : checkDesubTree certSigmaS10Tbl lst_1333 A0 d509 = true := checkDesubTree_branchP_of rfl d509_l0_ok
private def t512 : ShortTree := (PR 4 0)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [F] t512 = true := rfl
private def h514 : HereWit := (DF 2)
private theorem h514_ok : checkHereWit certSigmaS10Tbl st_1333 1 [T] h514 = true := rfl
private def h516 : HereWit := (DF 4)
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_1333 1 [F,T] h516 = true := rfl
private def h518 : HereWit := (DF 4)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_1333 1 [F,F,T] h518 = true := rfl
private def t519 : ShortTree := PF
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [F,F,F,T] t519 = true := rfl
private def t520 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [T,F,F,T] t520 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [F,F,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t521 : ShortTree := (PR 4 0)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [T,F,T] t521 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t521
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [F,T] t515 = true := checkShortTree_node_of h516_ok t517_ok t521_ok
private def t522 : ShortTree := (PR 2 2)
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [T,T] t522 = true := rfl
private def t513 : ShortTree := SN (some h514) t515 t522
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [T] t513 = true := checkShortTree_node_of h514_ok t515_ok t522_ok
private def t511 : ShortTree := SN none t512 t513
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_1333 1 F [] t511 = true := checkShortTree_node_of rfl t512_ok t513_ok
private theorem st_1333_ok : ∃ st mv, certSigmaS10Tbl.get 1333 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1333) (mv := MF 1 F (LD d509) t511) rfl (checkSigmaMove_freeze_of rfl d509_ok t511_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1334 sl17 = true := rfl

private def st_1335 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1335 : SState := ⟨st_1335.frags, setBit4 st_1335.lmask 1⟩
private def d523_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d523_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1335 A0 0 T 6 d523_tl = true := rfl
private def d524 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d524_ok : checkDesubTree certSigmaS10Tbl lst_1335 (A0.setS 0 5) d524 = true := rfl
private def d523_l5 : List DesubTree := d524 :: d523_tl
private theorem d523_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1335 A0 0 T 5 d523_l5 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d525 : DesubTree := (DL 0)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl lst_1335 (A0.setS 0 4) d525 = true := rfl
private def d523_l4 : List DesubTree := d525 :: d523_l5
private theorem d523_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1335 A0 0 T 4 d523_l4 = true := checkDesubChildren_cons_of d525_ok d523_l5_ok
private def d526 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d526_ok : checkDesubTree certSigmaS10Tbl lst_1335 (A0.setS 0 3) d526 = true := rfl
private def d523_l3 : List DesubTree := d526 :: d523_l4
private theorem d523_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1335 A0 0 T 3 d523_l3 = true := checkDesubChildren_cons_of d526_ok d523_l4_ok
private def d527 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 2 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d527_ok : checkDesubTree certSigmaS10Tbl lst_1335 (A0.setS 0 2) d527 = true := rfl
private def d523_l2 : List DesubTree := d527 :: d523_l3
private theorem d523_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1335 A0 0 T 2 d523_l2 = true := checkDesubChildren_cons_of d527_ok d523_l3_ok
private def d528 : DesubTree := (DL 0)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl lst_1335 (A0.setS 0 1) d528 = true := rfl
private def d523_l1 : List DesubTree := d528 :: d523_l2
private theorem d523_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1335 A0 0 T 1 d523_l1 = true := checkDesubChildren_cons_of d528_ok d523_l2_ok
private def d529 : DesubTree := (DL 0)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl lst_1335 (A0.setS 0 0) d529 = true := rfl
private def d523_l0 : List DesubTree := d529 :: d523_l1
private theorem d523_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1335 A0 0 T 0 d523_l0 = true := checkDesubChildren_cons_of d529_ok d523_l1_ok
private def d523 : DesubTree := BS 0 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS10Tbl lst_1335 A0 d523 = true := checkDesubTree_branchS_of rfl d523_l0_ok
private def t531 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 5 1))
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [F] t531 = true := rfl
private def h533 : HereWit := (DF 5)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_1335 1 [T] h533 = true := rfl
private def h535_st : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F] [F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def d536_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d536_tl_ok : checkDesubChildren certSigmaS10Tbl h535_st A0 0 T 2 d536_tl = true := rfl
private def d537 : DesubTree := (DL 0)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl h535_st (A0.setS 0 1) d537 = true := rfl
private def d536_l1 : List DesubTree := d537 :: d536_tl
private theorem d536_l1_ok : checkDesubChildren certSigmaS10Tbl h535_st A0 0 T 1 d536_l1 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS10Tbl h535_st (A0.setS 0 0) d538 = true := rfl
private def d536_l0 : List DesubTree := d538 :: d536_l1
private theorem d536_l0_ok : checkDesubChildren certSigmaS10Tbl h535_st A0 0 T 0 d536_l0 = true := checkDesubChildren_cons_of d538_ok d536_l1_ok
private def d536 : DesubTree := BS 0 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS10Tbl h535_st A0 d536 = true := checkDesubTree_branchS_of rfl d536_l0_ok
private def h535 : HereWit := HD d536
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_1335 1 [F,T] h535 = true := checkHereWit_deadDesub_of (st' := h535_st) rfl d536_ok
private def h540 : HereWit := (DF 2)
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_1335 1 [F,F,T] h540 = true := rfl
private def t541 : ShortTree := PF
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [F,F,F,T] t541 = true := rfl
private def h543 : HereWit := (DF 4)
private theorem h543_ok : checkHereWit certSigmaS10Tbl st_1335 1 [T,F,F,T] h543 = true := rfl
private def h545_st : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def d546_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d546_tl_ok : checkDesubChildren certSigmaS10Tbl h545_st A0 0 T 2 d546_tl = true := rfl
private def d547 : DesubTree := (DL 0)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl h545_st (A0.setS 0 1) d547 = true := rfl
private def d546_l1 : List DesubTree := d547 :: d546_tl
private theorem d546_l1_ok : checkDesubChildren certSigmaS10Tbl h545_st A0 0 T 1 d546_l1 = true := checkDesubChildren_cons_of d547_ok d546_tl_ok
private def d548 : DesubTree := (DL 0)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl h545_st (A0.setS 0 0) d548 = true := rfl
private def d546_l0 : List DesubTree := d548 :: d546_l1
private theorem d546_l0_ok : checkDesubChildren certSigmaS10Tbl h545_st A0 0 T 0 d546_l0 = true := checkDesubChildren_cons_of d548_ok d546_l1_ok
private def d546 : DesubTree := BS 0 d546_l0
private theorem d546_ok : checkDesubTree certSigmaS10Tbl h545_st A0 d546 = true := checkDesubTree_branchS_of rfl d546_l0_ok
private def h545 : HereWit := HD d546
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_1335 1 [F,T,F,F,T] h545 = true := checkHereWit_deadDesub_of (st' := h545_st) rfl d546_ok
private def t549 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 5)))) PF) PF)))
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [F,F,T,F,F,T] t549 = true := rfl
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [T,F,T,F,F,T] t550 = true := rfl
private def t544 : ShortTree := SN (some h545) t549 t550
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [F,T,F,F,T] t544 = true := checkShortTree_node_of h545_ok t549_ok t550_ok
private def t551 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [T,T,F,F,T] t551 = true := rfl
private def t542 : ShortTree := SN (some h543) t544 t551
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [T,F,F,T] t542 = true := checkShortTree_node_of h543_ok t544_ok t551_ok
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [F,F,T] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t552 : ShortTree := (PR 2 2)
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [T,F,T] t552 = true := rfl
private def t534 : ShortTree := SN (some h535) t539 t552
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [F,T] t534 = true := checkShortTree_node_of h535_ok t539_ok t552_ok
private def t553 : ShortTree := (PR 4 0)
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [T,T] t553 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t553
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [T] t532 = true := checkShortTree_node_of h533_ok t534_ok t553_ok
private def t530 : ShortTree := SN none t531 t532
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_1335 1 F [] t530 = true := checkShortTree_node_of rfl t531_ok t532_ok
private theorem st_1335_ok : ∃ st mv, certSigmaS10Tbl.get 1335 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1335) (mv := MF 1 F (LD d523) t530) rfl (checkSigmaMove_freeze_of rfl d523_ok t530_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 1 0))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1336 sl18 = true := rfl

private def st_1338 : SState := (SS [(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1338 : SState := ⟨st_1338.frags, setBit4 st_1338.lmask 1⟩
private def d554_tl : List DesubTree := [(DL 3),(DL 3),(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3)]
private theorem d554_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1338 A0 1 T 6 d554_tl = true := rfl
private def d555 : DesubTree := (BP 0 [(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d555_ok : checkDesubTree certSigmaS10Tbl lst_1338 (A0.setS 1 5) d555 = true := rfl
private def d554_l5 : List DesubTree := d555 :: d554_tl
private theorem d554_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1338 A0 1 T 5 d554_l5 = true := checkDesubChildren_cons_of d555_ok d554_tl_ok
private def d556 : DesubTree := (DL 3)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl lst_1338 (A0.setS 1 4) d556 = true := rfl
private def d554_l4 : List DesubTree := d556 :: d554_l5
private theorem d554_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1338 A0 1 T 4 d554_l4 = true := checkDesubChildren_cons_of d556_ok d554_l5_ok
private def d557 : DesubTree := (BP 0 [(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d557_ok : checkDesubTree certSigmaS10Tbl lst_1338 (A0.setS 1 3) d557 = true := rfl
private def d554_l3 : List DesubTree := d557 :: d554_l4
private theorem d554_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1338 A0 1 T 3 d554_l3 = true := checkDesubChildren_cons_of d557_ok d554_l4_ok
private def d558 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DG 1 0),(DG 1 0)])
private theorem d558_ok : checkDesubTree certSigmaS10Tbl lst_1338 (A0.setS 1 2) d558 = true := rfl
private def d554_l2 : List DesubTree := d558 :: d554_l3
private theorem d554_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1338 A0 1 T 2 d554_l2 = true := checkDesubChildren_cons_of d558_ok d554_l3_ok
private def d559 : DesubTree := (DL 3)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl lst_1338 (A0.setS 1 1) d559 = true := rfl
private def d554_l1 : List DesubTree := d559 :: d554_l2
private theorem d554_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1338 A0 1 T 1 d554_l1 = true := checkDesubChildren_cons_of d559_ok d554_l2_ok
private def d560 : DesubTree := (DL 3)
private theorem d560_ok : checkDesubTree certSigmaS10Tbl lst_1338 (A0.setS 1 0) d560 = true := rfl
private def d554_l0 : List DesubTree := d560 :: d554_l1
private theorem d554_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1338 A0 1 T 0 d554_l0 = true := checkDesubChildren_cons_of d560_ok d554_l1_ok
private def d554 : DesubTree := BS 1 d554_l0
private theorem d554_ok : checkDesubTree certSigmaS10Tbl lst_1338 A0 d554 = true := checkDesubTree_branchS_of rfl d554_l0_ok
private def t562 : ShortTree := (SN (some (DF 6)) (PR 6 1) (PR 5 1))
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [F] t562 = true := rfl
private def h564 : HereWit := (DF 5)
private theorem h564_ok : checkHereWit certSigmaS10Tbl st_1338 1 [T] h564 = true := rfl
private def h566 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_1338 1 [F,T] h566 = true := rfl
private def h568 : HereWit := (DF 1)
private theorem h568_ok : checkHereWit certSigmaS10Tbl st_1338 1 [F,F,T] h568 = true := rfl
private def t569 : ShortTree := PF
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [F,F,F,T] t569 = true := rfl
private def h571 : HereWit := (DF 3)
private theorem h571_ok : checkHereWit certSigmaS10Tbl st_1338 1 [T,F,F,T] h571 = true := rfl
private def h573 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h573_ok : checkHereWit certSigmaS10Tbl st_1338 1 [F,T,F,F,T] h573 = true := rfl
private def t574 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 5)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 5)))) PF) PF)))
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [F,F,T,F,F,T] t574 = true := rfl
private def t575 : ShortTree := PF
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [T,F,T,F,F,T] t575 = true := rfl
private def t572 : ShortTree := SN (some h573) t574 t575
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [F,T,F,F,T] t572 = true := checkShortTree_node_of h573_ok t574_ok t575_ok
private def t576 : ShortTree := (SN (some (DF 5)) (SN (some (DF 1)) (PR 1 2) (SN (some (DF 3)) (SN (some (DF 5)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 5)) (SL (DF 1)) PF) (PR 6 1))) PF) PF)) PF)
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [T,T,F,F,T] t576 = true := rfl
private def t570 : ShortTree := SN (some h571) t572 t576
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [T,F,F,T] t570 = true := checkShortTree_node_of h571_ok t572_ok t576_ok
private def t567 : ShortTree := SN (some h568) t569 t570
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [F,F,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t570_ok
private def t577 : ShortTree := (PR 6 1)
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [T,F,T] t577 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t577
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [F,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t577_ok
private def t578 : ShortTree := (PR 1 2)
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [T,T] t578 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t578
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [T] t563 = true := checkShortTree_node_of h564_ok t565_ok t578_ok
private def t561 : ShortTree := SN none t562 t563
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_1338 1 F [] t561 = true := checkShortTree_node_of rfl t562_ok t563_ok
private theorem st_1338_ok : ∃ st mv, certSigmaS10Tbl.get 1338 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1338) (mv := MF 1 F (LD d554) t561) rfl (checkSigmaMove_freeze_of rfl d554_ok t561_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1339 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1340 sl20 = true := rfl

private def st_1341 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1341 : SState := ⟨st_1341.frags, setBit4 st_1341.lmask 1⟩
private def d579_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d579_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1341 A0 0 T 1 d579_tl = true := rfl
private def d580_tl : List DesubTree := [(DG 2 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d580_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1341 (A0.setS 0 0) 1 F 4 d580_tl = true := rfl
private def d581 : DesubTree := (DG 2 1)
private theorem d581_ok : checkDesubTree certSigmaS10Tbl lst_1341 ((A0.setS 0 0).setP 1 3) d581 = true := rfl
private def d580_l3 : List DesubTree := d581 :: d580_tl
private theorem d580_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1341 (A0.setS 0 0) 1 F 3 d580_l3 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d582 : DesubTree := (DG 2 1)
private theorem d582_ok : checkDesubTree certSigmaS10Tbl lst_1341 ((A0.setS 0 0).setP 1 2) d582 = true := rfl
private def d580_l2 : List DesubTree := d582 :: d580_l3
private theorem d580_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1341 (A0.setS 0 0) 1 F 2 d580_l2 = true := checkDesubChildren_cons_of d582_ok d580_l3_ok
private def d583 : DesubTree := (DG 2 1)
private theorem d583_ok : checkDesubTree certSigmaS10Tbl lst_1341 ((A0.setS 0 0).setP 1 1) d583 = true := rfl
private def d580_l1 : List DesubTree := d583 :: d580_l2
private theorem d580_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1341 (A0.setS 0 0) 1 F 1 d580_l1 = true := checkDesubChildren_cons_of d583_ok d580_l2_ok
private def d584 : DesubTree := (DG 2 1)
private theorem d584_ok : checkDesubTree certSigmaS10Tbl lst_1341 ((A0.setS 0 0).setP 1 0) d584 = true := rfl
private def d580_l0 : List DesubTree := d584 :: d580_l1
private theorem d580_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1341 (A0.setS 0 0) 1 F 0 d580_l0 = true := checkDesubChildren_cons_of d584_ok d580_l1_ok
private def d580 : DesubTree := BP 1 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS10Tbl lst_1341 (A0.setS 0 0) d580 = true := checkDesubTree_branchP_of rfl d580_l0_ok
private def d579_l0 : List DesubTree := d580 :: d579_tl
private theorem d579_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1341 A0 0 T 0 d579_l0 = true := checkDesubChildren_cons_of d580_ok d579_tl_ok
private def d579 : DesubTree := BS 0 d579_l0
private theorem d579_ok : checkDesubTree certSigmaS10Tbl lst_1341 A0 d579 = true := checkDesubTree_branchS_of rfl d579_l0_ok
private def t586 : ShortTree := (SN (some (DF 5)) (PR 5 1) (PR 4 1))
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [F] t586 = true := rfl
private def h588 : HereWit := (DF 4)
private theorem h588_ok : checkHereWit certSigmaS10Tbl st_1341 1 [T] h588 = true := rfl
private def h590 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_1341 1 [F,T] h590 = true := rfl
private def h592 : HereWit := (DF 2)
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_1341 1 [F,F,T] h592 = true := rfl
private def t593 : ShortTree := PF
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [F,F,F,T] t593 = true := rfl
private def h595 : HereWit := (DF 4)
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_1341 1 [T,F,F,T] h595 = true := rfl
private def t596 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [F,T,F,F,T] t596 = true := rfl
private def t597 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 5 1))) PF) PF)) PF)
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [T,T,F,F,T] t597 = true := rfl
private def t594 : ShortTree := SN (some h595) t596 t597
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [T,F,F,T] t594 = true := checkShortTree_node_of h595_ok t596_ok t597_ok
private def t591 : ShortTree := SN (some h592) t593 t594
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [F,F,T] t591 = true := checkShortTree_node_of h592_ok t593_ok t594_ok
private def t598 : ShortTree := (PR 5 1)
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [T,F,T] t598 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t598
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [F,T] t589 = true := checkShortTree_node_of h590_ok t591_ok t598_ok
private def t599 : ShortTree := (PR 2 2)
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [T,T] t599 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t599
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [T] t587 = true := checkShortTree_node_of h588_ok t589_ok t599_ok
private def t585 : ShortTree := SN none t586 t587
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_1341 1 F [] t585 = true := checkShortTree_node_of rfl t586_ok t587_ok
private theorem st_1341_ok : ∃ st mv, certSigmaS10Tbl.get 1341 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1341) (mv := MF 1 F (LD d579) t585) rfl (checkSigmaMove_freeze_of rfl d579_ok t585_ok)

private def st_1342 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] [])] 0)
private def lst_1342 : SState := ⟨st_1342.frags, setBit4 st_1342.lmask 0⟩
private def d600_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d600_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1342 A0 0 T 2 d600_tl = true := rfl
private def d601 : DesubTree := (DL 0)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl lst_1342 (A0.setS 0 1) d601 = true := rfl
private def d600_l1 : List DesubTree := d601 :: d600_tl
private theorem d600_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1342 A0 0 T 1 d600_l1 = true := checkDesubChildren_cons_of d601_ok d600_tl_ok
private def d602 : DesubTree := (DL 0)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl lst_1342 (A0.setS 0 0) d602 = true := rfl
private def d600_l0 : List DesubTree := d602 :: d600_l1
private theorem d600_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1342 A0 0 T 0 d600_l0 = true := checkDesubChildren_cons_of d602_ok d600_l1_ok
private def d600 : DesubTree := BS 0 d600_l0
private theorem d600_ok : checkDesubTree certSigmaS10Tbl lst_1342 A0 d600 = true := checkDesubTree_branchS_of rfl d600_l0_ok
private def t603 : ShortTree := (SN none (PL 2 1) (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_1342 0 T [] t603 = true := rfl
private theorem st_1342_ok : ∃ st mv, certSigmaS10Tbl.get 1342 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1342) (mv := MF 0 T (LD d600) t603) rfl (checkSigmaMove_freeze_of rfl d600_ok t603_ok)

private def st_1343 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F] [T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1343 : SState := ⟨st_1343.frags, setBit4 st_1343.lmask 1⟩
private def d604_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d604_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1343 A0 0 T 1 d604_tl = true := rfl
private def d605 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d605_ok : checkDesubTree certSigmaS10Tbl lst_1343 (A0.setS 0 0) d605 = true := rfl
private def d604_l0 : List DesubTree := d605 :: d604_tl
private theorem d604_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1343 A0 0 T 0 d604_l0 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d604 : DesubTree := BS 0 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS10Tbl lst_1343 A0 d604 = true := checkDesubTree_branchS_of rfl d604_l0_ok
private def t606 : ShortTree := (SN none (SN (some (HS (SW 3703 2 0 0 0 [5,4,8,7,6,3,0,2,1]))) (PR 5 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (PR 5 1) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 5 1)) PF))) PF) (PR 2 2))) (PR 4 1))
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_1343 1 F [] t606 = true := rfl
private theorem st_1343_ok : ∃ st mv, certSigmaS10Tbl.get 1343 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1343) (mv := MF 1 F (LD d604) t606) rfl (checkSigmaMove_freeze_of rfl d604_ok t606_ok)

private def sl21 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 7 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 7 1)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 1344 sl21 = true := rfl

private def st_1345 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1345 : SState := ⟨st_1345.frags, setBit4 st_1345.lmask 1⟩
private def d607_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d607_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1345 A0 0 T 1 d607_tl = true := rfl
private def d608 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d608_ok : checkDesubTree certSigmaS10Tbl lst_1345 (A0.setS 0 0) d608 = true := rfl
private def d607_l0 : List DesubTree := d608 :: d607_tl
private theorem d607_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1345 A0 0 T 0 d607_l0 = true := checkDesubChildren_cons_of d608_ok d607_tl_ok
private def d607 : DesubTree := BS 0 d607_l0
private theorem d607_ok : checkDesubTree certSigmaS10Tbl lst_1345 A0 d607 = true := checkDesubTree_branchS_of rfl d607_l0_ok
private def t610 : ShortTree := (SN (some (DF 6)) (PR 6 1) (PR 5 1))
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [F] t610 = true := rfl
private def h612 : HereWit := (DF 5)
private theorem h612_ok : checkHereWit certSigmaS10Tbl st_1345 1 [T] h612 = true := rfl
private def h614 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_1345 1 [F,T] h614 = true := rfl
private def h616 : HereWit := (DF 2)
private theorem h616_ok : checkHereWit certSigmaS10Tbl st_1345 1 [F,F,T] h616 = true := rfl
private def t617 : ShortTree := PF
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [F,F,F,T] t617 = true := rfl
private def h619 : HereWit := (DF 4)
private theorem h619_ok : checkHereWit certSigmaS10Tbl st_1345 1 [T,F,F,T] h619 = true := rfl
private def h621 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h621_ok : checkHereWit certSigmaS10Tbl st_1345 1 [F,T,F,F,T] h621 = true := rfl
private def t622 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 5)))) PF) PF)))
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [F,F,T,F,F,T] t622 = true := rfl
private def t623 : ShortTree := PF
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [T,F,T,F,F,T] t623 = true := rfl
private def t620 : ShortTree := SN (some h621) t622 t623
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [F,T,F,F,T] t620 = true := checkShortTree_node_of h621_ok t622_ok t623_ok
private def t624 : ShortTree := (SN (some (DF 5)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SL (DF 2)) PF) (PR 6 1))) PF) PF)) PF)
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [T,T,F,F,T] t624 = true := rfl
private def t618 : ShortTree := SN (some h619) t620 t624
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [T,F,F,T] t618 = true := checkShortTree_node_of h619_ok t620_ok t624_ok
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [F,F,T] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t625 : ShortTree := (PR 6 1)
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [T,F,T] t625 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t625
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [F,T] t613 = true := checkShortTree_node_of h614_ok t615_ok t625_ok
private def t626 : ShortTree := (PR 2 2)
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [T,T] t626 = true := rfl
private def t611 : ShortTree := SN (some h612) t613 t626
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [T] t611 = true := checkShortTree_node_of h612_ok t613_ok t626_ok
private def t609 : ShortTree := SN none t610 t611
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_1345 1 F [] t609 = true := checkShortTree_node_of rfl t610_ok t611_ok
private theorem st_1345_ok : ∃ st mv, certSigmaS10Tbl.get 1345 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1345) (mv := MF 1 F (LD d607) t609) rfl (checkSigmaMove_freeze_of rfl d607_ok t609_ok)

private def sl22 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 1346 sl22 = true := rfl

private def st_1347 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1347 : SState := ⟨st_1347.frags, setBit4 st_1347.lmask 2⟩
private def d627_tl : List DesubTree := [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 9 0),(DG 9 0),(DL 7),(DL 7),(DG 9 0),(DL 7),(DG 9 0),(DG 9 0),(DL 7),(DL 7),(DL 7)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d627_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1347 A0 0 T 1 d627_tl = true := rfl
private def d628 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 9 0),(DG 9 0),(DL 7),(DL 7),(DG 9 0),(DL 7),(DG 9 0),(DG 9 0),(DL 7),(DL 7),(DL 7)]),(DG 3 1),(DG 3 1),(BS 2 [(DG 9 0),(DG 9 0),(DL 7),(DL 7),(DG 9 0),(DL 7),(DG 9 0),(DG 9 0),(DL 7),(DL 7),(DL 7)])])
private theorem d628_ok : checkDesubTree certSigmaS10Tbl lst_1347 (A0.setS 0 0) d628 = true := rfl
private def d627_l0 : List DesubTree := d628 :: d627_tl
private theorem d627_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1347 A0 0 T 0 d627_l0 = true := checkDesubChildren_cons_of d628_ok d627_tl_ok
private def d627 : DesubTree := BS 0 d627_l0
private theorem d627_ok : checkDesubTree certSigmaS10Tbl lst_1347 A0 d627 = true := checkDesubTree_branchS_of rfl d627_l0_ok
private def t629 : ShortTree := (SN none (SN (some (HS (SW 3704 1 0 0 0 [4,8,5,6,7,0,2,3,1]))) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 9)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF))) PF) (PR 3 2))) (PR 9 1))
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_1347 2 F [] t629 = true := rfl
private theorem st_1347_ok : ∃ st mv, certSigmaS10Tbl.get 1347 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1347) (mv := MF 2 F (LD d627) t629) rfl (checkSigmaMove_freeze_of rfl d627_ok t629_ok)

private def sl23 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 7 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 7 1)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 1348 sl23 = true := rfl

private def st_1349 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1349 : SState := ⟨st_1349.frags, setBit4 st_1349.lmask 2⟩
private def d630_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d630_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1349 A0 0 T 1 d630_tl = true := rfl
private def d631 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d631_ok : checkDesubTree certSigmaS10Tbl lst_1349 (A0.setS 0 0) d631 = true := rfl
private def d630_l0 : List DesubTree := d631 :: d630_tl
private theorem d630_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1349 A0 0 T 0 d630_l0 = true := checkDesubChildren_cons_of d631_ok d630_tl_ok
private def d630 : DesubTree := BS 0 d630_l0
private theorem d630_ok : checkDesubTree certSigmaS10Tbl lst_1349 A0 d630 = true := checkDesubTree_branchS_of rfl d630_l0_ok
private def h634 : HereWit := (DF 7)
private theorem h634_ok : checkHereWit certSigmaS10Tbl st_1349 2 [F] h634 = true := rfl
private def t635 : ShortTree := (PR 6 2)
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [F,F] t635 = true := rfl
private def h637 : HereWit := (DF 3)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_1349 2 [T,F] h637 = true := rfl
private def h639 : HereWit := (DF 3)
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_1349 2 [F,T,F] h639 = true := rfl
private def t640 : ShortTree := (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF)))
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [F,F,T,F] t640 = true := rfl
private def t641 : ShortTree := PF
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [T,F,T,F] t641 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [F,T,F] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t642 : ShortTree := (PR 3 2)
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [T,T,F] t642 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t642
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [T,F] t636 = true := checkShortTree_node_of h637_ok t638_ok t642_ok
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [F] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t643 : ShortTree := (PR 9 1)
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [T] t643 = true := rfl
private def t632 : ShortTree := SN none t633 t643
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_1349 2 F [] t632 = true := checkShortTree_node_of rfl t633_ok t643_ok
private theorem st_1349_ok : ∃ st mv, certSigmaS10Tbl.get 1349 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1349) (mv := MF 2 F (LD d630) t632) rfl (checkSigmaMove_freeze_of rfl d630_ok t632_ok)

private def sl24 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 5 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 1350 sl24 = true := rfl

private def st_1351 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,1] [[T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1351 : SState := ⟨st_1351.frags, setBit4 st_1351.lmask 1⟩
private def d644_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1351 A0 0 T 1 d644_tl = true := rfl
private def d645 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d645_ok : checkDesubTree certSigmaS10Tbl lst_1351 (A0.setS 0 0) d645 = true := rfl
private def d644_l0 : List DesubTree := d645 :: d644_tl
private theorem d644_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1351 A0 0 T 0 d644_l0 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d644 : DesubTree := BS 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS10Tbl lst_1351 A0 d644 = true := checkDesubTree_branchS_of rfl d644_l0_ok
private def h648 : HereWit := (DF 4)
private theorem h648_ok : checkHereWit certSigmaS10Tbl st_1351 1 [F] h648 = true := rfl
private def h650 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_1351 1 [F,F] h650 = true := rfl
private def t651 : ShortTree := PF
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,F] t651 = true := rfl
private def h653 : HereWit := (DF 5)
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_1351 1 [F,F,T] h653 = true := rfl
private def h655 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h655_ok : checkHereWit certSigmaS10Tbl st_1351 1 [F,F,T,F] h655 = true := rfl
private def h657 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h657_ok : checkHereWit certSigmaS10Tbl st_1351 1 [F,F,T,F,F] h657 = true := rfl
private def t658 : ShortTree := PF
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,T,F,F,F] t658 = true := rfl
private def t659 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SL (DF 5))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 5)) PF) PF)) PF) PF))
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,T,F,F,T] t659 = true := rfl
private def t656 : ShortTree := SN (some h657) t658 t659
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,T,F,F] t656 = true := checkShortTree_node_of h657_ok t658_ok t659_ok
private def t660 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 5)) PF) PF))) PF) PF))
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,T,F,T] t660 = true := rfl
private def t654 : ShortTree := SN (some h655) t656 t660
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,T,F] t654 = true := checkShortTree_node_of h655_ok t656_ok t660_ok
private def t661 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,T,T] t661 = true := rfl
private def t652 : ShortTree := SN (some h653) t654 t661
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F,T] t652 = true := checkShortTree_node_of h653_ok t654_ok t661_ok
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t662 : ShortTree := (PL 4 0)
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F,T] t662 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t662
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [F] t647 = true := checkShortTree_node_of h648_ok t649_ok t662_ok
private def t663 : ShortTree := (PL 4 0)
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [T] t663 = true := rfl
private def t646 : ShortTree := SN none t647 t663
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_1351 1 T [] t646 = true := checkShortTree_node_of rfl t647_ok t663_ok
private theorem st_1351_ok : ∃ st mv, certSigmaS10Tbl.get 1351 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1351) (mv := MF 1 T (LD d644) t646) rfl (checkSigmaMove_freeze_of rfl d644_ok t646_ok)

private def sl25 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 1352 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 1354 sl26 = true := rfl

private def st_1355 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 1)
private def lst_1355 : SState := ⟨st_1355.frags, setBit4 st_1355.lmask 1⟩
private def d664_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]
private theorem d664_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1355 A0 0 F 1 d664_tl = true := rfl
private def d665 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d665_ok : checkDesubTree certSigmaS10Tbl lst_1355 (A0.setP 0 0) d665 = true := rfl
private def d664_l0 : List DesubTree := d665 :: d664_tl
private theorem d664_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1355 A0 0 F 0 d664_l0 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d664 : DesubTree := BP 0 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS10Tbl lst_1355 A0 d664 = true := checkDesubTree_branchP_of rfl d664_l0_ok
private def t667 : ShortTree := (PR 4 0)
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F] t667 = true := rfl
private def h669 : HereWit := (HS (SW 3723 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T] h669 = true := rfl
private def h671 : HereWit := (DF 5)
private theorem h671_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,T] h671 = true := rfl
private def h673 : HereWit := (DF 2)
private theorem h673_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,F,T] h673 = true := rfl
private def t674 : ShortTree := PF
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,F,T] t674 = true := rfl
private def h676 : HereWit := (DF 4)
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,F,F,T] h676 = true := rfl
private def t677 : ShortTree := (PR 4 0)
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,F,F,T] t677 = true := rfl
private def h679 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,T,F,F,T] h679 = true := rfl
private def h681 : HereWit := (DF 5)
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,T,T,F,F,T] h681 = true := rfl
private def h683 : HereWit := (DF 2)
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,F,T,T,F,F,T] h683 = true := rfl
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,F,T,T,F,F,T] t684 = true := rfl
private def h686 : HereWit := (DF 5)
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,F,F,T,T,F,F,T] h686 = true := rfl
private def t687 : ShortTree := (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 5)))) PF)
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,F,F,T,T,F,F,T] t687 = true := rfl
private def t688 : ShortTree := (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 5)) PF)) PF)
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,F,F,T,T,F,F,T] t688 = true := rfl
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,F,T,T,F,F,T] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,T,T,F,F,T] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t689 : ShortTree := (PR 4 0)
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,T,T,F,F,T] t689 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t689
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,T,F,F,T] t680 = true := checkShortTree_node_of h681_ok t682_ok t689_ok
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,T,F,F,T] t690 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t690
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,F,F,T] t678 = true := checkShortTree_node_of h679_ok t680_ok t690_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,F,T] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t672 : ShortTree := SN (some h673) t674 t675
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,T] t672 = true := checkShortTree_node_of h673_ok t674_ok t675_ok
private def t691 : ShortTree := (PR 2 2)
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,T] t691 = true := rfl
private def t670 : ShortTree := SN (some h671) t672 t691
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T] t670 = true := checkShortTree_node_of h671_ok t672_ok t691_ok
private def h693 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h693_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,T] h693 = true := rfl
private def h695 : HereWit := (DF 5)
private theorem h695_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,T,T] h695 = true := rfl
private def h697 : HereWit := (DF 2)
private theorem h697_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,F,T,T] h697 = true := rfl
private def t698 : ShortTree := PF
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,F,T,T] t698 = true := rfl
private def h700 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h700_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,F,F,T,T] h700 = true := rfl
private def t701 : ShortTree := (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF)
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,F,F,T,T] t701 = true := rfl
private def h703 : HereWit := (DF 5)
private theorem h703_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,T,F,F,T,T] h703 = true := rfl
private def h705 : HereWit := (DF 2)
private theorem h705_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,T,T,F,F,T,T] h705 = true := rfl
private def t706 : ShortTree := PF
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,T,T,F,F,T,T] t706 = true := rfl
private def h708 : HereWit := (DF 5)
private theorem h708_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,F,T,T,F,F,T,T] h708 = true := rfl
private def h710 : HereWit := (DF 5)
private theorem h710_ok : checkHereWit certSigmaS10Tbl st_1355 1 [F,T,F,T,T,F,F,T,T] h710 = true := rfl
private def t711 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 5)) (SL (DF 5))))
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,T,F,T,T,F,F,T,T] t711 = true := rfl
private def t712 : ShortTree := PF
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,T,F,T,T,F,F,T,T] t712 = true := rfl
private def t709 : ShortTree := SN (some h710) t711 t712
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,F,T,T,F,F,T,T] t709 = true := checkShortTree_node_of h710_ok t711_ok t712_ok
private def t713 : ShortTree := PF
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,F,T,T,F,F,T,T] t713 = true := rfl
private def t707 : ShortTree := SN (some h708) t709 t713
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,T,T,F,F,T,T] t707 = true := checkShortTree_node_of h708_ok t709_ok t713_ok
private def t704 : ShortTree := SN (some h705) t706 t707
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,T,F,F,T,T] t704 = true := checkShortTree_node_of h705_ok t706_ok t707_ok
private def t714 : ShortTree := PF
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,T,F,F,T,T] t714 = true := rfl
private def t702 : ShortTree := SN (some h703) t704 t714
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,F,F,T,T] t702 = true := checkShortTree_node_of h703_ok t704_ok t714_ok
private def t699 : ShortTree := SN (some h700) t701 t702
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,F,T,T] t699 = true := checkShortTree_node_of h700_ok t701_ok t702_ok
private def t696 : ShortTree := SN (some h697) t698 t699
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,F,T,T] t696 = true := checkShortTree_node_of h697_ok t698_ok t699_ok
private def h716 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_1355 1 [T,F,T,T] h716 = true := rfl
private def t717 : ShortTree := (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) PF) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 2)) PF) PF)) PF))) PF)
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,F,T,T] t717 = true := rfl
private def t718 : ShortTree := PF
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,F,T,T] t718 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,F,T,T] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t694 : ShortTree := SN (some h695) t696 t715
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [F,T,T] t694 = true := checkShortTree_node_of h695_ok t696_ok t715_ok
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T,T] t719 = true := rfl
private def t692 : ShortTree := SN (some h693) t694 t719
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T,T] t692 = true := checkShortTree_node_of h693_ok t694_ok t719_ok
private def t668 : ShortTree := SN (some h669) t670 t692
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [T] t668 = true := checkShortTree_node_of h669_ok t670_ok t692_ok
private def t666 : ShortTree := SN none t667 t668
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_1355 1 F [] t666 = true := checkShortTree_node_of rfl t667_ok t668_ok
private theorem st_1355_ok : ∃ st mv, certSigmaS10Tbl.get 1355 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1355) (mv := MF 1 F (LD d664) t666) rfl (checkSigmaMove_freeze_of rfl d664_ok t666_ok)

private def sl27 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 1356 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 1359 sl28 = true := rfl

private def st_1363 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1363 : SState := ⟨st_1363.frags, setBit4 st_1363.lmask 1⟩
private def d720_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]
private theorem d720_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1363 A0 0 F 1 d720_tl = true := rfl
private def d721 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d721_ok : checkDesubTree certSigmaS10Tbl lst_1363 (A0.setP 0 0) d721 = true := rfl
private def d720_l0 : List DesubTree := d721 :: d720_tl
private theorem d720_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1363 A0 0 F 0 d720_l0 = true := checkDesubChildren_cons_of d721_ok d720_tl_ok
private def d720 : DesubTree := BP 0 d720_l0
private theorem d720_ok : checkDesubTree certSigmaS10Tbl lst_1363 A0 d720 = true := checkDesubTree_branchP_of rfl d720_l0_ok
private def t723 : ShortTree := (PL 5 1)
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [F] t723 = true := rfl
private def h725 : HereWit := (HS (SW 3724 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h725_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T] h725 = true := rfl
private def h727 : HereWit := (DF 4)
private theorem h727_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F] h727 = true := rfl
private def h729 : HereWit := (DF 2)
private theorem h729_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F,F] h729 = true := rfl
private def t730 : ShortTree := PF
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,F] t730 = true := rfl
private def h732 : HereWit := (DF 4)
private theorem h732_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F,F,T] h732 = true := rfl
private def h734 : HereWit := (DF 2)
private theorem h734_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F,F,T,F] h734 = true := rfl
private def t735 : ShortTree := (PL 2 1)
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,F] t735 = true := rfl
private def h737 : HereWit := (DF 2)
private theorem h737_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F,F,T,F,T] h737 = true := rfl
private def t738 : ShortTree := PF
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,T,F] t738 = true := rfl
private def h740 : HereWit := (DF 5)
private theorem h740_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F,F,T,F,T,T] h740 = true := rfl
private def h742 : HereWit := (DF 4)
private theorem h742_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F,F,T,F,T,T,F] h742 = true := rfl
private def t743 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 2) (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 4)) PF)))
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,T,T,F,F] t743 = true := rfl
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,T,T,F,T] t744 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t744
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,T,T,F] t741 = true := checkShortTree_node_of h742_ok t743_ok t744_ok
private def t745 : ShortTree := PF
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,T,T,T] t745 = true := rfl
private def t739 : ShortTree := SN (some h740) t741 t745
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,T,T] t739 = true := checkShortTree_node_of h740_ok t741_ok t745_ok
private def t736 : ShortTree := SN (some h737) t738 t739
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F,T] t736 = true := checkShortTree_node_of h737_ok t738_ok t739_ok
private def t733 : ShortTree := SN (some h734) t735 t736
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,F] t733 = true := checkShortTree_node_of h734_ok t735_ok t736_ok
private def h747 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h747_ok : checkHereWit certSigmaS10Tbl st_1363 1 [T,F,F,T,T] h747 = true := rfl
private def t748 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF)
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,T,F] t748 = true := rfl
private def t749 : ShortTree := PF
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,T,T] t749 = true := rfl
private def t746 : ShortTree := SN (some h747) t748 t749
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T,T] t746 = true := checkShortTree_node_of h747_ok t748_ok t749_ok
private def t731 : ShortTree := SN (some h732) t733 t746
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F,T] t731 = true := checkShortTree_node_of h732_ok t733_ok t746_ok
private def t728 : ShortTree := SN (some h729) t730 t731
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,F] t728 = true := checkShortTree_node_of h729_ok t730_ok t731_ok
private def t750 : ShortTree := (PL 6 2)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F,T] t750 = true := rfl
private def t726 : ShortTree := SN (some h727) t728 t750
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,F] t726 = true := checkShortTree_node_of h727_ok t728_ok t750_ok
private def t751 : ShortTree := (PL 6 2)
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T,T] t751 = true := rfl
private def t724 : ShortTree := SN (some h725) t726 t751
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [T] t724 = true := checkShortTree_node_of h725_ok t726_ok t751_ok
private def t722 : ShortTree := SN none t723 t724
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_1363 1 T [] t722 = true := checkShortTree_node_of rfl t723_ok t724_ok
private theorem st_1363_ok : ∃ st mv, certSigmaS10Tbl.get 1363 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1363) (mv := MF 1 T (LD d720) t722) rfl (checkSigmaMove_freeze_of rfl d720_ok t722_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 1364 sl29 = true := rfl

private def st_1367 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1367 : SState := ⟨st_1367.frags, setBit4 st_1367.lmask 1⟩
private def d752_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 1 [(DG 5 0),(DG 5 0),(DR 4),(DG 5 0),(DR 4),(DR 4),(DG 5 0),(DG 5 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d752_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1367 A0 0 F 1 d752_tl = true := rfl
private def d753 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 5 0),(DG 5 0),(DR 4),(DG 5 0),(DR 4),(DR 4),(DG 5 0),(DG 5 0),(DR 4)]),(DG 2 0),(BP 1 [(DG 5 0),(DG 5 0),(DR 4),(DG 5 0),(DR 4),(DR 4),(DG 5 0),(DG 5 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d753_ok : checkDesubTree certSigmaS10Tbl lst_1367 (A0.setP 0 0) d753 = true := rfl
private def d752_l0 : List DesubTree := d753 :: d752_tl
private theorem d752_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1367 A0 0 F 0 d752_l0 = true := checkDesubChildren_cons_of d753_ok d752_tl_ok
private def d752 : DesubTree := BP 0 d752_l0
private theorem d752_ok : checkDesubTree certSigmaS10Tbl lst_1367 A0 d752 = true := checkDesubTree_branchP_of rfl d752_l0_ok
private def t755 : ShortTree := (PL 5 1)
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [F] t755 = true := rfl
private def h757 : HereWit := (HS (SW 3756 0 2 0 0 [0,4,1,2,3,6,5,8,7]))
private theorem h757_ok : checkHereWit certSigmaS10Tbl st_1367 1 [T] h757 = true := rfl
private def h759 : HereWit := (DF 5)
private theorem h759_ok : checkHereWit certSigmaS10Tbl st_1367 1 [T,F] h759 = true := rfl
private def h761 : HereWit := (DF 2)
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_1367 1 [T,F,F] h761 = true := rfl
private def t762 : ShortTree := PF
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,F,F,F] t762 = true := rfl
private def h764 : HereWit := (DF 5)
private theorem h764_ok : checkHereWit certSigmaS10Tbl st_1367 1 [T,F,F,T] h764 = true := rfl
private def t765 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (PL 6 2) (SN (some (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))) (SL (DF 5)) PF))) PF) PF)))
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,F,F,T,F] t765 = true := rfl
private def t766 : ShortTree := (SN (some (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,F,F,T,T] t766 = true := rfl
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,F,F,T] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def t760 : ShortTree := SN (some h761) t762 t763
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,F,F] t760 = true := checkShortTree_node_of h761_ok t762_ok t763_ok
private def t767 : ShortTree := (PL 6 2)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,F,T] t767 = true := rfl
private def t758 : ShortTree := SN (some h759) t760 t767
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,F] t758 = true := checkShortTree_node_of h759_ok t760_ok t767_ok
private def t768 : ShortTree := (PL 6 2)
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T,T] t768 = true := rfl
private def t756 : ShortTree := SN (some h757) t758 t768
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [T] t756 = true := checkShortTree_node_of h757_ok t758_ok t768_ok
private def t754 : ShortTree := SN none t755 t756
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_1367 1 T [] t754 = true := checkShortTree_node_of rfl t755_ok t756_ok
private theorem st_1367_ok : ∃ st mv, certSigmaS10Tbl.get 1367 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1367) (mv := MF 1 T (LD d752) t754) rfl (checkSigmaMove_freeze_of rfl d752_ok t754_ok)

private def sl30 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4)])) (SN none (PR 6 1) (PR 4 0))),
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 6 1) (PL 4 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 1368 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 6 1) (PL 4 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 1370 sl31 = true := rfl

private def st_1371 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F] [F,F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 1)
private def lst_1371 : SState := ⟨st_1371.frags, setBit4 st_1371.lmask 1⟩
private def d769_tl : List DesubTree := [(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d769_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1371 A0 0 F 4 d769_tl = true := rfl
private def d770 : DesubTree := (BS 1 [(DG 2 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d770_ok : checkDesubTree certSigmaS10Tbl lst_1371 (A0.setP 0 3) d770 = true := rfl
private def d769_l3 : List DesubTree := d770 :: d769_tl
private theorem d769_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1371 A0 0 F 3 d769_l3 = true := checkDesubChildren_cons_of d770_ok d769_tl_ok
private def d771 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d771_ok : checkDesubTree certSigmaS10Tbl lst_1371 (A0.setP 0 2) d771 = true := rfl
private def d769_l2 : List DesubTree := d771 :: d769_l3
private theorem d769_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1371 A0 0 F 2 d769_l2 = true := checkDesubChildren_cons_of d771_ok d769_l3_ok
private def d772 : DesubTree := (DR 0)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl lst_1371 (A0.setP 0 1) d772 = true := rfl
private def d769_l1 : List DesubTree := d772 :: d769_l2
private theorem d769_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1371 A0 0 F 1 d769_l1 = true := checkDesubChildren_cons_of d772_ok d769_l2_ok
private def d773 : DesubTree := (DR 0)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl lst_1371 (A0.setP 0 0) d773 = true := rfl
private def d769_l0 : List DesubTree := d773 :: d769_l1
private theorem d769_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1371 A0 0 F 0 d769_l0 = true := checkDesubChildren_cons_of d773_ok d769_l1_ok
private def d769 : DesubTree := BP 0 d769_l0
private theorem d769_ok : checkDesubTree certSigmaS10Tbl lst_1371 A0 d769 = true := checkDesubTree_branchP_of rfl d769_l0_ok
private def h776 : HereWit := (HS (SW 3751 2 0 0 0 [5,4,8,7,6,0,3,1,2]))
private theorem h776_ok : checkHereWit certSigmaS10Tbl st_1371 1 [F] h776 = true := rfl
private def t777 : ShortTree := (PL 4 1)
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_1371 1 T [F,F] t777 = true := rfl
private def h779 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 3)]))
private theorem h779_ok : checkHereWit certSigmaS10Tbl st_1371 1 [F,T] h779 = true := rfl
private def t780 : ShortTree := (PL 2 1)
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_1371 1 T [F,T,F] t780 = true := rfl
private def t781 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 3)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_1371 1 T [F,T,T] t781 = true := rfl
private def t778 : ShortTree := SN (some h779) t780 t781
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_1371 1 T [F,T] t778 = true := checkShortTree_node_of h779_ok t780_ok t781_ok
private def t775 : ShortTree := SN (some h776) t777 t778
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_1371 1 T [F] t775 = true := checkShortTree_node_of h776_ok t777_ok t778_ok
private def t782 : ShortTree := (SN (some (DF 2)) (PL 4 1) (PL 2 1))
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1371 1 T [T] t782 = true := rfl
private def t774 : ShortTree := SN none t775 t782
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_1371 1 T [] t774 = true := checkShortTree_node_of rfl t775_ok t782_ok
private theorem st_1371_ok : ∃ st mv, certSigmaS10Tbl.get 1371 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1371) (mv := MF 1 T (LD d769) t774) rfl (checkSigmaMove_freeze_of rfl d769_ok t774_ok)

private def sl32 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 6 1) (PL 4 0))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 1372 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 1373 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 1374 sl34 = true := rfl

private def st_1375 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1375 : SState := ⟨st_1375.frags, setBit4 st_1375.lmask 1⟩
private def d783_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d783_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1375 A0 0 F 1 d783_tl = true := rfl
private def d784 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d784_ok : checkDesubTree certSigmaS10Tbl lst_1375 (A0.setP 0 0) d784 = true := rfl
private def d783_l0 : List DesubTree := d784 :: d783_tl
private theorem d783_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1375 A0 0 F 0 d783_l0 = true := checkDesubChildren_cons_of d784_ok d783_tl_ok
private def d783 : DesubTree := BP 0 d783_l0
private theorem d783_ok : checkDesubTree certSigmaS10Tbl lst_1375 A0 d783 = true := checkDesubTree_branchP_of rfl d783_l0_ok
private def t786 : ShortTree := (PL 4 1)
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [F] t786 = true := rfl
private def h788 : HereWit := (HS (SW 3757 0 2 0 0 [0,3,1,2,5,4,6,8,7]))
private theorem h788_ok : checkHereWit certSigmaS10Tbl st_1375 1 [T] h788 = true := rfl
private def h790 : HereWit := (DF 4)
private theorem h790_ok : checkHereWit certSigmaS10Tbl st_1375 1 [T,F] h790 = true := rfl
private def h792 : HereWit := (DF 2)
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_1375 1 [T,F,F] h792 = true := rfl
private def t793 : ShortTree := PF
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,F,F,F] t793 = true := rfl
private def h795 : HereWit := (DF 4)
private theorem h795_ok : checkHereWit certSigmaS10Tbl st_1375 1 [T,F,F,T] h795 = true := rfl
private def t796 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 5 2) (SN (some (HD (BP 0 [(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))) (SL (DF 4)) PF))) PF) PF)))
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,F,F,T,F] t796 = true := rfl
private def t797 : ShortTree := (SN (some (HD (BP 0 [(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,F,F,T,T] t797 = true := rfl
private def t794 : ShortTree := SN (some h795) t796 t797
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,F,F,T] t794 = true := checkShortTree_node_of h795_ok t796_ok t797_ok
private def t791 : ShortTree := SN (some h792) t793 t794
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,F,F] t791 = true := checkShortTree_node_of h792_ok t793_ok t794_ok
private def t798 : ShortTree := (PL 5 2)
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,F,T] t798 = true := rfl
private def t789 : ShortTree := SN (some h790) t791 t798
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,F] t789 = true := checkShortTree_node_of h790_ok t791_ok t798_ok
private def t799 : ShortTree := (PL 5 2)
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T,T] t799 = true := rfl
private def t787 : ShortTree := SN (some h788) t789 t799
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [T] t787 = true := checkShortTree_node_of h788_ok t789_ok t799_ok
private def t785 : ShortTree := SN none t786 t787
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_1375 1 T [] t785 = true := checkShortTree_node_of rfl t786_ok t787_ok
private theorem st_1375_ok : ∃ st mv, certSigmaS10Tbl.get 1375 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1375) (mv := MF 1 T (LD d783) t785) rfl (checkSigmaMove_freeze_of rfl d783_ok t785_ok)

private def sl35 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4)])) (SN none (PR 6 1) (PR 4 0))),
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 6 1) (PL 4 0)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 1376 sl35 = true := rfl

private def sl36 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 6 1) (PL 4 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 1378 sl36 = true := rfl

private def st_1379 : SState := (SS [(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1379 : SState := ⟨st_1379.frags, setBit4 st_1379.lmask 2⟩
private def d800_tl : List DesubTree := [(DR 6),(BS 0 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DR 6),(DR 6),(BS 0 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d800_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1379 A0 2 F 4 d800_tl = true := rfl
private def d801 : DesubTree := (BS 0 [(DG 2 1),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d801_ok : checkDesubTree certSigmaS10Tbl lst_1379 (A0.setP 2 3) d801 = true := rfl
private def d800_l3 : List DesubTree := d801 :: d800_tl
private theorem d800_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1379 A0 2 F 3 d800_l3 = true := checkDesubChildren_cons_of d801_ok d800_tl_ok
private def d802 : DesubTree := (BS 0 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d802_ok : checkDesubTree certSigmaS10Tbl lst_1379 (A0.setP 2 2) d802 = true := rfl
private def d800_l2 : List DesubTree := d802 :: d800_l3
private theorem d800_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1379 A0 2 F 2 d800_l2 = true := checkDesubChildren_cons_of d802_ok d800_l3_ok
private def d803 : DesubTree := (DR 6)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl lst_1379 (A0.setP 2 1) d803 = true := rfl
private def d800_l1 : List DesubTree := d803 :: d800_l2
private theorem d800_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1379 A0 2 F 1 d800_l1 = true := checkDesubChildren_cons_of d803_ok d800_l2_ok
private def d804 : DesubTree := (DR 6)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl lst_1379 (A0.setP 2 0) d804 = true := rfl
private def d800_l0 : List DesubTree := d804 :: d800_l1
private theorem d800_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1379 A0 2 F 0 d800_l0 = true := checkDesubChildren_cons_of d804_ok d800_l1_ok
private def d800 : DesubTree := BP 2 d800_l0
private theorem d800_ok : checkDesubTree certSigmaS10Tbl lst_1379 A0 d800 = true := checkDesubTree_branchP_of rfl d800_l0_ok
private def h807 : HereWit := (HS (SW 3774 1 0 0 0 [3,7,5,4,6,1,0,2]))
private theorem h807_ok : checkHereWit certSigmaS10Tbl st_1379 2 [F] h807 = true := rfl
private def t808 : ShortTree := (PL 6 0)
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_1379 2 T [F,F] t808 = true := rfl
private def h810 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_1379 2 [F,T] h810 = true := rfl
private def t811 : ShortTree := (PL 2 1)
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_1379 2 T [F,T,F] t811 = true := rfl
private def t812 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 2 1) (PL 6 0)) (PL 6 0))) PF) PF)
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_1379 2 T [F,T,T] t812 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_1379 2 T [F,T] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_1379 2 T [F] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t813 : ShortTree := (SN (some (DF 2)) (PL 9 1) (PL 2 1))
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_1379 2 T [T] t813 = true := rfl
private def t805 : ShortTree := SN none t806 t813
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_1379 2 T [] t805 = true := checkShortTree_node_of rfl t806_ok t813_ok
private theorem st_1379_ok : ∃ st mv, certSigmaS10Tbl.get 1379 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1379) (mv := MF 2 T (LD d800) t805) rfl (checkSigmaMove_freeze_of rfl d800_ok t805_ok)

private def sl37 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)]),(DL 4),(DL 5),(DL 5),(DL 5)])) (SN none (PL 8 1) (SN (some (DF 5)) (PL 7 1) (PL 5 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (PL 3 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 1380 sl37 = true := rfl

private def st_1383 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1383 : SState := ⟨st_1383.frags, setBit4 st_1383.lmask 2⟩
private def d814_tl : List DesubTree := [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d814_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1383 A0 0 F 6 d814_tl = true := rfl
private def d815 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d815_ok : checkDesubTree certSigmaS10Tbl lst_1383 (A0.setP 0 5) d815 = true := rfl
private def d814_l5 : List DesubTree := d815 :: d814_tl
private theorem d814_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1383 A0 0 F 5 d814_l5 = true := checkDesubChildren_cons_of d815_ok d814_tl_ok
private def d816 : DesubTree := (DR 0)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl lst_1383 (A0.setP 0 4) d816 = true := rfl
private def d814_l4 : List DesubTree := d816 :: d814_l5
private theorem d814_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1383 A0 0 F 4 d814_l4 = true := checkDesubChildren_cons_of d816_ok d814_l5_ok
private def d817 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d817_ok : checkDesubTree certSigmaS10Tbl lst_1383 (A0.setP 0 3) d817 = true := rfl
private def d814_l3 : List DesubTree := d817 :: d814_l4
private theorem d814_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1383 A0 0 F 3 d814_l3 = true := checkDesubChildren_cons_of d817_ok d814_l4_ok
private def d818 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0)])
private theorem d818_ok : checkDesubTree certSigmaS10Tbl lst_1383 (A0.setP 0 2) d818 = true := rfl
private def d814_l2 : List DesubTree := d818 :: d814_l3
private theorem d814_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1383 A0 0 F 2 d814_l2 = true := checkDesubChildren_cons_of d818_ok d814_l3_ok
private def d819 : DesubTree := (DR 0)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl lst_1383 (A0.setP 0 1) d819 = true := rfl
private def d814_l1 : List DesubTree := d819 :: d814_l2
private theorem d814_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1383 A0 0 F 1 d814_l1 = true := checkDesubChildren_cons_of d819_ok d814_l2_ok
private def d820 : DesubTree := (DR 0)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl lst_1383 (A0.setP 0 0) d820 = true := rfl
private def d814_l0 : List DesubTree := d820 :: d814_l1
private theorem d814_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1383 A0 0 F 0 d814_l0 = true := checkDesubChildren_cons_of d820_ok d814_l1_ok
private def d814 : DesubTree := BP 0 d814_l0
private theorem d814_ok : checkDesubTree certSigmaS10Tbl lst_1383 A0 d814 = true := checkDesubTree_branchP_of rfl d814_l0_ok
private def h823 : HereWit := (HS (SW 3721 0 1 0 0 [0,1,3,2,7,4,5,6]))
private theorem h823_ok : checkHereWit certSigmaS10Tbl st_1383 2 [F] h823 = true := rfl
private def t824 : ShortTree := (PL 6 1)
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,F] t824 = true := rfl
private def h826_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [1] [] [F,T,T] [F,F,T,T])] 1)
private def d827_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d827_tl_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 F 3 d827_tl = true := rfl
private def d828 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)])
private theorem d828_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setP 0 2) d828 = true := rfl
private def d827_l2 : List DesubTree := d828 :: d827_tl
private theorem d827_l2_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 F 2 d827_l2 = true := checkDesubChildren_cons_of d828_ok d827_tl_ok
private def d829 : DesubTree := (DR 0)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setP 0 1) d829 = true := rfl
private def d827_l1 : List DesubTree := d829 :: d827_l2
private theorem d827_l1_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 F 1 d827_l1 = true := checkDesubChildren_cons_of d829_ok d827_l2_ok
private def d830 : DesubTree := (DR 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setP 0 0) d830 = true := rfl
private def d827_l0 : List DesubTree := d830 :: d827_l1
private theorem d827_l0_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 F 0 d827_l0 = true := checkDesubChildren_cons_of d830_ok d827_l1_ok
private def d827 : DesubTree := BP 0 d827_l0
private theorem d827_ok : checkDesubTree certSigmaS10Tbl h826_st A0 d827 = true := checkDesubTree_branchP_of rfl d827_l0_ok
private def h826 : HereWit := HD d827
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_1383 2 [F,T] h826 = true := checkHereWit_deadDesub_of (st' := h826_st) rfl d827_ok
private def t831 : ShortTree := (PL 3 1)
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,F] t831 = true := rfl
private def h833 : HereWit := (DF 3)
private theorem h833_ok : checkHereWit certSigmaS10Tbl st_1383 2 [F,T,T] h833 = true := rfl
private def h835 : HereWit := (DF 3)
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_1383 2 [F,T,T,F] h835 = true := rfl
private def h837_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [1] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T])] 1)
private def d838_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d838_tl_ok : checkDesubChildren certSigmaS10Tbl h837_st A0 0 F 3 d838_tl = true := rfl
private def d839 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)])
private theorem d839_ok : checkDesubTree certSigmaS10Tbl h837_st (A0.setP 0 2) d839 = true := rfl
private def d838_l2 : List DesubTree := d839 :: d838_tl
private theorem d838_l2_ok : checkDesubChildren certSigmaS10Tbl h837_st A0 0 F 2 d838_l2 = true := checkDesubChildren_cons_of d839_ok d838_tl_ok
private def d840 : DesubTree := (DR 0)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl h837_st (A0.setP 0 1) d840 = true := rfl
private def d838_l1 : List DesubTree := d840 :: d838_l2
private theorem d838_l1_ok : checkDesubChildren certSigmaS10Tbl h837_st A0 0 F 1 d838_l1 = true := checkDesubChildren_cons_of d840_ok d838_l2_ok
private def d841 : DesubTree := (DR 0)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl h837_st (A0.setP 0 0) d841 = true := rfl
private def d838_l0 : List DesubTree := d841 :: d838_l1
private theorem d838_l0_ok : checkDesubChildren certSigmaS10Tbl h837_st A0 0 F 0 d838_l0 = true := checkDesubChildren_cons_of d841_ok d838_l1_ok
private def d838 : DesubTree := BP 0 d838_l0
private theorem d838_ok : checkDesubTree certSigmaS10Tbl h837_st A0 d838 = true := checkDesubTree_branchP_of rfl d838_l0_ok
private def h837 : HereWit := HD d838
private theorem h837_ok : checkHereWit certSigmaS10Tbl st_1383 2 [F,T,T,F,F] h837 = true := checkHereWit_deadDesub_of (st' := h837_st) rfl d838_ok
private def t842 : ShortTree := PF
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,T,F,F,F] t842 = true := rfl
private def t843 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (PL 3 1) (PL 6 1)) (PL 6 1))
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,T,F,F,T] t843 = true := rfl
private def t836 : ShortTree := SN (some h837) t842 t843
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,T,F,F] t836 = true := checkShortTree_node_of h837_ok t842_ok t843_ok
private def t844 : ShortTree := PF
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,T,F,T] t844 = true := rfl
private def t834 : ShortTree := SN (some h835) t836 t844
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,T,F] t834 = true := checkShortTree_node_of h835_ok t836_ok t844_ok
private def t845 : ShortTree := PF
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,T,T] t845 = true := rfl
private def t832 : ShortTree := SN (some h833) t834 t845
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T,T] t832 = true := checkShortTree_node_of h833_ok t834_ok t845_ok
private def t825 : ShortTree := SN (some h826) t831 t832
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F,T] t825 = true := checkShortTree_node_of h826_ok t831_ok t832_ok
private def t822 : ShortTree := SN (some h823) t824 t825
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [F] t822 = true := checkShortTree_node_of h823_ok t824_ok t825_ok
private def t846 : ShortTree := (SN (some (DF 3)) (PL 9 1) (PL 3 1))
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [T] t846 = true := rfl
private def t821 : ShortTree := SN none t822 t846
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_1383 2 T [] t821 = true := checkShortTree_node_of rfl t822_ok t846_ok
private theorem st_1383_ok : ∃ st mv, certSigmaS10Tbl.get 1383 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1383) (mv := MF 2 T (LD d814) t821) rfl (checkSigmaMove_freeze_of rfl d814_ok t821_ok)

private def st_1384 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def t847 : ShortTree := (SN none (PL 6 1) (SN (some (HS (SW 2343 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 4)) (PL 6 1) (PL 7 1)) (PL 7 1))) (PL 3 1)) (PL 3 1)))
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_1384 1 T [] t847 = true := rfl
private theorem st_1384_ok : ∃ st mv, certSigmaS10Tbl.get 1384 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1384) (mv := MF 1 T (LD (BP 1 [(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4)])) t847) rfl (checkSigmaMove_freeze_of rfl rfl t847_ok)

private def sl38 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 6 1) (PL 4 0))),
  (MF 1 T (LD (BP 1 [(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 6 1) (PL 7 1)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 1385 sl38 = true := rfl

private def st_1387 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,1] [[T,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1387 : SState := ⟨st_1387.frags, setBit4 st_1387.lmask 1⟩
private def d848_tl : List DesubTree := [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d848_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1387 A0 0 F 6 d848_tl = true := rfl
private def d849 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d849_ok : checkDesubTree certSigmaS10Tbl lst_1387 (A0.setP 0 5) d849 = true := rfl
private def d848_l5 : List DesubTree := d849 :: d848_tl
private theorem d848_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1387 A0 0 F 5 d848_l5 = true := checkDesubChildren_cons_of d849_ok d848_tl_ok
private def d850 : DesubTree := (DR 0)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl lst_1387 (A0.setP 0 4) d850 = true := rfl
private def d848_l4 : List DesubTree := d850 :: d848_l5
private theorem d848_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1387 A0 0 F 4 d848_l4 = true := checkDesubChildren_cons_of d850_ok d848_l5_ok
private def d851 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d851_ok : checkDesubTree certSigmaS10Tbl lst_1387 (A0.setP 0 3) d851 = true := rfl
private def d848_l3 : List DesubTree := d851 :: d848_l4
private theorem d848_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1387 A0 0 F 3 d848_l3 = true := checkDesubChildren_cons_of d851_ok d848_l4_ok
private def d852 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)])
private theorem d852_ok : checkDesubTree certSigmaS10Tbl lst_1387 (A0.setP 0 2) d852 = true := rfl
private def d848_l2 : List DesubTree := d852 :: d848_l3
private theorem d848_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1387 A0 0 F 2 d848_l2 = true := checkDesubChildren_cons_of d852_ok d848_l3_ok
private def d853 : DesubTree := (DR 0)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl lst_1387 (A0.setP 0 1) d853 = true := rfl
private def d848_l1 : List DesubTree := d853 :: d848_l2
private theorem d848_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1387 A0 0 F 1 d848_l1 = true := checkDesubChildren_cons_of d853_ok d848_l2_ok
private def d854 : DesubTree := (DR 0)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl lst_1387 (A0.setP 0 0) d854 = true := rfl
private def d848_l0 : List DesubTree := d854 :: d848_l1
private theorem d848_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1387 A0 0 F 0 d848_l0 = true := checkDesubChildren_cons_of d854_ok d848_l1_ok
private def d848 : DesubTree := BP 0 d848_l0
private theorem d848_ok : checkDesubTree certSigmaS10Tbl lst_1387 A0 d848 = true := checkDesubTree_branchP_of rfl d848_l0_ok
private def h857 : HereWit := (HS (SW 3722 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h857_ok : checkHereWit certSigmaS10Tbl st_1387 1 [F] h857 = true := rfl
private def t858 : ShortTree := (PL 4 0)
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,F] t858 = true := rfl
private def h860_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [2] [] [F,T,T] [T,F,T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def d861_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d861_tl_ok : checkDesubChildren certSigmaS10Tbl h860_st A0 0 F 3 d861_tl = true := rfl
private def d862 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d862_ok : checkDesubTree certSigmaS10Tbl h860_st (A0.setP 0 2) d862 = true := rfl
private def d861_l2 : List DesubTree := d862 :: d861_tl
private theorem d861_l2_ok : checkDesubChildren certSigmaS10Tbl h860_st A0 0 F 2 d861_l2 = true := checkDesubChildren_cons_of d862_ok d861_tl_ok
private def d863 : DesubTree := (DR 0)
private theorem d863_ok : checkDesubTree certSigmaS10Tbl h860_st (A0.setP 0 1) d863 = true := rfl
private def d861_l1 : List DesubTree := d863 :: d861_l2
private theorem d861_l1_ok : checkDesubChildren certSigmaS10Tbl h860_st A0 0 F 1 d861_l1 = true := checkDesubChildren_cons_of d863_ok d861_l2_ok
private def d864 : DesubTree := (DR 0)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl h860_st (A0.setP 0 0) d864 = true := rfl
private def d861_l0 : List DesubTree := d864 :: d861_l1
private theorem d861_l0_ok : checkDesubChildren certSigmaS10Tbl h860_st A0 0 F 0 d861_l0 = true := checkDesubChildren_cons_of d864_ok d861_l1_ok
private def d861 : DesubTree := BP 0 d861_l0
private theorem d861_ok : checkDesubTree certSigmaS10Tbl h860_st A0 d861 = true := checkDesubTree_branchP_of rfl d861_l0_ok
private def h860 : HereWit := HD d861
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_1387 1 [F,T] h860 = true := checkHereWit_deadDesub_of (st' := h860_st) rfl d861_ok
private def t865 : ShortTree := (PL 2 1)
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,F] t865 = true := rfl
private def h867 : HereWit := (DF 2)
private theorem h867_ok : checkHereWit certSigmaS10Tbl st_1387 1 [F,T,T] h867 = true := rfl
private def h869 : HereWit := (DF 2)
private theorem h869_ok : checkHereWit certSigmaS10Tbl st_1387 1 [F,T,T,F] h869 = true := rfl
private def h871_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def d872_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d872_tl_ok : checkDesubChildren certSigmaS10Tbl h871_st A0 0 F 3 d872_tl = true := rfl
private def d873 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d873_ok : checkDesubTree certSigmaS10Tbl h871_st (A0.setP 0 2) d873 = true := rfl
private def d872_l2 : List DesubTree := d873 :: d872_tl
private theorem d872_l2_ok : checkDesubChildren certSigmaS10Tbl h871_st A0 0 F 2 d872_l2 = true := checkDesubChildren_cons_of d873_ok d872_tl_ok
private def d874 : DesubTree := (DR 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl h871_st (A0.setP 0 1) d874 = true := rfl
private def d872_l1 : List DesubTree := d874 :: d872_l2
private theorem d872_l1_ok : checkDesubChildren certSigmaS10Tbl h871_st A0 0 F 1 d872_l1 = true := checkDesubChildren_cons_of d874_ok d872_l2_ok
private def d875 : DesubTree := (DR 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl h871_st (A0.setP 0 0) d875 = true := rfl
private def d872_l0 : List DesubTree := d875 :: d872_l1
private theorem d872_l0_ok : checkDesubChildren certSigmaS10Tbl h871_st A0 0 F 0 d872_l0 = true := checkDesubChildren_cons_of d875_ok d872_l1_ok
private def d872 : DesubTree := BP 0 d872_l0
private theorem d872_ok : checkDesubTree certSigmaS10Tbl h871_st A0 d872 = true := checkDesubTree_branchP_of rfl d872_l0_ok
private def h871 : HereWit := HD d872
private theorem h871_ok : checkHereWit certSigmaS10Tbl st_1387 1 [F,T,T,F,F] h871 = true := checkHereWit_deadDesub_of (st' := h871_st) rfl d872_ok
private def t876 : ShortTree := PF
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,T,F,F,F] t876 = true := rfl
private def t877 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,T,F,F,T] t877 = true := rfl
private def t870 : ShortTree := SN (some h871) t876 t877
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,T,F,F] t870 = true := checkShortTree_node_of h871_ok t876_ok t877_ok
private def t878 : ShortTree := PF
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,T,F,T] t878 = true := rfl
private def t868 : ShortTree := SN (some h869) t870 t878
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,T,F] t868 = true := checkShortTree_node_of h869_ok t870_ok t878_ok
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,T,T] t879 = true := rfl
private def t866 : ShortTree := SN (some h867) t868 t879
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T,T] t866 = true := checkShortTree_node_of h867_ok t868_ok t879_ok
private def t859 : ShortTree := SN (some h860) t865 t866
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F,T] t859 = true := checkShortTree_node_of h860_ok t865_ok t866_ok
private def t856 : ShortTree := SN (some h857) t858 t859
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [F] t856 = true := checkShortTree_node_of h857_ok t858_ok t859_ok
private def t880 : ShortTree := (SN (some (DF 2)) (PL 5 1) (PL 2 1))
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [T] t880 = true := rfl
private def t855 : ShortTree := SN none t856 t880
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_1387 1 T [] t855 = true := checkShortTree_node_of rfl t856_ok t880_ok
private theorem st_1387_ok : ∃ st mv, certSigmaS10Tbl.get 1387 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1387) (mv := MF 1 T (LD d848) t855) rfl (checkSigmaMove_freeze_of rfl d848_ok t855_ok)

private def sl39 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 7 1) (SN (some (DF 3)) (PL 6 1) (PL 3 1)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 1388 sl39 = true := rfl

private def sl40 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 1 0) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 1) (PL 1 0))))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 1390 sl40 = true := rfl

private def st_1391 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 1)
private def lst_1391 : SState := ⟨st_1391.frags, setBit4 st_1391.lmask 1⟩
private def d881_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])]
private theorem d881_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 9 d881_tl = true := rfl
private def d882 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d882_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 8) d882 = true := rfl
private def d881_l8 : List DesubTree := d882 :: d881_tl
private theorem d881_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 8 d881_l8 = true := checkDesubChildren_cons_of d882_ok d881_tl_ok
private def d883 : DesubTree := (DL 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 7) d883 = true := rfl
private def d881_l7 : List DesubTree := d883 :: d881_l8
private theorem d881_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 7 d881_l7 = true := checkDesubChildren_cons_of d883_ok d881_l8_ok
private def d884 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d884_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 6) d884 = true := rfl
private def d881_l6 : List DesubTree := d884 :: d881_l7
private theorem d881_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 6 d881_l6 = true := checkDesubChildren_cons_of d884_ok d881_l7_ok
private def d885 : DesubTree := (DL 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 5) d885 = true := rfl
private def d881_l5 : List DesubTree := d885 :: d881_l6
private theorem d881_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 5 d881_l5 = true := checkDesubChildren_cons_of d885_ok d881_l6_ok
private def d886 : DesubTree := (DL 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 4) d886 = true := rfl
private def d881_l4 : List DesubTree := d886 :: d881_l5
private theorem d881_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 4 d881_l4 = true := checkDesubChildren_cons_of d886_ok d881_l5_ok
private def d887 : DesubTree := (DL 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 3) d887 = true := rfl
private def d881_l3 : List DesubTree := d887 :: d881_l4
private theorem d881_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 3 d881_l3 = true := checkDesubChildren_cons_of d887_ok d881_l4_ok
private def d888 : DesubTree := (DL 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 2) d888 = true := rfl
private def d881_l2 : List DesubTree := d888 :: d881_l3
private theorem d881_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 2 d881_l2 = true := checkDesubChildren_cons_of d888_ok d881_l3_ok
private def d889 : DesubTree := (DL 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 1) d889 = true := rfl
private def d881_l1 : List DesubTree := d889 :: d881_l2
private theorem d881_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 1 d881_l1 = true := checkDesubChildren_cons_of d889_ok d881_l2_ok
private def d890 : DesubTree := (DL 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl lst_1391 (A0.setS 0 0) d890 = true := rfl
private def d881_l0 : List DesubTree := d890 :: d881_l1
private theorem d881_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1391 A0 0 T 0 d881_l0 = true := checkDesubChildren_cons_of d890_ok d881_l1_ok
private def d881 : DesubTree := BS 0 d881_l0
private theorem d881_ok : checkDesubTree certSigmaS10Tbl lst_1391 A0 d881 = true := checkDesubTree_branchS_of rfl d881_l0_ok
private def t892 : ShortTree := (PL 4 0)
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [F] t892 = true := rfl
private def h894 : HereWit := (DF 2)
private theorem h894_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T] h894 = true := rfl
private def h896 : HereWit := (DF 2)
private theorem h896_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F] h896 = true := rfl
private def h898 : HereWit := (DF 4)
private theorem h898_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F] h898 = true := rfl
private def t899 : ShortTree := PF
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,F] t899 = true := rfl
private def h901 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])]))
private theorem h901_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F,T] h901 = true := rfl
private def h903 : HereWit := (DF 4)
private theorem h903_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F,T,F] h903 = true := rfl
private def t904 : ShortTree := (PL 4 0)
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,F] t904 = true := rfl
private def h906 : HereWit := (DF 5)
private theorem h906_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F,T,F,T] h906 = true := rfl
private def t907 : ShortTree := PF
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,F] t907 = true := rfl
private def h909 : HereWit := (DF 2)
private theorem h909_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F,T,F,T,T] h909 = true := rfl
private def h911 : HereWit := (DF 2)
private theorem h911_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F,T,F,T,T,F] h911 = true := rfl
private def h913 : HereWit := (DF 4)
private theorem h913_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F,T,F,T,T,F,F] h913 = true := rfl
private def t914 : ShortTree := PF
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,F,F,F] t914 = true := rfl
private def h916 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])]))
private theorem h916_ok : checkHereWit certSigmaS10Tbl st_1391 1 [T,F,F,T,F,T,T,F,F,T] h916 = true := rfl
private def t917 : ShortTree := (PL 2 1)
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,F,F,T,F] t917 = true := rfl
private def t918 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,F,F,T,T] t918 = true := rfl
private def t915 : ShortTree := SN (some h916) t917 t918
private theorem t915_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,F,F,T] t915 = true := checkShortTree_node_of h916_ok t917_ok t918_ok
private def t912 : ShortTree := SN (some h913) t914 t915
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,F,F] t912 = true := checkShortTree_node_of h913_ok t914_ok t915_ok
private def t919 : ShortTree := PF
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,F,T] t919 = true := rfl
private def t910 : ShortTree := SN (some h911) t912 t919
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,F] t910 = true := checkShortTree_node_of h911_ok t912_ok t919_ok
private def t920 : ShortTree := PF
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T,T] t920 = true := rfl
private def t908 : ShortTree := SN (some h909) t910 t920
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T,T] t908 = true := checkShortTree_node_of h909_ok t910_ok t920_ok
private def t905 : ShortTree := SN (some h906) t907 t908
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F,T] t905 = true := checkShortTree_node_of h906_ok t907_ok t908_ok
private def t902 : ShortTree := SN (some h903) t904 t905
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,F] t902 = true := checkShortTree_node_of h903_ok t904_ok t905_ok
private def t921 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T,T] t921 = true := rfl
private def t900 : ShortTree := SN (some h901) t902 t921
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F,T] t900 = true := checkShortTree_node_of h901_ok t902_ok t921_ok
private def t897 : ShortTree := SN (some h898) t899 t900
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,F] t897 = true := checkShortTree_node_of h898_ok t899_ok t900_ok
private def t922 : ShortTree := (PL 2 1)
private theorem t922_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F,T] t922 = true := rfl
private def t895 : ShortTree := SN (some h896) t897 t922
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,F] t895 = true := checkShortTree_node_of h896_ok t897_ok t922_ok
private def t923 : ShortTree := (PL 2 1)
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T,T] t923 = true := rfl
private def t893 : ShortTree := SN (some h894) t895 t923
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [T] t893 = true := checkShortTree_node_of h894_ok t895_ok t923_ok
private def t891 : ShortTree := SN none t892 t893
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_1391 1 T [] t891 = true := checkShortTree_node_of rfl t892_ok t893_ok
private theorem st_1391_ok : ∃ st mv, certSigmaS10Tbl.get 1391 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1391) (mv := MF 1 T (LD d881) t891) rfl (checkSigmaMove_freeze_of rfl d881_ok t891_ok)

private def sl41 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 1392 sl41 = true := rfl

theorem sigmaS10P14_ok :
    ∀ i, 1293 ≤ i → i < 1394 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1339
  · 
    by_cases h1 : i < 1316
    · 
      by_cases h2 : i < 1304
      · 
        by_cases h3 : i < 1299
        · 
          by_cases h4 : i < 1296
          · 
            by_cases h5 : i < 1294
            · exact (by omega : 1293 = i) ▸ st_1293_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1296; omega)
          · 
            by_cases h6 : i < 1297
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1297; omega)
            · 
              by_cases h7 : i < 1298
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1298; omega)
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1299; omega)
        · 
          by_cases h8 : i < 1301
          · 
            by_cases h9 : i < 1300
            · exact (by omega : 1299 = i) ▸ st_1299_ok
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1301; omega)
          · 
            by_cases h10 : i < 1302
            · exact (by omega : 1301 = i) ▸ st_1301_ok
            · 
              by_cases h11 : i < 1303
              · exact (by omega : 1302 = i) ▸ st_1302_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1304; omega)
      · 
        by_cases h12 : i < 1311
        · 
          by_cases h13 : i < 1306
          · 
            by_cases h14 : i < 1305
            · exact (by omega : 1304 = i) ▸ st_1304_ok
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1306; omega)
          · 
            by_cases h15 : i < 1307
            · exact (by omega : 1306 = i) ▸ st_1306_ok
            · 
              by_cases h16 : i < 1310
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1310; omega)
              · exact (by omega : 1310 = i) ▸ st_1310_ok
        · 
          by_cases h17 : i < 1313
          · 
            by_cases h18 : i < 1312
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1312; omega)
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1313; omega)
          · 
            by_cases h19 : i < 1314
            · exact (by omega : 1313 = i) ▸ st_1313_ok
            · 
              by_cases h20 : i < 1315
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1315; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1316; omega)
    · 
      by_cases h21 : i < 1326
      · 
        by_cases h22 : i < 1321
        · 
          by_cases h23 : i < 1318
          · 
            by_cases h24 : i < 1317
            · exact (by omega : 1316 = i) ▸ st_1316_ok
            · exact (by omega : 1317 = i) ▸ st_1317_ok
          · 
            by_cases h25 : i < 1319
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1319; omega)
            · 
              by_cases h26 : i < 1320
              · exact (by omega : 1319 = i) ▸ st_1319_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1321; omega)
        · 
          by_cases h27 : i < 1323
          · 
            by_cases h28 : i < 1322
            · exact (by omega : 1321 = i) ▸ st_1321_ok
            · exact (by omega : 1322 = i) ▸ st_1322_ok
          · 
            by_cases h29 : i < 1324
            · exact (by omega : 1323 = i) ▸ st_1323_ok
            · 
              by_cases h30 : i < 1325
              · exact (by omega : 1324 = i) ▸ st_1324_ok
              · exact (by omega : 1325 = i) ▸ st_1325_ok
      · 
        by_cases h31 : i < 1333
        · 
          by_cases h32 : i < 1328
          · 
            by_cases h33 : i < 1327
            · exact (by omega : 1326 = i) ▸ st_1326_ok
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1328; omega)
          · 
            by_cases h34 : i < 1329
            · exact (by omega : 1328 = i) ▸ st_1328_ok
            · 
              by_cases h35 : i < 1331
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1331; omega)
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1333; omega)
        · 
          by_cases h36 : i < 1335
          · 
            by_cases h37 : i < 1334
            · exact (by omega : 1333 = i) ▸ st_1333_ok
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1335; omega)
          · 
            by_cases h38 : i < 1336
            · exact (by omega : 1335 = i) ▸ st_1335_ok
            · 
              by_cases h39 : i < 1338
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1338; omega)
              · exact (by omega : 1338 = i) ▸ st_1338_ok
  · 
    by_cases h40 : i < 1367
    · 
      by_cases h41 : i < 1349
      · 
        by_cases h42 : i < 1344
        · 
          by_cases h43 : i < 1341
          · 
            by_cases h44 : i < 1340
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1340; omega)
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1341; omega)
          · 
            by_cases h45 : i < 1342
            · exact (by omega : 1341 = i) ▸ st_1341_ok
            · 
              by_cases h46 : i < 1343
              · exact (by omega : 1342 = i) ▸ st_1342_ok
              · exact (by omega : 1343 = i) ▸ st_1343_ok
        · 
          by_cases h47 : i < 1346
          · 
            by_cases h48 : i < 1345
            · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1345; omega)
            · exact (by omega : 1345 = i) ▸ st_1345_ok
          · 
            by_cases h49 : i < 1347
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1347; omega)
            · 
              by_cases h50 : i < 1348
              · exact (by omega : 1347 = i) ▸ st_1347_ok
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1349; omega)
      · 
        by_cases h51 : i < 1355
        · 
          by_cases h52 : i < 1351
          · 
            by_cases h53 : i < 1350
            · exact (by omega : 1349 = i) ▸ st_1349_ok
            · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1351; omega)
          · 
            by_cases h54 : i < 1352
            · exact (by omega : 1351 = i) ▸ st_1351_ok
            · 
              by_cases h55 : i < 1354
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1354; omega)
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1355; omega)
        · 
          by_cases h56 : i < 1359
          · 
            by_cases h57 : i < 1356
            · exact (by omega : 1355 = i) ▸ st_1355_ok
            · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1359; omega)
          · 
            by_cases h58 : i < 1363
            · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1363; omega)
            · 
              by_cases h59 : i < 1364
              · exact (by omega : 1363 = i) ▸ st_1363_ok
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1367; omega)
    · 
      by_cases h60 : i < 1379
      · 
        by_cases h61 : i < 1373
        · 
          by_cases h62 : i < 1370
          · 
            by_cases h63 : i < 1368
            · exact (by omega : 1367 = i) ▸ st_1367_ok
            · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1370; omega)
          · 
            by_cases h64 : i < 1371
            · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1371; omega)
            · 
              by_cases h65 : i < 1372
              · exact (by omega : 1371 = i) ▸ st_1371_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 1373; omega)
        · 
          by_cases h66 : i < 1375
          · 
            by_cases h67 : i < 1374
            · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 1374; omega)
            · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 1375; omega)
          · 
            by_cases h68 : i < 1376
            · exact (by omega : 1375 = i) ▸ st_1375_ok
            · 
              by_cases h69 : i < 1378
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 1378; omega)
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 1379; omega)
      · 
        by_cases h70 : i < 1387
        · 
          by_cases h71 : i < 1383
          · 
            by_cases h72 : i < 1380
            · exact (by omega : 1379 = i) ▸ st_1379_ok
            · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 1383; omega)
          · 
            by_cases h73 : i < 1384
            · exact (by omega : 1383 = i) ▸ st_1383_ok
            · 
              by_cases h74 : i < 1385
              · exact (by omega : 1384 = i) ▸ st_1384_ok
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 1387; omega)
        · 
          by_cases h75 : i < 1390
          · 
            by_cases h76 : i < 1388
            · exact (by omega : 1387 = i) ▸ st_1387_ok
            · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 1390; omega)
          · 
            by_cases h77 : i < 1391
            · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 1391; omega)
            · 
              by_cases h78 : i < 1392
              · exact (by omega : 1391 = i) ▸ st_1391_ok
              · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 1394; omega)

end SigmaS10P14

end XYXAvoid
