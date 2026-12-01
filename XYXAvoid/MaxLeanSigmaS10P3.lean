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
# Pure-Kernel `W_sigma` Verification Part 3 for `S10` (states 177..294)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P3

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

private def st_177 : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F] [F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def lst_177 : SState := ⟨st_177.frags, setBit4 st_177.lmask 2⟩
private def d0_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 7 d0_tl = true := rfl
private def d1 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_177 (A0.setP 0 6) d1 = true := rfl
private def d0_l6 : List DesubTree := d1 :: d0_tl
private theorem d0_l6_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 6 d0_l6 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (DR 0)
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_177 (A0.setP 0 5) d2 = true := rfl
private def d0_l5 : List DesubTree := d2 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 5 d0_l5 = true := checkDesubChildren_cons_of d2_ok d0_l6_ok
private def d3 : DesubTree := (DR 0)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl lst_177 (A0.setP 0 4) d3 = true := rfl
private def d0_l4 : List DesubTree := d3 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 4 d0_l4 = true := checkDesubChildren_cons_of d3_ok d0_l5_ok
private def d4 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0)])
private theorem d4_ok : checkDesubTree certSigmaS10Tbl lst_177 (A0.setP 0 3) d4 = true := rfl
private def d0_l3 : List DesubTree := d4 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 3 d0_l3 = true := checkDesubChildren_cons_of d4_ok d0_l4_ok
private def d5 : DesubTree := (DR 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl lst_177 (A0.setP 0 2) d5 = true := rfl
private def d0_l2 : List DesubTree := d5 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d5_ok d0_l3_ok
private def d6 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d6_ok : checkDesubTree certSigmaS10Tbl lst_177 (A0.setP 0 1) d6 = true := rfl
private def d0_l1 : List DesubTree := d6 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d6_ok d0_l2_ok
private def d7_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d7_tl_ok : checkDesubChildren certSigmaS10Tbl lst_177 (A0.setP 0 0) 0 T 4 d7_tl = true := rfl
private def d8 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d8_ok : checkDesubTree certSigmaS10Tbl lst_177 ((A0.setP 0 0).setS 0 3) d8 = true := rfl
private def d7_l3 : List DesubTree := d8 :: d7_tl
private theorem d7_l3_ok : checkDesubChildren certSigmaS10Tbl lst_177 (A0.setP 0 0) 0 T 3 d7_l3 = true := checkDesubChildren_cons_of d8_ok d7_tl_ok
private def d9 : DesubTree := (DG 1 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl lst_177 ((A0.setP 0 0).setS 0 2) d9 = true := rfl
private def d7_l2 : List DesubTree := d9 :: d7_l3
private theorem d7_l2_ok : checkDesubChildren certSigmaS10Tbl lst_177 (A0.setP 0 0) 0 T 2 d7_l2 = true := checkDesubChildren_cons_of d9_ok d7_l3_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl lst_177 ((A0.setP 0 0).setS 0 1) d10 = true := rfl
private def d7_l1 : List DesubTree := d10 :: d7_l2
private theorem d7_l1_ok : checkDesubChildren certSigmaS10Tbl lst_177 (A0.setP 0 0) 0 T 1 d7_l1 = true := checkDesubChildren_cons_of d10_ok d7_l2_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl lst_177 ((A0.setP 0 0).setS 0 0) d11 = true := rfl
private def d7_l0 : List DesubTree := d11 :: d7_l1
private theorem d7_l0_ok : checkDesubChildren certSigmaS10Tbl lst_177 (A0.setP 0 0) 0 T 0 d7_l0 = true := checkDesubChildren_cons_of d11_ok d7_l1_ok
private def d7 : DesubTree := BS 0 d7_l0
private theorem d7_ok : checkDesubTree certSigmaS10Tbl lst_177 (A0.setP 0 0) d7 = true := checkDesubTree_branchS_of rfl d7_l0_ok
private def d0_l0 : List DesubTree := d7 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_177 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d7_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_177 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private def h14 : HereWit := (DF 7)
private theorem h14_ok : checkHereWit certSigmaS10Tbl st_177 2 [F] h14 = true := rfl
private def t15 : ShortTree := (PR 7 0)
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F] t15 = true := rfl
private def h17_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] []),(SF [1] [] [T,F] [T,F])] 1)
private def d18_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 0 F 2 d18_tl = true := rfl
private def d19 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setP 0 1) d19 = true := rfl
private def d18_l1 : List DesubTree := d19 :: d18_tl
private theorem d18_l1_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 0 F 1 d18_l1 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d20 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setP 0 0) d20 = true := rfl
private def d18_l0 : List DesubTree := d20 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 0 F 0 d18_l0 = true := checkDesubChildren_cons_of d20_ok d18_l1_ok
private def d18 : DesubTree := BP 0 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl h17_st A0 d18 = true := checkDesubTree_branchP_of rfl d18_l0_ok
private def h17 : HereWit := HD d18
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F] h17 = true := checkHereWit_deadDesub_of (st' := h17_st) rfl d18_ok
private def h22 : HereWit := (DF 9)
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,F] h22 = true := rfl
private def h24 : HereWit := (DF 7)
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,F] h24 = true := rfl
private def t25 : ShortTree := PF
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,F] t25 = true := rfl
private def h27 : HereWit := (DF 7)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T,F] h27 = true := rfl
private def t28 : ShortTree := (PR 7 0)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,F,T,F] t28 = true := rfl
private def h30_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F])] 1)
private def d31_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d31_tl_ok : checkDesubChildren certSigmaS10Tbl h30_st A0 0 F 2 d31_tl = true := rfl
private def d32 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d32_ok : checkDesubTree certSigmaS10Tbl h30_st (A0.setP 0 1) d32 = true := rfl
private def d31_l1 : List DesubTree := d32 :: d31_tl
private theorem d31_l1_ok : checkDesubChildren certSigmaS10Tbl h30_st A0 0 F 1 d31_l1 = true := checkDesubChildren_cons_of d32_ok d31_tl_ok
private def d33 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d33_ok : checkDesubTree certSigmaS10Tbl h30_st (A0.setP 0 0) d33 = true := rfl
private def d31_l0 : List DesubTree := d33 :: d31_l1
private theorem d31_l0_ok : checkDesubChildren certSigmaS10Tbl h30_st A0 0 F 0 d31_l0 = true := checkDesubChildren_cons_of d33_ok d31_l1_ok
private def d31 : DesubTree := BP 0 d31_l0
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h30_st A0 d31 = true := checkDesubTree_branchP_of rfl d31_l0_ok
private def h30 : HereWit := HD d31
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F,F,T,F] h30 = true := checkHereWit_deadDesub_of (st' := h30_st) rfl d31_ok
private def h35 : HereWit := (DF 9)
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T,F,F,T,F] h35 = true := rfl
private def h37 : HereWit := (DF 7)
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,T,F,F,T,F] h37 = true := rfl
private def t38 : ShortTree := PF
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,T,F,F,T,F] t38 = true := rfl
private def h40 : HereWit := (DF 9)
private theorem h40_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T,T,F,F,T,F] h40 = true := rfl
private def t41 : ShortTree := (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 7))) PF)
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,F,T,T,F,F,T,F] t41 = true := rfl
private def h43 : HereWit := (DF 9)
private theorem h43_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F,F,T,T,F,F,T,F] h43 = true := rfl
private def h45 : HereWit := (DF 7)
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T,F,F,T,T,F,F,T,F] h45 = true := rfl
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T,F,F,T,T,F,F,T,F] t46 = true := rfl
private def h48_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F])] 1)
private def d49_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d49_tl_ok : checkDesubChildren certSigmaS10Tbl h48_st A0 0 F 2 d49_tl = true := rfl
private def d50 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d50_ok : checkDesubTree certSigmaS10Tbl h48_st (A0.setP 0 1) d50 = true := rfl
private def d49_l1 : List DesubTree := d50 :: d49_tl
private theorem d49_l1_ok : checkDesubChildren certSigmaS10Tbl h48_st A0 0 F 1 d49_l1 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d51_ok : checkDesubTree certSigmaS10Tbl h48_st (A0.setP 0 0) d51 = true := rfl
private def d49_l0 : List DesubTree := d51 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS10Tbl h48_st A0 0 F 0 d49_l0 = true := checkDesubChildren_cons_of d51_ok d49_l1_ok
private def d49 : DesubTree := BP 0 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS10Tbl h48_st A0 d49 = true := checkDesubTree_branchP_of rfl d49_l0_ok
private def h48 : HereWit := HD d49
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,T,T,F,F,T,T,F,F,T,F] h48 = true := checkHereWit_deadDesub_of (st' := h48_st) rfl d49_ok
private def t47 : ShortTree := SL h48
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T,F,F,T,T,F,F,T,F] t47 = true := checkShortTree_leaf_of rfl h48_ok
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T,F,F,T,T,F,F,T,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t52 : ShortTree := PF
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T,F,F,T,T,F,F,T,F] t52 = true := rfl
private def t42 : ShortTree := SN (some h43) t44 t52
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,F,T,T,F,F,T,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t52_ok
private def t39 : ShortTree := SN (some h40) t41 t42
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,T,F,F,T,F] t39 = true := checkShortTree_node_of h40_ok t41_ok t42_ok
private def t36 : ShortTree := SN (some h37) t38 t39
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T,F,F,T,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t39_ok
private def t53 : ShortTree := (PR 7 0)
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T,F,F,T,F] t53 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t53
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T,F,F,T,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t53_ok
private def t54 : ShortTree := PF
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T,F,F,T,F] t54 = true := rfl
private def t29 : ShortTree := SN (some h30) t34 t54
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,F,T,F] t29 = true := checkShortTree_node_of h30_ok t34_ok t54_ok
private def t26 : ShortTree := SN (some h27) t28 t29
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,F] t26 = true := checkShortTree_node_of h27_ok t28_ok t29_ok
private def t23 : ShortTree := SN (some h24) t25 t26
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t26_ok
private def t55 : ShortTree := PF
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,F] t55 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t55
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t55_ok
private def h57_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F]] [] []),(SF [1] [] [T,T,F] [T,T,F])] 1)
private def d58_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d58_tl_ok : checkDesubChildren certSigmaS10Tbl h57_st A0 0 F 2 d58_tl = true := rfl
private def d59 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d59_ok : checkDesubTree certSigmaS10Tbl h57_st (A0.setP 0 1) d59 = true := rfl
private def d58_l1 : List DesubTree := d59 :: d58_tl
private theorem d58_l1_ok : checkDesubChildren certSigmaS10Tbl h57_st A0 0 F 1 d58_l1 = true := checkDesubChildren_cons_of d59_ok d58_tl_ok
private def d60 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d60_ok : checkDesubTree certSigmaS10Tbl h57_st (A0.setP 0 0) d60 = true := rfl
private def d58_l0 : List DesubTree := d60 :: d58_l1
private theorem d58_l0_ok : checkDesubChildren certSigmaS10Tbl h57_st A0 0 F 0 d58_l0 = true := checkDesubChildren_cons_of d60_ok d58_l1_ok
private def d58 : DesubTree := BP 0 d58_l0
private theorem d58_ok : checkDesubTree certSigmaS10Tbl h57_st A0 d58 = true := checkDesubTree_branchP_of rfl d58_l0_ok
private def h57 : HereWit := HD d58
private theorem h57_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F] h57 = true := checkHereWit_deadDesub_of (st' := h57_st) rfl d58_ok
private def h62 : HereWit := (DF 9)
private theorem h62_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T,F] h62 = true := rfl
private def h64 : HereWit := (DF 7)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,T,F] h64 = true := rfl
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,T,F] t65 = true := rfl
private def h67_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F]] [] []),(SF [1] [] [T,F,F,T,T,F] [T,F,F,T,T,F])] 1)
private def d68_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d68_tl_ok : checkDesubChildren certSigmaS10Tbl h67_st A0 0 F 2 d68_tl = true := rfl
private def d69 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d69_ok : checkDesubTree certSigmaS10Tbl h67_st (A0.setP 0 1) d69 = true := rfl
private def d68_l1 : List DesubTree := d69 :: d68_tl
private theorem d68_l1_ok : checkDesubChildren certSigmaS10Tbl h67_st A0 0 F 1 d68_l1 = true := checkDesubChildren_cons_of d69_ok d68_tl_ok
private def d70 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d70_ok : checkDesubTree certSigmaS10Tbl h67_st (A0.setP 0 0) d70 = true := rfl
private def d68_l0 : List DesubTree := d70 :: d68_l1
private theorem d68_l0_ok : checkDesubChildren certSigmaS10Tbl h67_st A0 0 F 0 d68_l0 = true := checkDesubChildren_cons_of d70_ok d68_l1_ok
private def d68 : DesubTree := BP 0 d68_l0
private theorem d68_ok : checkDesubTree certSigmaS10Tbl h67_st A0 d68 = true := checkDesubTree_branchP_of rfl d68_l0_ok
private def h67 : HereWit := HD d68
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T,T,F] h67 = true := checkHereWit_deadDesub_of (st' := h67_st) rfl d68_ok
private def t71 : ShortTree := (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SL (DF 7)) PF) PF))) PF)
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,F,T,T,F] t71 = true := rfl
private def h73 : HereWit := (DF 9)
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F,F,T,T,F] h73 = true := rfl
private def h75 : HereWit := (DF 7)
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T,F,F,T,T,F] h75 = true := rfl
private def t76 : ShortTree := PF
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T,F,F,T,T,F] t76 = true := rfl
private def h78 : HereWit := (DF 9)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,T,T,F,F,T,T,F] h78 = true := rfl
private def h80 : HereWit := (DF 9)
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,F,T,T,F,F,T,T,F] h80 = true := rfl
private def h82 : HereWit := (DF 7)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,F,T,T,F,F,T,T,F] h82 = true := rfl
private def t83 : ShortTree := PF
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,F,T,T,F,F,T,T,F] t83 = true := rfl
private def h85_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F])] 1)
private def d86_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d86_tl_ok : checkDesubChildren certSigmaS10Tbl h85_st A0 0 F 2 d86_tl = true := rfl
private def d87 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d87_ok : checkDesubTree certSigmaS10Tbl h85_st (A0.setP 0 1) d87 = true := rfl
private def d86_l1 : List DesubTree := d87 :: d86_tl
private theorem d86_l1_ok : checkDesubChildren certSigmaS10Tbl h85_st A0 0 F 1 d86_l1 = true := checkDesubChildren_cons_of d87_ok d86_tl_ok
private def d88 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d88_ok : checkDesubTree certSigmaS10Tbl h85_st (A0.setP 0 0) d88 = true := rfl
private def d86_l0 : List DesubTree := d88 :: d86_l1
private theorem d86_l0_ok : checkDesubChildren certSigmaS10Tbl h85_st A0 0 F 0 d86_l0 = true := checkDesubChildren_cons_of d88_ok d86_l1_ok
private def d86 : DesubTree := BP 0 d86_l0
private theorem d86_ok : checkDesubTree certSigmaS10Tbl h85_st A0 d86 = true := checkDesubTree_branchP_of rfl d86_l0_ok
private def h85 : HereWit := HD d86
private theorem h85_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T,F,T,T,F,F,T,T,F] h85 = true := checkHereWit_deadDesub_of (st' := h85_st) rfl d86_ok
private def t84 : ShortTree := SL h85
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,F,T,T,F,F,T,T,F] t84 = true := checkShortTree_leaf_of rfl h85_ok
private def t81 : ShortTree := SN (some h82) t83 t84
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,F,T,T,F,F,T,T,F] t81 = true := checkShortTree_node_of h82_ok t83_ok t84_ok
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,F,T,T,F,F,T,T,F] t89 = true := rfl
private def t79 : ShortTree := SN (some h80) t81 t89
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,T,T,F,F,T,T,F] t79 = true := checkShortTree_node_of h80_ok t81_ok t89_ok
private def t90 : ShortTree := PF
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,T,T,F,F,T,T,F] t90 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t90
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T,F,F,T,T,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t90_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T,F,F,T,T,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T,F,F,T,T,F] t91 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t91
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,F,T,T,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t91_ok
private def t66 : ShortTree := SN (some h67) t71 t72
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,T,F] t66 = true := checkShortTree_node_of h67_ok t71_ok t72_ok
private def t63 : ShortTree := SN (some h64) t65 t66
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T,F] t63 = true := checkShortTree_node_of h64_ok t65_ok t66_ok
private def h93_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F]] [] []),(SF [1] [] [T,F,T,T,F] [T,F,T,T,F])] 1)
private def d94_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d94_tl_ok : checkDesubChildren certSigmaS10Tbl h93_st A0 0 F 2 d94_tl = true := rfl
private def d95 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d95_ok : checkDesubTree certSigmaS10Tbl h93_st (A0.setP 0 1) d95 = true := rfl
private def d94_l1 : List DesubTree := d95 :: d94_tl
private theorem d94_l1_ok : checkDesubChildren certSigmaS10Tbl h93_st A0 0 F 1 d94_l1 = true := checkDesubChildren_cons_of d95_ok d94_tl_ok
private def d96 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d96_ok : checkDesubTree certSigmaS10Tbl h93_st (A0.setP 0 0) d96 = true := rfl
private def d94_l0 : List DesubTree := d96 :: d94_l1
private theorem d94_l0_ok : checkDesubChildren certSigmaS10Tbl h93_st A0 0 F 0 d94_l0 = true := checkDesubChildren_cons_of d96_ok d94_l1_ok
private def d94 : DesubTree := BP 0 d94_l0
private theorem d94_ok : checkDesubTree certSigmaS10Tbl h93_st A0 d94 = true := checkDesubTree_branchP_of rfl d94_l0_ok
private def h93 : HereWit := HD d94
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,T,T,F] h93 = true := checkHereWit_deadDesub_of (st' := h93_st) rfl d94_ok
private def t97 : ShortTree := (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 9)))) PF) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 9)) PF)) PF))) PF)
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,T,T,F] t97 = true := rfl
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,T,T,F] t98 = true := rfl
private def t92 : ShortTree := SN (some h93) t97 t98
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T,F] t92 = true := checkShortTree_node_of h93_ok t97_ok t98_ok
private def t61 : ShortTree := SN (some h62) t63 t92
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T,F] t61 = true := checkShortTree_node_of h62_ok t63_ok t92_ok
private def t99 : ShortTree := PF
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T,F] t99 = true := rfl
private def t56 : ShortTree := SN (some h57) t61 t99
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F] t56 = true := checkShortTree_node_of h57_ok t61_ok t99_ok
private def t16 : ShortTree := SN (some h17) t21 t56
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F] t16 = true := checkShortTree_node_of h17_ok t21_ok t56_ok
private def t13 : ShortTree := SN (some h14) t15 t16
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F] t13 = true := checkShortTree_node_of h14_ok t15_ok t16_ok
private def h101 : HereWit := (HS (SW 731 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_177 2 [T] h101 = true := rfl
private def h103_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] []),(SF [1] [] [F,T] [F,T])] 1)
private def d104_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d104_tl_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 0 F 2 d104_tl = true := rfl
private def d105 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d105_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setP 0 1) d105 = true := rfl
private def d104_l1 : List DesubTree := d105 :: d104_tl
private theorem d104_l1_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 0 F 1 d104_l1 = true := checkDesubChildren_cons_of d105_ok d104_tl_ok
private def d106 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d106_ok : checkDesubTree certSigmaS10Tbl h103_st (A0.setP 0 0) d106 = true := rfl
private def d104_l0 : List DesubTree := d106 :: d104_l1
private theorem d104_l0_ok : checkDesubChildren certSigmaS10Tbl h103_st A0 0 F 0 d104_l0 = true := checkDesubChildren_cons_of d106_ok d104_l1_ok
private def d104 : DesubTree := BP 0 d104_l0
private theorem d104_ok : checkDesubTree certSigmaS10Tbl h103_st A0 d104 = true := checkDesubTree_branchP_of rfl d104_l0_ok
private def h103 : HereWit := HD d104
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T] h103 = true := checkHereWit_deadDesub_of (st' := h103_st) rfl d104_ok
private def h108 : HereWit := (DF 7)
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T] h108 = true := rfl
private def t109 : ShortTree := PF
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T] t109 = true := rfl
private def h111 : HereWit := (DF 9)
private theorem h111_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T] h111 = true := rfl
private def h113 : HereWit := (DF 9)
private theorem h113_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,F,F,T] h113 = true := rfl
private def h115 : HereWit := (DF 7)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,F,F,T] h115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,F,F,T] t116 = true := rfl
private def h118 : HereWit := (DF 7)
private theorem h118_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T,F,F,T] h118 = true := rfl
private def t119 : ShortTree := PF
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,F,T,F,F,T] t119 = true := rfl
private def h121 : HereWit := (DF 9)
private theorem h121_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F,F,T,F,F,T] h121 = true := rfl
private def h123 : HereWit := (DF 9)
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T,F,F,T,F,F,T] h123 = true := rfl
private def h125 : HereWit := (DF 7)
private theorem h125_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,T,F,F,T,F,F,T] h125 = true := rfl
private def t126 : ShortTree := PF
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,T,F,F,T,F,F,T] t126 = true := rfl
private def h128 : HereWit := (DF 9)
private theorem h128_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T,T,F,F,T,F,F,T] h128 = true := rfl
private def t129 : ShortTree := (SL (DF 9))
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,F,T,T,F,F,T,F,F,T] t129 = true := rfl
private def h131_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def d132_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS10Tbl h131_st A0 0 F 2 d132_tl = true := rfl
private def d133 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d133_ok : checkDesubTree certSigmaS10Tbl h131_st (A0.setP 0 1) d133 = true := rfl
private def d132_l1 : List DesubTree := d133 :: d132_tl
private theorem d132_l1_ok : checkDesubChildren certSigmaS10Tbl h131_st A0 0 F 1 d132_l1 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d134 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d134_ok : checkDesubTree certSigmaS10Tbl h131_st (A0.setP 0 0) d134 = true := rfl
private def d132_l0 : List DesubTree := d134 :: d132_l1
private theorem d132_l0_ok : checkDesubChildren certSigmaS10Tbl h131_st A0 0 F 0 d132_l0 = true := checkDesubChildren_cons_of d134_ok d132_l1_ok
private def d132 : DesubTree := BP 0 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS10Tbl h131_st A0 d132 = true := checkDesubTree_branchP_of rfl d132_l0_ok
private def h131 : HereWit := HD d132
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F,F,T,T,F,F,T,F,F,T] h131 = true := checkHereWit_deadDesub_of (st' := h131_st) rfl d132_ok
private def t130 : ShortTree := SL h131
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,F,T,T,F,F,T,F,F,T] t130 = true := checkShortTree_leaf_of rfl h131_ok
private def t127 : ShortTree := SN (some h128) t129 t130
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,T,F,F,T,F,F,T] t127 = true := checkShortTree_node_of h128_ok t129_ok t130_ok
private def t124 : ShortTree := SN (some h125) t126 t127
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T,F,F,T,F,F,T] t124 = true := checkShortTree_node_of h125_ok t126_ok t127_ok
private def t135 : ShortTree := PF
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T,F,F,T,F,F,T] t135 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t135
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T,F,F,T,F,F,T] t122 = true := checkShortTree_node_of h123_ok t124_ok t135_ok
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T,F,F,T,F,F,T] t136 = true := rfl
private def t120 : ShortTree := SN (some h121) t122 t136
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,F,T,F,F,T] t120 = true := checkShortTree_node_of h121_ok t122_ok t136_ok
private def t117 : ShortTree := SN (some h118) t119 t120
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,F,F,T] t117 = true := checkShortTree_node_of h118_ok t119_ok t120_ok
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,F,F,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,F,F,T] t137 = true := rfl
private def t112 : ShortTree := SN (some h113) t114 t137
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,F,T] t112 = true := checkShortTree_node_of h113_ok t114_ok t137_ok
private def h139_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T]] [] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F,T])] 1)
private def d140_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d140_tl_ok : checkDesubChildren certSigmaS10Tbl h139_st A0 0 F 2 d140_tl = true := rfl
private def d141 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d141_ok : checkDesubTree certSigmaS10Tbl h139_st (A0.setP 0 1) d141 = true := rfl
private def d140_l1 : List DesubTree := d141 :: d140_tl
private theorem d140_l1_ok : checkDesubChildren certSigmaS10Tbl h139_st A0 0 F 1 d140_l1 = true := checkDesubChildren_cons_of d141_ok d140_tl_ok
private def d142 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d142_ok : checkDesubTree certSigmaS10Tbl h139_st (A0.setP 0 0) d142 = true := rfl
private def d140_l0 : List DesubTree := d142 :: d140_l1
private theorem d140_l0_ok : checkDesubChildren certSigmaS10Tbl h139_st A0 0 F 0 d140_l0 = true := checkDesubChildren_cons_of d142_ok d140_l1_ok
private def d140 : DesubTree := BP 0 d140_l0
private theorem d140_ok : checkDesubTree certSigmaS10Tbl h139_st A0 d140 = true := checkDesubTree_branchP_of rfl d140_l0_ok
private def h139 : HereWit := HD d140
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F,F,T] h139 = true := checkHereWit_deadDesub_of (st' := h139_st) rfl d140_ok
private def h144_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T])] 1)
private def d145_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d145_tl_ok : checkDesubChildren certSigmaS10Tbl h144_st A0 0 F 2 d145_tl = true := rfl
private def d146 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d146_ok : checkDesubTree certSigmaS10Tbl h144_st (A0.setP 0 1) d146 = true := rfl
private def d145_l1 : List DesubTree := d146 :: d145_tl
private theorem d145_l1_ok : checkDesubChildren certSigmaS10Tbl h144_st A0 0 F 1 d145_l1 = true := checkDesubChildren_cons_of d146_ok d145_tl_ok
private def d147 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d147_ok : checkDesubTree certSigmaS10Tbl h144_st (A0.setP 0 0) d147 = true := rfl
private def d145_l0 : List DesubTree := d147 :: d145_l1
private theorem d145_l0_ok : checkDesubChildren certSigmaS10Tbl h144_st A0 0 F 0 d145_l0 = true := checkDesubChildren_cons_of d147_ok d145_l1_ok
private def d145 : DesubTree := BP 0 d145_l0
private theorem d145_ok : checkDesubTree certSigmaS10Tbl h144_st A0 d145 = true := checkDesubTree_branchP_of rfl d145_l0_ok
private def h144 : HereWit := HD d145
private theorem h144_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T,F,F,T] h144 = true := checkHereWit_deadDesub_of (st' := h144_st) rfl d145_ok
private def h149 : HereWit := (DF 7)
private theorem h149_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,T,F,F,T] h149 = true := rfl
private def t150 : ShortTree := PF
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,T,F,F,T] t150 = true := rfl
private def h152 : HereWit := (DF 9)
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,F,T,T,F,F,T] h152 = true := rfl
private def t153 : ShortTree := (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 9)))) PF)
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,F,T,T,F,F,T] t153 = true := rfl
private def h155 : HereWit := (DF 9)
private theorem h155_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T,F,F,T,T,F,F,T] h155 = true := rfl
private def h157 : HereWit := (DF 7)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T,F,F,T,T,F,F,T] h157 = true := rfl
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T,F,F,T,T,F,F,T] t158 = true := rfl
private def h160 : HereWit := (DF 9)
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,T,T,F,F,T,T,F,F,T] h160 = true := rfl
private def h162_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T])] 1)
private def d163_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d163_tl_ok : checkDesubChildren certSigmaS10Tbl h162_st A0 0 F 2 d163_tl = true := rfl
private def d164 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d164_ok : checkDesubTree certSigmaS10Tbl h162_st (A0.setP 0 1) d164 = true := rfl
private def d163_l1 : List DesubTree := d164 :: d163_tl
private theorem d163_l1_ok : checkDesubChildren certSigmaS10Tbl h162_st A0 0 F 1 d163_l1 = true := checkDesubChildren_cons_of d164_ok d163_tl_ok
private def d165 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d165_ok : checkDesubTree certSigmaS10Tbl h162_st (A0.setP 0 0) d165 = true := rfl
private def d163_l0 : List DesubTree := d165 :: d163_l1
private theorem d163_l0_ok : checkDesubChildren certSigmaS10Tbl h162_st A0 0 F 0 d163_l0 = true := checkDesubChildren_cons_of d165_ok d163_l1_ok
private def d163 : DesubTree := BP 0 d163_l0
private theorem d163_ok : checkDesubTree certSigmaS10Tbl h162_st A0 d163 = true := checkDesubTree_branchP_of rfl d163_l0_ok
private def h162 : HereWit := HD d163
private theorem h162_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,F,T,T,F,F,T,T,F,F,T] h162 = true := checkHereWit_deadDesub_of (st' := h162_st) rfl d163_ok
private def t161 : ShortTree := SL h162
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,T,T,F,F,T,T,F,F,T] t161 = true := checkShortTree_leaf_of rfl h162_ok
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,T,T,F,F,T,T,F,F,T] t166 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t166
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T,F,F,T,T,F,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t166_ok
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T,F,F,T,T,F,F,T] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t167 : ShortTree := PF
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T,F,F,T,T,F,F,T] t167 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t167
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,F,T,T,F,F,T] t154 = true := checkShortTree_node_of h155_ok t156_ok t167_ok
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,T,F,F,T] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T,F,F,T] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def t168 : ShortTree := (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SL (DF 7)) PF) (PR 7 0))) PF) PF)
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T,F,F,T] t168 = true := rfl
private def t143 : ShortTree := SN (some h144) t148 t168
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T,F,F,T] t143 = true := checkShortTree_node_of h144_ok t148_ok t168_ok
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T,F,F,T] t169 = true := rfl
private def t138 : ShortTree := SN (some h139) t143 t169
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,F,T] t138 = true := checkShortTree_node_of h139_ok t143_ok t169_ok
private def t110 : ShortTree := SN (some h111) t112 t138
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T] t110 = true := checkShortTree_node_of h111_ok t112_ok t138_ok
private def t107 : ShortTree := SN (some h108) t109 t110
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T] t107 = true := checkShortTree_node_of h108_ok t109_ok t110_ok
private def t170 : ShortTree := (PR 7 0)
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T] t170 = true := rfl
private def t102 : ShortTree := SN (some h103) t107 t170
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T] t102 = true := checkShortTree_node_of h103_ok t107_ok t170_ok
private def h172 : HereWit := (DF 9)
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,T] h172 = true := rfl
private def h174_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T]] [] []),(SF [1] [] [F,T,T] [F,T,T])] 1)
private def d175_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d175_tl_ok : checkDesubChildren certSigmaS10Tbl h174_st A0 0 F 2 d175_tl = true := rfl
private def d176 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d176_ok : checkDesubTree certSigmaS10Tbl h174_st (A0.setP 0 1) d176 = true := rfl
private def d175_l1 : List DesubTree := d176 :: d175_tl
private theorem d175_l1_ok : checkDesubChildren certSigmaS10Tbl h174_st A0 0 F 1 d175_l1 = true := checkDesubChildren_cons_of d176_ok d175_tl_ok
private def d177 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d177_ok : checkDesubTree certSigmaS10Tbl h174_st (A0.setP 0 0) d177 = true := rfl
private def d175_l0 : List DesubTree := d177 :: d175_l1
private theorem d175_l0_ok : checkDesubChildren certSigmaS10Tbl h174_st A0 0 F 0 d175_l0 = true := checkDesubChildren_cons_of d177_ok d175_l1_ok
private def d175 : DesubTree := BP 0 d175_l0
private theorem d175_ok : checkDesubTree certSigmaS10Tbl h174_st A0 d175 = true := checkDesubTree_branchP_of rfl d175_l0_ok
private def h174 : HereWit := HD d175
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,T] h174 = true := checkHereWit_deadDesub_of (st' := h174_st) rfl d175_ok
private def h179 : HereWit := (DF 7)
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,F,T,T] h179 = true := rfl
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,F,T,T] t180 = true := rfl
private def t181 : ShortTree := (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 9)) (SL (DF 9)))) PF) PF)) PF))
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,F,T,T] t181 = true := rfl
private def t178 : ShortTree := SN (some h179) t180 t181
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,T] t178 = true := checkShortTree_node_of h179_ok t180_ok t181_ok
private def h183 : HereWit := (DF 9)
private theorem h183_ok : checkHereWit certSigmaS10Tbl st_177 2 [T,F,T,T] h183 = true := rfl
private def h185_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T]] [] []),(SF [1] [] [F,T,F,T,T] [F,T,F,T,T])] 1)
private def d186_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d186_tl_ok : checkDesubChildren certSigmaS10Tbl h185_st A0 0 F 2 d186_tl = true := rfl
private def d187 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)])
private theorem d187_ok : checkDesubTree certSigmaS10Tbl h185_st (A0.setP 0 1) d187 = true := rfl
private def d186_l1 : List DesubTree := d187 :: d186_tl
private theorem d186_l1_ok : checkDesubChildren certSigmaS10Tbl h185_st A0 0 F 1 d186_l1 = true := checkDesubChildren_cons_of d187_ok d186_tl_ok
private def d188 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d188_ok : checkDesubTree certSigmaS10Tbl h185_st (A0.setP 0 0) d188 = true := rfl
private def d186_l0 : List DesubTree := d188 :: d186_l1
private theorem d186_l0_ok : checkDesubChildren certSigmaS10Tbl h185_st A0 0 F 0 d186_l0 = true := checkDesubChildren_cons_of d188_ok d186_l1_ok
private def d186 : DesubTree := BP 0 d186_l0
private theorem d186_ok : checkDesubTree certSigmaS10Tbl h185_st A0 d186 = true := checkDesubTree_branchP_of rfl d186_l0_ok
private def h185 : HereWit := HD d186
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_177 2 [F,T,F,T,T] h185 = true := checkHereWit_deadDesub_of (st' := h185_st) rfl d186_ok
private def t189 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 9)) PF))) PF) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SL (DF 7)) PF) PF)) PF)))
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,F,T,F,T,T] t189 = true := rfl
private def t190 : ShortTree := PF
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,F,T,T] t190 = true := rfl
private def t184 : ShortTree := SN (some h185) t189 t190
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,F,T,T] t184 = true := checkShortTree_node_of h185_ok t189_ok t190_ok
private def t191 : ShortTree := PF
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,F,T,T] t191 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t191
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,F,T,T] t182 = true := checkShortTree_node_of h183_ok t184_ok t191_ok
private def t173 : ShortTree := SN (some h174) t178 t182
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_177 2 F [F,T,T] t173 = true := checkShortTree_node_of h174_ok t178_ok t182_ok
private def t192 : ShortTree := PF
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T,T] t192 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t192
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T,T] t171 = true := checkShortTree_node_of h172_ok t173_ok t192_ok
private def t100 : ShortTree := SN (some h101) t102 t171
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_177 2 F [T] t100 = true := checkShortTree_node_of h101_ok t102_ok t171_ok
private def t12 : ShortTree := SN none t13 t100
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_177 2 F [] t12 = true := checkShortTree_node_of rfl t13_ok t100_ok
private theorem st_177_ok : ∃ st mv, certSigmaS10Tbl.get 177 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_177) (mv := MF 2 F (LD d0) t12) rfl (checkSigmaMove_freeze_of rfl d0_ok t12_ok)

private def st_178 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T,F] [T,F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] [])] 0)
private def t194 : ShortTree := (SN (some (DF 4)) (PR 4 0) (PR 5 0))
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_178 1 F [F] t194 = true := rfl
private def h196 : HereWit := (DF 7)
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_178 1 [T] h196 = true := rfl
private def h198 : HereWit := (HS (SW 523 0 0 0 0 [0,4,1,2,3]))
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_178 1 [F,T] h198 = true := rfl
private def h200 : HereWit := (DF 4)
private theorem h200_ok : checkHereWit certSigmaS10Tbl st_178 1 [F,F,T] h200 = true := rfl
private def t201 : ShortTree := PF
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_178 1 F [F,F,F,T] t201 = true := rfl
private def h203 : HereWit := (DF 5)
private theorem h203_ok : checkHereWit certSigmaS10Tbl st_178 1 [T,F,F,T] h203 = true := rfl
private def t204 : ShortTree := (SN (some (HS (SW 524 0 0 0 0 [0,4,1,2,3]))) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_178 1 F [F,T,F,F,T] t204 = true := rfl
private def t205 : ShortTree := (SN (some (DF 7)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 7)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_178 1 F [T,T,F,F,T] t205 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_178 1 F [T,F,F,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_178 1 F [F,F,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t206 : ShortTree := (PR 4 0)
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_178 1 F [T,F,T] t206 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t206
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_178 1 F [F,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t206_ok
private def t207 : ShortTree := (PR 5 0)
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_178 1 F [T,T] t207 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t207
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_178 1 F [T] t195 = true := checkShortTree_node_of h196_ok t197_ok t207_ok
private def t193 : ShortTree := SN none t194 t195
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_178 1 F [] t193 = true := checkShortTree_node_of rfl t194_ok t195_ok
private theorem st_178_ok : ∃ st mv, certSigmaS10Tbl.get 178 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_178) (mv := MF 1 F (LS (SW 522 1 0 0 0 [4,5,7,6,0,1,3,2])) t193) rfl (checkSigmaMove_freeze_of rfl rfl t193_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) PF) (PR 1 0))) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 179 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 181 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 183 sl2 = true := rfl

private def st_185 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T] [T]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t209 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 7)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 5 0) (PL 4 0)) (PL 4 0))) PF) PF)))
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_185 1 T [F] t209 = true := rfl
private def h211 : HereWit := (DF 5)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_185 1 [T] h211 = true := rfl
private def h213 : HereWit := (DF 5)
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_185 1 [T,F] h213 = true := rfl
private def h215 : HereWit := (DF 4)
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_185 1 [T,F,F] h215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,F,F,F] t216 = true := rfl
private def h218 : HereWit := (DF 7)
private theorem h218_ok : checkHereWit certSigmaS10Tbl st_185 1 [T,F,F,T] h218 = true := rfl
private def t219 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 7)) (PL 5 0) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF)))
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,F,F,T,F] t219 = true := rfl
private def t220 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 7)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,F,F,T,T] t220 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,F,F,T] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,F,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t221 : ShortTree := (PL 5 0)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,F,T] t221 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t221
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t221_ok
private def t222 : ShortTree := (PL 5 0)
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T,T] t222 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t222
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_185 1 T [T] t210 = true := checkShortTree_node_of h211_ok t212_ok t222_ok
private def t208 : ShortTree := SN none t209 t210
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_185 1 T [] t208 = true := checkShortTree_node_of rfl t209_ok t210_ok
private theorem st_185_ok : ∃ st mv, certSigmaS10Tbl.get 185 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_185) (mv := MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DR 5),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 5),(DR 5),(DR 4)]),(DL 4),(DL 5),(DL 5),(DL 5)])) t208) rfl (checkSigmaMove_freeze_of rfl rfl t208_ok)

private def st_186 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] [])] 0)
private def t224 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (HS (SW 526 1 0 0 0 [1,0,0,4,3]))) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_186 0 T [F] t224 = true := rfl
private def h226 : HereWit := (DF 1)
private theorem h226_ok : checkHereWit certSigmaS10Tbl st_186 0 [T] h226 = true := rfl
private def h228 : HereWit := (HS (SW 527 1 0 0 0 [1,2,0,4,3]))
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_186 0 [T,F] h228 = true := rfl
private def h230 : HereWit := (DF 0)
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_186 0 [T,F,F] h230 = true := rfl
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,F,F,F] t231 = true := rfl
private def h233 : HereWit := (DF 2)
private theorem h233_ok : checkHereWit certSigmaS10Tbl st_186 0 [T,F,F,T] h233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SL (HS (SW 528 1 0 0 0 [1,2,0,4,3]))) PF))) PF) PF)))
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,F,F,T,F] t234 = true := rfl
private def t235 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 529 1 0 0 0 [1,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,F,F,T,T] t235 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,F,F,T] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,F,F] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t236 : ShortTree := (PL 1 0)
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,F,T] t236 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t236
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,F] t227 = true := checkShortTree_node_of h228_ok t229_ok t236_ok
private def t237 : ShortTree := (PL 1 0)
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T,T] t237 = true := rfl
private def t225 : ShortTree := SN (some h226) t227 t237
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_186 0 T [T] t225 = true := checkShortTree_node_of h226_ok t227_ok t237_ok
private def t223 : ShortTree := SN none t224 t225
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_186 0 T [] t223 = true := checkShortTree_node_of rfl t224_ok t225_ok
private theorem st_186_ok : ∃ st mv, certSigmaS10Tbl.get 186 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_186) (mv := MF 0 T (LS (SW 525 0 1 0 0 [0,1,2,3,4,5,6,7])) t223) rfl (checkSigmaMove_freeze_of rfl rfl t223_ok)

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 187 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 188 sl4 = true := rfl

private def st_189 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] [])] 0)
private def t238 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_189 0 T [] t238 = true := rfl
private theorem st_189_ok : ∃ st mv, certSigmaS10Tbl.get 189 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_189) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) t238) rfl (checkSigmaMove_freeze_of rfl rfl t238_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 190 sl5 = true := rfl

private def st_193 : SState := (SS [(SF [0] [] [F,F] [F,F]),(SF [0,0] [[F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F] [F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F] [F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F]] [] [])] 1)
private def lst_193 : SState := ⟨st_193.frags, setBit4 st_193.lmask 2⟩
private def d239_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl lst_193 A0 0 F 1 d239_tl = true := rfl
private def d240 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d240_ok : checkDesubTree certSigmaS10Tbl lst_193 (A0.setP 0 0) d240 = true := rfl
private def d239_l0 : List DesubTree := d240 :: d239_tl
private theorem d239_l0_ok : checkDesubChildren certSigmaS10Tbl lst_193 A0 0 F 0 d239_l0 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d239 : DesubTree := BP 0 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS10Tbl lst_193 A0 d239 = true := checkDesubTree_branchP_of rfl d239_l0_ok
private def t242 : ShortTree := (PR 7 0)
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F] t242 = true := rfl
private def h244 : HereWit := (HS (SW 733 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_193 2 [T] h244 = true := rfl
private def h246 : HereWit := (DF 7)
private theorem h246_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,T] h246 = true := rfl
private def h248 : HereWit := (DF 7)
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,F,T] h248 = true := rfl
private def t249 : ShortTree := PF
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,F,T] t249 = true := rfl
private def h251 : HereWit := (DF 7)
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,F,F,T] h251 = true := rfl
private def t252 : ShortTree := (PR 7 0)
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,F,F,T] t252 = true := rfl
private def h254 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h254_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,T,F,F,T] h254 = true := rfl
private def h256 : HereWit := (DF 7)
private theorem h256_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,T,T,F,F,T] h256 = true := rfl
private def h258 : HereWit := (DF 7)
private theorem h258_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,F,T,T,F,F,T] h258 = true := rfl
private def t259 : ShortTree := PF
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,F,T,T,F,F,T] t259 = true := rfl
private def h261 : HereWit := (DF 9)
private theorem h261_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,F,F,T,T,F,F,T] h261 = true := rfl
private def t262 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 9)))) PF)
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,F,F,T,T,F,F,T] t262 = true := rfl
private def t263 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 7)) PF)) PF)
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,F,F,T,T,F,F,T] t263 = true := rfl
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,F,T,T,F,F,T] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,T,T,F,F,T] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t264 : ShortTree := (PR 7 0)
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,T,T,F,F,T] t264 = true := rfl
private def t255 : ShortTree := SN (some h256) t257 t264
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,T,F,F,T] t255 = true := checkShortTree_node_of h256_ok t257_ok t264_ok
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,T,F,F,T] t265 = true := rfl
private def t253 : ShortTree := SN (some h254) t255 t265
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,F,F,T] t253 = true := checkShortTree_node_of h254_ok t255_ok t265_ok
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,T] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t266 : ShortTree := (PR 7 0)
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,T] t266 = true := rfl
private def t245 : ShortTree := SN (some h246) t247 t266
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T] t245 = true := checkShortTree_node_of h246_ok t247_ok t266_ok
private def h268 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h268_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,T] h268 = true := rfl
private def h270 : HereWit := (DF 7)
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,T,T] h270 = true := rfl
private def h272 : HereWit := (DF 7)
private theorem h272_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,F,T,T] h272 = true := rfl
private def t273 : ShortTree := PF
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,F,T,T] t273 = true := rfl
private def h275 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,F,F,T,T] h275 = true := rfl
private def t276 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,F,F,T,T] t276 = true := rfl
private def h278 : HereWit := (DF 7)
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,T,F,F,T,T] h278 = true := rfl
private def h280 : HereWit := (DF 7)
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,T,T,F,F,T,T] h280 = true := rfl
private def t281 : ShortTree := PF
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,T,T,F,F,T,T] t281 = true := rfl
private def h283 : HereWit := (DF 9)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,F,T,T,F,F,T,T] h283 = true := rfl
private def h285 : HereWit := (DF 7)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_193 2 [F,T,F,T,T,F,F,T,T] h285 = true := rfl
private def t286 : ShortTree := (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 7)) (SL (DF 7))))
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,T,F,T,T,F,F,T,T] t286 = true := rfl
private def t287 : ShortTree := PF
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,T,F,T,T,F,F,T,T] t287 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t287
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,F,T,T,F,F,T,T] t284 = true := checkShortTree_node_of h285_ok t286_ok t287_ok
private def t288 : ShortTree := PF
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,F,T,T,F,F,T,T] t288 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t288
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,T,T,F,F,T,T] t282 = true := checkShortTree_node_of h283_ok t284_ok t288_ok
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,T,F,F,T,T] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t289 : ShortTree := PF
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,T,F,F,T,T] t289 = true := rfl
private def t277 : ShortTree := SN (some h278) t279 t289
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,F,F,T,T] t277 = true := checkShortTree_node_of h278_ok t279_ok t289_ok
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,F,T,T] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def t271 : ShortTree := SN (some h272) t273 t274
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,F,T,T] t271 = true := checkShortTree_node_of h272_ok t273_ok t274_ok
private def h291 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_193 2 [T,F,T,T] h291 = true := rfl
private def t292 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 7)) PF))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF))) PF)
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,F,T,T] t292 = true := rfl
private def t293 : ShortTree := PF
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,F,T,T] t293 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t293
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,F,T,T] t290 = true := checkShortTree_node_of h291_ok t292_ok t293_ok
private def t269 : ShortTree := SN (some h270) t271 t290
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_193 2 F [F,T,T] t269 = true := checkShortTree_node_of h270_ok t271_ok t290_ok
private def t294 : ShortTree := PF
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T,T] t294 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t294
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T,T] t267 = true := checkShortTree_node_of h268_ok t269_ok t294_ok
private def t243 : ShortTree := SN (some h244) t245 t267
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_193 2 F [T] t243 = true := checkShortTree_node_of h244_ok t245_ok t267_ok
private def t241 : ShortTree := SN none t242 t243
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_193 2 F [] t241 = true := checkShortTree_node_of rfl t242_ok t243_ok
private theorem st_193_ok : ∃ st mv, certSigmaS10Tbl.get 193 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_193) (mv := MF 2 F (LD d239) t241) rfl (checkSigmaMove_freeze_of rfl d239_ok t241_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 194 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 196 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 199 sl8 = true := rfl

private def st_201 : SState := (SS [(SF [0] [] [F,F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T] [F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T]] [] [])] 1)
private def lst_201 : SState := ⟨st_201.frags, setBit4 st_201.lmask 2⟩
private def d295_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(BP 2 [(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]
private theorem d295_tl_ok : checkDesubChildren certSigmaS10Tbl lst_201 A0 0 F 1 d295_tl = true := rfl
private def d296 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d296_ok : checkDesubTree certSigmaS10Tbl lst_201 (A0.setP 0 0) d296 = true := rfl
private def d295_l0 : List DesubTree := d296 :: d295_tl
private theorem d295_l0_ok : checkDesubChildren certSigmaS10Tbl lst_201 A0 0 F 0 d295_l0 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d295 : DesubTree := BP 0 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS10Tbl lst_201 A0 d295 = true := checkDesubTree_branchP_of rfl d295_l0_ok
private def t298 : ShortTree := (PR 7 0)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F] t298 = true := rfl
private def h300 : HereWit := (HS (SW 1294 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_201 2 [T] h300 = true := rfl
private def h302 : HereWit := (DF 7)
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,T] h302 = true := rfl
private def h304 : HereWit := (DF 7)
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,F,T] h304 = true := rfl
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,F,T] t305 = true := rfl
private def h307 : HereWit := (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h307_ok : checkHereWit certSigmaS10Tbl st_201 2 [T,F,F,T] h307 = true := rfl
private def t308 : ShortTree := (PR 7 0)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T,F,F,T] t308 = true := rfl
private def h310 : HereWit := (DF 7)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_201 2 [T,T,F,F,T] h310 = true := rfl
private def h312 : HereWit := (DF 7)
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,T,T,F,F,T] h312 = true := rfl
private def h314 : HereWit := (DF 9)
private theorem h314_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,F,T,T,F,F,T] h314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,F,T,T,F,F,T] t315 = true := rfl
private def h317 : HereWit := (DF 7)
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_201 2 [T,F,F,T,T,F,F,T] h317 = true := rfl
private def t318 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) PF)
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T,F,F,T,T,F,F,T] t318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF)
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T,F,F,T,T,F,F,T] t319 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,F,T,T,F,F,T] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,T,T,F,F,T] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t320 : ShortTree := (PR 7 0)
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,T,T,F,F,T] t320 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t320
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T,T,F,F,T] t311 = true := checkShortTree_node_of h312_ok t313_ok t320_ok
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T,T,F,F,T] t321 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t321
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T,F,F,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t321_ok
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,F,T] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t303 : ShortTree := SN (some h304) t305 t306
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,T] t303 = true := checkShortTree_node_of h304_ok t305_ok t306_ok
private def t322 : ShortTree := (PR 7 0)
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,T] t322 = true := rfl
private def t301 : ShortTree := SN (some h302) t303 t322
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t322_ok
private def h324 : HereWit := (DF 7)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_201 2 [T,T] h324 = true := rfl
private def h326 : HereWit := (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h326_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,T,T] h326 = true := rfl
private def h328 : HereWit := (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h328_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,F,T,T] h328 = true := rfl
private def t329 : ShortTree := PF
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,F,T,T] t329 = true := rfl
private def h331 : HereWit := (DF 7)
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_201 2 [T,F,F,T,T] h331 = true := rfl
private def t332 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T,F,F,T,T] t332 = true := rfl
private def h334 : HereWit := (DF 7)
private theorem h334_ok : checkHereWit certSigmaS10Tbl st_201 2 [T,T,F,F,T,T] h334 = true := rfl
private def h336 : HereWit := (DF 9)
private theorem h336_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,T,T,F,F,T,T] h336 = true := rfl
private def t337 : ShortTree := PF
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,T,T,F,F,T,T] t337 = true := rfl
private def h339 : HereWit := (DF 7)
private theorem h339_ok : checkHereWit certSigmaS10Tbl st_201 2 [T,F,T,T,F,F,T,T] h339 = true := rfl
private def h341 : HereWit := (DF 7)
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_201 2 [F,T,F,T,T,F,F,T,T] h341 = true := rfl
private def t342 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7))))
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,T,F,T,T,F,F,T,T] t342 = true := rfl
private def t343 : ShortTree := PF
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,T,F,T,T,F,F,T,T] t343 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t343
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T,F,T,T,F,F,T,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t343_ok
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T,F,T,T,F,F,T,T] t344 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t344
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,T,T,F,F,T,T] t338 = true := checkShortTree_node_of h339_ok t340_ok t344_ok
private def t335 : ShortTree := SN (some h336) t337 t338
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T,T,F,F,T,T] t335 = true := checkShortTree_node_of h336_ok t337_ok t338_ok
private def t345 : ShortTree := PF
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T,T,F,F,T,T] t345 = true := rfl
private def t333 : ShortTree := SN (some h334) t335 t345
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T,F,F,T,T] t333 = true := checkShortTree_node_of h334_ok t335_ok t345_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,F,T,T] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t327 : ShortTree := SN (some h328) t329 t330
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,F,T,T] t327 = true := checkShortTree_node_of h328_ok t329_ok t330_ok
private def t346 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) PF) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF)) PF))) PF) PF)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,F,T,T] t346 = true := rfl
private def t325 : ShortTree := SN (some h326) t327 t346
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_201 2 F [F,T,T] t325 = true := checkShortTree_node_of h326_ok t327_ok t346_ok
private def t347 : ShortTree := PF
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T,T] t347 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t347
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T,T] t323 = true := checkShortTree_node_of h324_ok t325_ok t347_ok
private def t299 : ShortTree := SN (some h300) t301 t323
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_201 2 F [T] t299 = true := checkShortTree_node_of h300_ok t301_ok t323_ok
private def t297 : ShortTree := SN none t298 t299
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_201 2 F [] t297 = true := checkShortTree_node_of rfl t298_ok t299_ok
private theorem st_201_ok : ∃ st mv, certSigmaS10Tbl.get 201 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_201) (mv := MF 2 F (LD d295) t297) rfl (checkSigmaMove_freeze_of rfl d295_ok t297_ok)

private def sl9 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 5),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4),(DR 4)])) (SN none (PR 4 0) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 7)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 5 0) (PR 4 0)) PF))) (PR 4 0)) (PR 5 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 202 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 203 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 204 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 205 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 207 sl13 = true := rfl

private def st_208 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F] [F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F] [F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F]] [] [])] 1)
private def lst_208 : SState := ⟨st_208.frags, setBit4 st_208.lmask 2⟩
private def d348_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]
private theorem d348_tl_ok : checkDesubChildren certSigmaS10Tbl lst_208 A0 0 F 1 d348_tl = true := rfl
private def d349 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)])
private theorem d349_ok : checkDesubTree certSigmaS10Tbl lst_208 (A0.setP 0 0) d349 = true := rfl
private def d348_l0 : List DesubTree := d349 :: d348_tl
private theorem d348_l0_ok : checkDesubChildren certSigmaS10Tbl lst_208 A0 0 F 0 d348_l0 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d348 : DesubTree := BP 0 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS10Tbl lst_208 A0 d348 = true := checkDesubTree_branchP_of rfl d348_l0_ok
private def t351 : ShortTree := (PR 7 0)
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F] t351 = true := rfl
private def h353 : HereWit := (DF 7)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_208 2 [T] h353 = true := rfl
private def h355 : HereWit := (DF 7)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,T] h355 = true := rfl
private def h357 : HereWit := (DF 7)
private theorem h357_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,F,T] h357 = true := rfl
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,F,T] t358 = true := rfl
private def h360 : HereWit := (DF 7)
private theorem h360_ok : checkHereWit certSigmaS10Tbl st_208 2 [T,F,F,T] h360 = true := rfl
private def t361 : ShortTree := (PR 7 0)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T,F,F,T] t361 = true := rfl
private def h363 : HereWit := (DF 7)
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_208 2 [T,T,F,F,T] h363 = true := rfl
private def h365 : HereWit := (DF 9)
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,T,T,F,F,T] h365 = true := rfl
private def h367 : HereWit := (DF 7)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,F,T,T,F,F,T] h367 = true := rfl
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,F,T,T,F,F,T] t368 = true := rfl
private def h370 : HereWit := (DF 7)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_208 2 [T,F,F,T,T,F,F,T] h370 = true := rfl
private def t371 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T,F,F,T,T,F,F,T] t371 = true := rfl
private def t372 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T,F,F,T,T,F,F,T] t372 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,F,T,T,F,F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,T,T,F,F,T] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t373 : ShortTree := (PR 7 0)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,T,T,F,F,T] t373 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t373
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T,T,F,F,T] t364 = true := checkShortTree_node_of h365_ok t366_ok t373_ok
private def t374 : ShortTree := PF
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T,T,F,F,T] t374 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t374
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T,F,F,T] t362 = true := checkShortTree_node_of h363_ok t364_ok t374_ok
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,F,T] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t356 : ShortTree := SN (some h357) t358 t359
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,T] t356 = true := checkShortTree_node_of h357_ok t358_ok t359_ok
private def t375 : ShortTree := (PR 7 0)
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,T] t375 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t375
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T] t354 = true := checkShortTree_node_of h355_ok t356_ok t375_ok
private def h377 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_208 2 [T,T] h377 = true := rfl
private def h379 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,T,T] h379 = true := rfl
private def h381 : HereWit := (DF 7)
private theorem h381_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,F,T,T] h381 = true := rfl
private def t382 : ShortTree := PF
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,F,T,T] t382 = true := rfl
private def h384 : HereWit := (DF 7)
private theorem h384_ok : checkHereWit certSigmaS10Tbl st_208 2 [T,F,F,T,T] h384 = true := rfl
private def t385 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T,F,F,T,T] t385 = true := rfl
private def h387 : HereWit := (DF 9)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_208 2 [T,T,F,F,T,T] h387 = true := rfl
private def h389 : HereWit := (DF 7)
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,T,T,F,F,T,T] h389 = true := rfl
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,T,T,F,F,T,T] t390 = true := rfl
private def h392 : HereWit := (DF 7)
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_208 2 [T,F,T,T,F,F,T,T] h392 = true := rfl
private def h394 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h394_ok : checkHereWit certSigmaS10Tbl st_208 2 [F,T,F,T,T,F,F,T,T] h394 = true := rfl
private def t395 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 9))))
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,T,F,T,T,F,F,T,T] t395 = true := rfl
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,T,F,T,T,F,F,T,T] t396 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T,F,T,T,F,F,T,T] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t397 : ShortTree := PF
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T,F,T,T,F,F,T,T] t397 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t397
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,T,T,F,F,T,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t397_ok
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T,T,F,F,T,T] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t398 : ShortTree := PF
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T,T,F,F,T,T] t398 = true := rfl
private def t386 : ShortTree := SN (some h387) t388 t398
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T,F,F,T,T] t386 = true := checkShortTree_node_of h387_ok t388_ok t398_ok
private def t383 : ShortTree := SN (some h384) t385 t386
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,F,T,T] t383 = true := checkShortTree_node_of h384_ok t385_ok t386_ok
private def t380 : ShortTree := SN (some h381) t382 t383
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,F,T,T] t380 = true := checkShortTree_node_of h381_ok t382_ok t383_ok
private def t399 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 9)) PF))) PF) (PR 7 0))) PF) PF)
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,F,T,T] t399 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t399
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_208 2 F [F,T,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t399_ok
private def t400 : ShortTree := PF
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T,T] t400 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t400
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t400_ok
private def t352 : ShortTree := SN (some h353) t354 t376
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_208 2 F [T] t352 = true := checkShortTree_node_of h353_ok t354_ok t376_ok
private def t350 : ShortTree := SN none t351 t352
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_208 2 F [] t350 = true := checkShortTree_node_of rfl t351_ok t352_ok
private theorem st_208_ok : ∃ st mv, certSigmaS10Tbl.get 208 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_208) (mv := MF 2 F (LD d348) t350) rfl (checkSigmaMove_freeze_of rfl d348_ok t350_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 209 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 212 sl15 = true := rfl

private def st_213 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F]] [] [])] 1)
private def t402 : ShortTree := (PR 4 0)
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_213 1 F [F] t402 = true := rfl
private def h404 : HereWit := (DF 4)
private theorem h404_ok : checkHereWit certSigmaS10Tbl st_213 1 [T] h404 = true := rfl
private def t405 : ShortTree := (PR 4 0)
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_213 1 F [F,T] t405 = true := rfl
private def h407 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_213 1 [T,T] h407 = true := rfl
private def h409 : HereWit := (DF 4)
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_213 1 [F,T,T] h409 = true := rfl
private def h411 : HereWit := (DF 4)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_213 1 [F,F,T,T] h411 = true := rfl
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_213 1 F [F,F,F,T,T] t412 = true := rfl
private def h414 : HereWit := (DF 4)
private theorem h414_ok : checkHereWit certSigmaS10Tbl st_213 1 [T,F,F,T,T] h414 = true := rfl
private def t415 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_213 1 F [F,T,F,F,T,T] t415 = true := rfl
private def t416 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_213 1 F [T,T,F,F,T,T] t416 = true := rfl
private def t413 : ShortTree := SN (some h414) t415 t416
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_213 1 F [T,F,F,T,T] t413 = true := checkShortTree_node_of h414_ok t415_ok t416_ok
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_213 1 F [F,F,T,T] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def t417 : ShortTree := (PR 4 0)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_213 1 F [T,F,T,T] t417 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t417
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_213 1 F [F,T,T] t408 = true := checkShortTree_node_of h409_ok t410_ok t417_ok
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_213 1 F [T,T,T] t418 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t418
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_213 1 F [T,T] t406 = true := checkShortTree_node_of h407_ok t408_ok t418_ok
private def t403 : ShortTree := SN (some h404) t405 t406
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_213 1 F [T] t403 = true := checkShortTree_node_of h404_ok t405_ok t406_ok
private def t401 : ShortTree := SN none t402 t403
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_213 1 F [] t401 = true := checkShortTree_node_of rfl t402_ok t403_ok
private theorem st_213_ok : ∃ st mv, certSigmaS10Tbl.get 213 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_213) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t401) rfl (checkSigmaMove_freeze_of rfl rfl t401_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 214 sl16 = true := rfl

private def st_216 : SState := (SS [(SF [0] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T]] [] [])] 1)
private def t420 : ShortTree := (PR 4 0)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_216 1 F [F] t420 = true := rfl
private def h422 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_216 1 [T] h422 = true := rfl
private def t423 : ShortTree := (PR 4 0)
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_216 1 F [F,T] t423 = true := rfl
private def h425 : HereWit := (DF 4)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_216 1 [T,T] h425 = true := rfl
private def h427 : HereWit := (DF 4)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_216 1 [F,T,T] h427 = true := rfl
private def h429 : HereWit := (DF 4)
private theorem h429_ok : checkHereWit certSigmaS10Tbl st_216 1 [F,F,T,T] h429 = true := rfl
private def t430 : ShortTree := PF
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_216 1 F [F,F,F,T,T] t430 = true := rfl
private def h432 : HereWit := (DF 4)
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_216 1 [T,F,F,T,T] h432 = true := rfl
private def t433 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_216 1 F [F,T,F,F,T,T] t433 = true := rfl
private def t434 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_216 1 F [T,T,F,F,T,T] t434 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t434
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_216 1 F [T,F,F,T,T] t431 = true := checkShortTree_node_of h432_ok t433_ok t434_ok
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_216 1 F [F,F,T,T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t435 : ShortTree := (PR 4 0)
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_216 1 F [T,F,T,T] t435 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t435
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_216 1 F [F,T,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t435_ok
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_216 1 F [T,T,T] t436 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t436
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_216 1 F [T,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t436_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_216 1 F [T] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t419 : ShortTree := SN none t420 t421
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_216 1 F [] t419 = true := checkShortTree_node_of rfl t420_ok t421_ok
private theorem st_216_ok : ∃ st mv, certSigmaS10Tbl.get 216 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_216) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t419) rfl (checkSigmaMove_freeze_of rfl rfl t419_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (PR 0 0) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 217 sl17 = true := rfl

private def st_219 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,F]] [] [])] 1)
private def t438 : ShortTree := (PL 4 0)
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_219 1 T [F] t438 = true := rfl
private def h440 : HereWit := (DF 4)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_219 1 [T] h440 = true := rfl
private def t441 : ShortTree := (PL 4 0)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,F] t441 = true := rfl
private def h443 : HereWit := (DF 4)
private theorem h443_ok : checkHereWit certSigmaS10Tbl st_219 1 [T,T] h443 = true := rfl
private def h445 : HereWit := (DF 4)
private theorem h445_ok : checkHereWit certSigmaS10Tbl st_219 1 [T,T,F] h445 = true := rfl
private def h447 : HereWit := (DF 4)
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_219 1 [T,T,F,F] h447 = true := rfl
private def t448 : ShortTree := PF
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,F,F,F] t448 = true := rfl
private def h450 : HereWit := (DF 4)
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_219 1 [T,T,F,F,T] h450 = true := rfl
private def t451 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))))) PF) PF)))
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,F,F,T,F] t451 = true := rfl
private def t452 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,F,F,T,T] t452 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,F,F,T] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def t446 : ShortTree := SN (some h447) t448 t449
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,F,F] t446 = true := checkShortTree_node_of h447_ok t448_ok t449_ok
private def t453 : ShortTree := PF
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,F,T] t453 = true := rfl
private def t444 : ShortTree := SN (some h445) t446 t453
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,F] t444 = true := checkShortTree_node_of h445_ok t446_ok t453_ok
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T,T] t454 = true := rfl
private def t442 : ShortTree := SN (some h443) t444 t454
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T,T] t442 = true := checkShortTree_node_of h443_ok t444_ok t454_ok
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_219 1 T [T] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t437 : ShortTree := SN none t438 t439
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_219 1 T [] t437 = true := checkShortTree_node_of rfl t438_ok t439_ok
private theorem st_219_ok : ∃ st mv, certSigmaS10Tbl.get 219 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_219) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t437) rfl (checkSigmaMove_freeze_of rfl rfl t437_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 220 sl18 = true := rfl

private def st_221 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,F,T]] [] [])] 1)
private def t456 : ShortTree := (PR 7 0)
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_221 2 F [F] t456 = true := rfl
private def h458 : HereWit := (DF 7)
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_221 2 [T] h458 = true := rfl
private def t459 : ShortTree := (PR 7 0)
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_221 2 F [F,T] t459 = true := rfl
private def h461 : HereWit := (DF 7)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_221 2 [T,T] h461 = true := rfl
private def h463 : HereWit := (DF 7)
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_221 2 [F,T,T] h463 = true := rfl
private def h465 : HereWit := (DF 7)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_221 2 [F,F,T,T] h465 = true := rfl
private def t466 : ShortTree := PF
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_221 2 F [F,F,F,T,T] t466 = true := rfl
private def h468 : HereWit := (DF 7)
private theorem h468_ok : checkHereWit certSigmaS10Tbl st_221 2 [T,F,F,T,T] h468 = true := rfl
private def t469 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF))) PF)
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_221 2 F [F,T,F,F,T,T] t469 = true := rfl
private def t470 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_221 2 F [T,T,F,F,T,T] t470 = true := rfl
private def t467 : ShortTree := SN (some h468) t469 t470
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_221 2 F [T,F,F,T,T] t467 = true := checkShortTree_node_of h468_ok t469_ok t470_ok
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_221 2 F [F,F,T,T] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t471 : ShortTree := (PR 7 0)
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_221 2 F [T,F,T,T] t471 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t471
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_221 2 F [F,T,T] t462 = true := checkShortTree_node_of h463_ok t464_ok t471_ok
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_221 2 F [T,T,T] t472 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t472
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_221 2 F [T,T] t460 = true := checkShortTree_node_of h461_ok t462_ok t472_ok
private def t457 : ShortTree := SN (some h458) t459 t460
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_221 2 F [T] t457 = true := checkShortTree_node_of h458_ok t459_ok t460_ok
private def t455 : ShortTree := SN none t456 t457
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_221 2 F [] t455 = true := checkShortTree_node_of rfl t456_ok t457_ok
private theorem st_221_ok : ∃ st mv, certSigmaS10Tbl.get 221 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_221) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t455) rfl (checkSigmaMove_freeze_of rfl rfl t455_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 222 sl19 = true := rfl

private def st_223 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T]] [] [])] 1)
private def t474 : ShortTree := (PR 7 0)
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_223 2 F [F] t474 = true := rfl
private def h476 : HereWit := (DF 7)
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_223 2 [T] h476 = true := rfl
private def t477 : ShortTree := (PR 7 0)
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_223 2 F [F,T] t477 = true := rfl
private def h479 : HereWit := (DF 7)
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_223 2 [T,T] h479 = true := rfl
private def h481 : HereWit := (DF 7)
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_223 2 [F,T,T] h481 = true := rfl
private def h483 : HereWit := (DF 7)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_223 2 [F,F,T,T] h483 = true := rfl
private def t484 : ShortTree := PF
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_223 2 F [F,F,F,T,T] t484 = true := rfl
private def h486 : HereWit := (DF 7)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_223 2 [T,F,F,T,T] h486 = true := rfl
private def t487 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_223 2 F [F,T,F,F,T,T] t487 = true := rfl
private def t488 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_223 2 F [T,T,F,F,T,T] t488 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t488
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_223 2 F [T,F,F,T,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t488_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_223 2 F [F,F,T,T] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t489 : ShortTree := (PR 7 0)
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_223 2 F [T,F,T,T] t489 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t489
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_223 2 F [F,T,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t489_ok
private def t490 : ShortTree := PF
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_223 2 F [T,T,T] t490 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t490
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_223 2 F [T,T] t478 = true := checkShortTree_node_of h479_ok t480_ok t490_ok
private def t475 : ShortTree := SN (some h476) t477 t478
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_223 2 F [T] t475 = true := checkShortTree_node_of h476_ok t477_ok t478_ok
private def t473 : ShortTree := SN none t474 t475
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_223 2 F [] t473 = true := checkShortTree_node_of rfl t474_ok t475_ok
private theorem st_223_ok : ∃ st mv, certSigmaS10Tbl.get 223 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_223) (mv := MF 2 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t473) rfl (checkSigmaMove_freeze_of rfl rfl t473_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 224 sl20 = true := rfl

private def st_225 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F]] [] [])] 1)
private def t492 : ShortTree := (PR 7 0)
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_225 2 F [F] t492 = true := rfl
private def h494 : HereWit := (DF 7)
private theorem h494_ok : checkHereWit certSigmaS10Tbl st_225 2 [T] h494 = true := rfl
private def t495 : ShortTree := (PR 7 0)
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_225 2 F [F,T] t495 = true := rfl
private def h497 : HereWit := (DF 7)
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_225 2 [T,T] h497 = true := rfl
private def h499 : HereWit := (DF 7)
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_225 2 [F,T,T] h499 = true := rfl
private def h501 : HereWit := (DF 7)
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_225 2 [F,F,T,T] h501 = true := rfl
private def t502 : ShortTree := PF
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_225 2 F [F,F,F,T,T] t502 = true := rfl
private def h504 : HereWit := (DF 7)
private theorem h504_ok : checkHereWit certSigmaS10Tbl st_225 2 [T,F,F,T,T] h504 = true := rfl
private def t505 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_225 2 F [F,T,F,F,T,T] t505 = true := rfl
private def t506 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_225 2 F [T,T,F,F,T,T] t506 = true := rfl
private def t503 : ShortTree := SN (some h504) t505 t506
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_225 2 F [T,F,F,T,T] t503 = true := checkShortTree_node_of h504_ok t505_ok t506_ok
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_225 2 F [F,F,T,T] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t507 : ShortTree := (PR 7 0)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_225 2 F [T,F,T,T] t507 = true := rfl
private def t498 : ShortTree := SN (some h499) t500 t507
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_225 2 F [F,T,T] t498 = true := checkShortTree_node_of h499_ok t500_ok t507_ok
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_225 2 F [T,T,T] t508 = true := rfl
private def t496 : ShortTree := SN (some h497) t498 t508
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_225 2 F [T,T] t496 = true := checkShortTree_node_of h497_ok t498_ok t508_ok
private def t493 : ShortTree := SN (some h494) t495 t496
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_225 2 F [T] t493 = true := checkShortTree_node_of h494_ok t495_ok t496_ok
private def t491 : ShortTree := SN none t492 t493
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_225 2 F [] t491 = true := checkShortTree_node_of rfl t492_ok t493_ok
private theorem st_225_ok : ∃ st mv, certSigmaS10Tbl.get 225 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_225) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) t491) rfl (checkSigmaMove_freeze_of rfl rfl t491_ok)

private def sl21 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 226 sl21 = true := rfl

private def st_227 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F]] [] [])] 1)
private def t510 : ShortTree := (PR 7 0)
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_227 2 F [F] t510 = true := rfl
private def h512 : HereWit := (DF 7)
private theorem h512_ok : checkHereWit certSigmaS10Tbl st_227 2 [T] h512 = true := rfl
private def t513 : ShortTree := (PR 7 0)
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_227 2 F [F,T] t513 = true := rfl
private def h515 : HereWit := (DF 7)
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_227 2 [T,T] h515 = true := rfl
private def h517 : HereWit := (DF 7)
private theorem h517_ok : checkHereWit certSigmaS10Tbl st_227 2 [F,T,T] h517 = true := rfl
private def h519 : HereWit := (DF 7)
private theorem h519_ok : checkHereWit certSigmaS10Tbl st_227 2 [F,F,T,T] h519 = true := rfl
private def t520 : ShortTree := PF
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_227 2 F [F,F,F,T,T] t520 = true := rfl
private def h522 : HereWit := (DF 7)
private theorem h522_ok : checkHereWit certSigmaS10Tbl st_227 2 [T,F,F,T,T] h522 = true := rfl
private def t523 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_227 2 F [F,T,F,F,T,T] t523 = true := rfl
private def t524 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_227 2 F [T,T,F,F,T,T] t524 = true := rfl
private def t521 : ShortTree := SN (some h522) t523 t524
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_227 2 F [T,F,F,T,T] t521 = true := checkShortTree_node_of h522_ok t523_ok t524_ok
private def t518 : ShortTree := SN (some h519) t520 t521
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_227 2 F [F,F,T,T] t518 = true := checkShortTree_node_of h519_ok t520_ok t521_ok
private def t525 : ShortTree := (PR 7 0)
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_227 2 F [T,F,T,T] t525 = true := rfl
private def t516 : ShortTree := SN (some h517) t518 t525
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_227 2 F [F,T,T] t516 = true := checkShortTree_node_of h517_ok t518_ok t525_ok
private def t526 : ShortTree := PF
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_227 2 F [T,T,T] t526 = true := rfl
private def t514 : ShortTree := SN (some h515) t516 t526
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_227 2 F [T,T] t514 = true := checkShortTree_node_of h515_ok t516_ok t526_ok
private def t511 : ShortTree := SN (some h512) t513 t514
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_227 2 F [T] t511 = true := checkShortTree_node_of h512_ok t513_ok t514_ok
private def t509 : ShortTree := SN none t510 t511
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_227 2 F [] t509 = true := checkShortTree_node_of rfl t510_ok t511_ok
private theorem st_227_ok : ∃ st mv, certSigmaS10Tbl.get 227 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_227) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0)])) t509) rfl (checkSigmaMove_freeze_of rfl rfl t509_ok)

private def sl22 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 228 sl22 = true := rfl

private def st_229 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] [])] 1)
private def t528 : ShortTree := (PR 7 0)
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_229 2 F [F] t528 = true := rfl
private def h530 : HereWit := (DF 7)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_229 2 [T] h530 = true := rfl
private def t531 : ShortTree := (PR 7 0)
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_229 2 F [F,T] t531 = true := rfl
private def h533 : HereWit := (DF 7)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_229 2 [T,T] h533 = true := rfl
private def h535 : HereWit := (DF 7)
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_229 2 [F,T,T] h535 = true := rfl
private def h537 : HereWit := (DF 7)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_229 2 [F,F,T,T] h537 = true := rfl
private def t538 : ShortTree := PF
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_229 2 F [F,F,F,T,T] t538 = true := rfl
private def h540 : HereWit := (DF 7)
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_229 2 [T,F,F,T,T] h540 = true := rfl
private def t541 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_229 2 F [F,T,F,F,T,T] t541 = true := rfl
private def t542 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_229 2 F [T,T,F,F,T,T] t542 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_229 2 F [T,F,F,T,T] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_229 2 F [F,F,T,T] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t543 : ShortTree := (PR 7 0)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_229 2 F [T,F,T,T] t543 = true := rfl
private def t534 : ShortTree := SN (some h535) t536 t543
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_229 2 F [F,T,T] t534 = true := checkShortTree_node_of h535_ok t536_ok t543_ok
private def t544 : ShortTree := PF
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_229 2 F [T,T,T] t544 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t544
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_229 2 F [T,T] t532 = true := checkShortTree_node_of h533_ok t534_ok t544_ok
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_229 2 F [T] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t527 : ShortTree := SN none t528 t529
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_229 2 F [] t527 = true := checkShortTree_node_of rfl t528_ok t529_ok
private theorem st_229_ok : ∃ st mv, certSigmaS10Tbl.get 229 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_229) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) t527) rfl (checkSigmaMove_freeze_of rfl rfl t527_ok)

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 1 T (LS (SW 530 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 230 sl23 = true := rfl

private def st_232 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T,F]] [] [])] 1)
private def t545 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_232 1 T [] t545 = true := rfl
private theorem st_232_ok : ∃ st mv, certSigmaS10Tbl.get 232 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_232) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t545) rfl (checkSigmaMove_freeze_of rfl rfl t545_ok)

private def st_233 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F]] [] [])] 1)
private def t546 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_233 1 T [] t546 = true := rfl
private theorem st_233_ok : ∃ st mv, certSigmaS10Tbl.get 233 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_233) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t546) rfl (checkSigmaMove_freeze_of rfl rfl t546_ok)

private def st_234 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T]] [] [])] 1)
private def t547 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_234 1 T [] t547 = true := rfl
private theorem st_234_ok : ∃ st mv, certSigmaS10Tbl.get 234 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_234) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t547) rfl (checkSigmaMove_freeze_of rfl rfl t547_ok)

private def st_235 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F]] [] [])] 1)
private def t548 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_235 1 T [] t548 = true := rfl
private theorem st_235_ok : ∃ st mv, certSigmaS10Tbl.get 235 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_235) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t548) rfl (checkSigmaMove_freeze_of rfl rfl t548_ok)

private def st_236 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [])] 1)
private def t549 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_236 1 T [] t549 = true := rfl
private theorem st_236_ok : ∃ st mv, certSigmaS10Tbl.get 236 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_236) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t549) rfl (checkSigmaMove_freeze_of rfl rfl t549_ok)

private def st_237 : SState := (SS [(SF [0] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [0,0] [[F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T]] [] [])] 1)
private def t551 : ShortTree := (PL 4 0)
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_237 1 T [F] t551 = true := rfl
private def h553 : HereWit := (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_237 1 [T] h553 = true := rfl
private def h555 : HereWit := (DF 4)
private theorem h555_ok : checkHereWit certSigmaS10Tbl st_237 1 [T,F] h555 = true := rfl
private def h557 : HereWit := (DF 4)
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_237 1 [T,F,F] h557 = true := rfl
private def t558 : ShortTree := PF
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,F,F,F] t558 = true := rfl
private def h560 : HereWit := (DF 4)
private theorem h560_ok : checkHereWit certSigmaS10Tbl st_237 1 [T,F,F,T] h560 = true := rfl
private def t561 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,F,F,T,F] t561 = true := rfl
private def t562 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,F,F,T,T] t562 = true := rfl
private def t559 : ShortTree := SN (some h560) t561 t562
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,F,F,T] t559 = true := checkShortTree_node_of h560_ok t561_ok t562_ok
private def t556 : ShortTree := SN (some h557) t558 t559
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,F,F] t556 = true := checkShortTree_node_of h557_ok t558_ok t559_ok
private def t563 : ShortTree := (PL 4 0)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,F,T] t563 = true := rfl
private def t554 : ShortTree := SN (some h555) t556 t563
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,F] t554 = true := checkShortTree_node_of h555_ok t556_ok t563_ok
private def t564 : ShortTree := (PL 4 0)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T,T] t564 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t564
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_237 1 T [T] t552 = true := checkShortTree_node_of h553_ok t554_ok t564_ok
private def t550 : ShortTree := SN none t551 t552
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_237 1 T [] t550 = true := checkShortTree_node_of rfl t551_ok t552_ok
private theorem st_237_ok : ∃ st mv, certSigmaS10Tbl.get 237 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_237) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t550) rfl (checkSigmaMove_freeze_of rfl rfl t550_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 238 sl24 = true := rfl

private def st_240 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T]] [] [])] 1)
private def h567 : HereWit := (DF 4)
private theorem h567_ok : checkHereWit certSigmaS10Tbl st_240 1 [F] h567 = true := rfl
private def h569 : HereWit := (DF 4)
private theorem h569_ok : checkHereWit certSigmaS10Tbl st_240 1 [F,F] h569 = true := rfl
private def t570 : ShortTree := PF
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_240 1 T [F,F,F] t570 = true := rfl
private def h572 : HereWit := (DF 4)
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_240 1 [F,F,T] h572 = true := rfl
private def t573 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_240 1 T [F,F,T,F] t573 = true := rfl
private def t574 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 532 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_240 1 T [F,F,T,T] t574 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t574
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_240 1 T [F,F,T] t571 = true := checkShortTree_node_of h572_ok t573_ok t574_ok
private def t568 : ShortTree := SN (some h569) t570 t571
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_240 1 T [F,F] t568 = true := checkShortTree_node_of h569_ok t570_ok t571_ok
private def t575 : ShortTree := (PL 4 0)
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_240 1 T [F,T] t575 = true := rfl
private def t566 : ShortTree := SN (some h567) t568 t575
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_240 1 T [F] t566 = true := checkShortTree_node_of h567_ok t568_ok t575_ok
private def t576 : ShortTree := (PL 4 0)
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_240 1 T [T] t576 = true := rfl
private def t565 : ShortTree := SN none t566 t576
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_240 1 T [] t565 = true := checkShortTree_node_of rfl t566_ok t576_ok
private theorem st_240_ok : ∃ st mv, certSigmaS10Tbl.get 240 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_240) (mv := MF 1 T (LS (SW 531 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t565) rfl (checkSigmaMove_freeze_of rfl rfl t565_ok)

private def st_241 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 0)
private def h579 : HereWit := (DF 0)
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_241 0 [F] h579 = true := rfl
private def h581 : HereWit := (DF 0)
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_241 0 [F,F] h581 = true := rfl
private def t582 : ShortTree := PF
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_241 0 T [F,F,F] t582 = true := rfl
private def h584 : HereWit := (DF 0)
private theorem h584_ok : checkHereWit certSigmaS10Tbl st_241 0 [F,F,T] h584 = true := rfl
private def t585 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_241 0 T [F,F,T,F] t585 = true := rfl
private def t586 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_241 0 T [F,F,T,T] t586 = true := rfl
private def t583 : ShortTree := SN (some h584) t585 t586
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_241 0 T [F,F,T] t583 = true := checkShortTree_node_of h584_ok t585_ok t586_ok
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_241 0 T [F,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t587 : ShortTree := (PL 0 0)
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_241 0 T [F,T] t587 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t587
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_241 0 T [F] t578 = true := checkShortTree_node_of h579_ok t580_ok t587_ok
private def t588 : ShortTree := (PL 0 0)
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_241 0 T [T] t588 = true := rfl
private def t577 : ShortTree := SN none t578 t588
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_241 0 T [] t577 = true := checkShortTree_node_of rfl t578_ok t588_ok
private theorem st_241_ok : ∃ st mv, certSigmaS10Tbl.get 241 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_241) (mv := MF 0 T (LS (SW 533 0 1 0 0 [0,1,2,3,4,5,6,7])) t577) rfl (checkSigmaMove_freeze_of rfl rfl t577_ok)

private def st_242 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F]] [] [])] 1)
private def h591 : HereWit := (DF 4)
private theorem h591_ok : checkHereWit certSigmaS10Tbl st_242 1 [F] h591 = true := rfl
private def t592 : ShortTree := (PL 4 0)
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,F] t592 = true := rfl
private def h594 : HereWit := (DF 4)
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_242 1 [F,T] h594 = true := rfl
private def t595 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF))) PF) PF)))
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,F] t595 = true := rfl
private def h597 : HereWit := (DF 4)
private theorem h597_ok : checkHereWit certSigmaS10Tbl st_242 1 [F,T,T] h597 = true := rfl
private def h599 : HereWit := (DF 4)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_242 1 [F,T,T,F] h599 = true := rfl
private def h601 : HereWit := (DF 4)
private theorem h601_ok : checkHereWit certSigmaS10Tbl st_242 1 [F,T,T,F,F] h601 = true := rfl
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,F,F,F] t602 = true := rfl
private def h604 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h604_ok : checkHereWit certSigmaS10Tbl st_242 1 [F,T,T,F,F,T] h604 = true := rfl
private def t605 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0))
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,F,F,T,F] t605 = true := rfl
private def t606 : ShortTree := (PL 4 0)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,F,F,T,T] t606 = true := rfl
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,F,F,T] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,F,F] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t607 : ShortTree := PF
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,F,T] t607 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t607
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t607_ok
private def t608 : ShortTree := PF
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T,T] t608 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t608
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T,T] t596 = true := checkShortTree_node_of h597_ok t598_ok t608_ok
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F,T] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t590 : ShortTree := SN (some h591) t592 t593
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_242 1 T [F] t590 = true := checkShortTree_node_of h591_ok t592_ok t593_ok
private def t609 : ShortTree := (PL 4 0)
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_242 1 T [T] t609 = true := rfl
private def t589 : ShortTree := SN none t590 t609
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_242 1 T [] t589 = true := checkShortTree_node_of rfl t590_ok t609_ok
private theorem st_242_ok : ∃ st mv, certSigmaS10Tbl.get 242 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_242) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t589) rfl (checkSigmaMove_freeze_of rfl rfl t589_ok)

private def sl25 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 243 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 245 sl26 = true := rfl

private def st_246 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F]] [] [])] 1)
private def t611 : ShortTree := (PL 7 0)
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_246 2 T [F] t611 = true := rfl
private def h613 : HereWit := (DF 7)
private theorem h613_ok : checkHereWit certSigmaS10Tbl st_246 2 [T] h613 = true := rfl
private def h615 : HereWit := (DF 7)
private theorem h615_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,F] h615 = true := rfl
private def t616 : ShortTree := (PL 7 0)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,F] t616 = true := rfl
private def h618 : HereWit := (DF 7)
private theorem h618_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,F,T] h618 = true := rfl
private def t619 : ShortTree := PF
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,T,F] t619 = true := rfl
private def h621 : HereWit := (DF 7)
private theorem h621_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,F,T,T] h621 = true := rfl
private def h623 : HereWit := (DF 7)
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,F,T,T,F] h623 = true := rfl
private def t624 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)) PF) PF)))
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,T,T,F,F] t624 = true := rfl
private def t625 : ShortTree := PF
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,T,T,F,T] t625 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t625
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,T,T,F] t622 = true := checkShortTree_node_of h623_ok t624_ok t625_ok
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,T,T,T] t626 = true := rfl
private def t620 : ShortTree := SN (some h621) t622 t626
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,T,T] t620 = true := checkShortTree_node_of h621_ok t622_ok t626_ok
private def t617 : ShortTree := SN (some h618) t619 t620
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F,T] t617 = true := checkShortTree_node_of h618_ok t619_ok t620_ok
private def t614 : ShortTree := SN (some h615) t616 t617
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,F] t614 = true := checkShortTree_node_of h615_ok t616_ok t617_ok
private def h628 : HereWit := (DF 7)
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,T] h628 = true := rfl
private def h630 : HereWit := (DF 7)
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,T,F] h630 = true := rfl
private def h632 : HereWit := (DF 7)
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,T,F,F] h632 = true := rfl
private def t633 : ShortTree := PF
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,F] t633 = true := rfl
private def h635 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h635_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,T,F,F,T] h635 = true := rfl
private def h637 : HereWit := (DF 7)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,T,F,F,T,F] h637 = true := rfl
private def h639 : HereWit := (DF 7)
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,T,F,F,T,F,F] h639 = true := rfl
private def t640 : ShortTree := PF
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,F,F,F] t640 = true := rfl
private def h642 : HereWit := (DF 7)
private theorem h642_ok : checkHereWit certSigmaS10Tbl st_246 2 [T,T,F,F,T,F,F,T] h642 = true := rfl
private def t643 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)))
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,F,F,T,F] t643 = true := rfl
private def t644 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF)
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,F,F,T,T] t644 = true := rfl
private def t641 : ShortTree := SN (some h642) t643 t644
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,F,F,T] t641 = true := checkShortTree_node_of h642_ok t643_ok t644_ok
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,F,F] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t645 : ShortTree := (PL 7 0)
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,F,T] t645 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t645
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,F] t636 = true := checkShortTree_node_of h637_ok t638_ok t645_ok
private def t646 : ShortTree := (PL 7 0)
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T,T] t646 = true := rfl
private def t634 : ShortTree := SN (some h635) t636 t646
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F,T] t634 = true := checkShortTree_node_of h635_ok t636_ok t646_ok
private def t631 : ShortTree := SN (some h632) t633 t634
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,F] t631 = true := checkShortTree_node_of h632_ok t633_ok t634_ok
private def t647 : ShortTree := PF
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F,T] t647 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t647
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,F] t629 = true := checkShortTree_node_of h630_ok t631_ok t647_ok
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T,T] t648 = true := rfl
private def t627 : ShortTree := SN (some h628) t629 t648
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T,T] t627 = true := checkShortTree_node_of h628_ok t629_ok t648_ok
private def t612 : ShortTree := SN (some h613) t614 t627
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_246 2 T [T] t612 = true := checkShortTree_node_of h613_ok t614_ok t627_ok
private def t610 : ShortTree := SN none t611 t612
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_246 2 T [] t610 = true := checkShortTree_node_of rfl t611_ok t612_ok
private theorem st_246_ok : ∃ st mv, certSigmaS10Tbl.get 246 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_246) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t610) rfl (checkSigmaMove_freeze_of rfl rfl t610_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 247 sl27 = true := rfl

private def st_250 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T]] [] [])] 1)
private def t650 : ShortTree := (PR 7 0)
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F] t650 = true := rfl
private def h652 : HereWit := (DF 7)
private theorem h652_ok : checkHereWit certSigmaS10Tbl st_250 2 [T] h652 = true := rfl
private def h654 : HereWit := (DF 7)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_250 2 [F,T] h654 = true := rfl
private def h656 : HereWit := (DF 7)
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_250 2 [F,F,T] h656 = true := rfl
private def t657 : ShortTree := PF
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,F,F,T] t657 = true := rfl
private def h659 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h659_ok : checkHereWit certSigmaS10Tbl st_250 2 [T,F,F,T] h659 = true := rfl
private def t660 : ShortTree := (PR 7 0)
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,T,F,F,T] t660 = true := rfl
private def h662 : HereWit := (DF 7)
private theorem h662_ok : checkHereWit certSigmaS10Tbl st_250 2 [T,T,F,F,T] h662 = true := rfl
private def h664 : HereWit := (DF 7)
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_250 2 [F,T,T,F,F,T] h664 = true := rfl
private def h666 : HereWit := (DF 7)
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_250 2 [F,F,T,T,F,F,T] h666 = true := rfl
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,F,F,T,T,F,F,T] t667 = true := rfl
private def h669 : HereWit := (DF 7)
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_250 2 [T,F,F,T,T,F,F,T] h669 = true := rfl
private def t670 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) PF)
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,T,F,F,T,T,F,F,T] t670 = true := rfl
private def t671 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF)
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,T,F,F,T,T,F,F,T] t671 = true := rfl
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,F,F,T,T,F,F,T] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t665 : ShortTree := SN (some h666) t667 t668
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,F,T,T,F,F,T] t665 = true := checkShortTree_node_of h666_ok t667_ok t668_ok
private def t672 : ShortTree := (PR 7 0)
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,F,T,T,F,F,T] t672 = true := rfl
private def t663 : ShortTree := SN (some h664) t665 t672
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,T,T,F,F,T] t663 = true := checkShortTree_node_of h664_ok t665_ok t672_ok
private def t673 : ShortTree := PF
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,T,T,F,F,T] t673 = true := rfl
private def t661 : ShortTree := SN (some h662) t663 t673
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,T,F,F,T] t661 = true := checkShortTree_node_of h662_ok t663_ok t673_ok
private def t658 : ShortTree := SN (some h659) t660 t661
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,F,F,T] t658 = true := checkShortTree_node_of h659_ok t660_ok t661_ok
private def t655 : ShortTree := SN (some h656) t657 t658
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,F,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t658_ok
private def t674 : ShortTree := (PR 7 0)
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,F,T] t674 = true := rfl
private def t653 : ShortTree := SN (some h654) t655 t674
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,T] t653 = true := checkShortTree_node_of h654_ok t655_ok t674_ok
private def h676 : HereWit := (DF 7)
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_250 2 [T,T] h676 = true := rfl
private def h678 : HereWit := (DF 7)
private theorem h678_ok : checkHereWit certSigmaS10Tbl st_250 2 [F,T,T] h678 = true := rfl
private def t679 : ShortTree := (PR 7 0)
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,F,T,T] t679 = true := rfl
private def h681 : HereWit := (DF 7)
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_250 2 [T,F,T,T] h681 = true := rfl
private def h683 : HereWit := (DF 7)
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_250 2 [F,T,F,T,T] h683 = true := rfl
private def t684 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) PF))) PF) (PR 7 0)))
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,F,T,F,T,T] t684 = true := rfl
private def t685 : ShortTree := PF
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,F,T,F,T,T] t685 = true := rfl
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,T,F,T,T] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t686 : ShortTree := PF
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,T,F,T,T] t686 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t686
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,F,T,T] t680 = true := checkShortTree_node_of h681_ok t682_ok t686_ok
private def t677 : ShortTree := SN (some h678) t679 t680
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_250 2 F [F,T,T] t677 = true := checkShortTree_node_of h678_ok t679_ok t680_ok
private def t687 : ShortTree := PF
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,T,T] t687 = true := rfl
private def t675 : ShortTree := SN (some h676) t677 t687
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T,T] t675 = true := checkShortTree_node_of h676_ok t677_ok t687_ok
private def t651 : ShortTree := SN (some h652) t653 t675
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_250 2 F [T] t651 = true := checkShortTree_node_of h652_ok t653_ok t675_ok
private def t649 : ShortTree := SN none t650 t651
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_250 2 F [] t649 = true := checkShortTree_node_of rfl t650_ok t651_ok
private theorem st_250_ok : ∃ st mv, certSigmaS10Tbl.get 250 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_250) (mv := MF 2 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t649) rfl (checkSigmaMove_freeze_of rfl rfl t649_ok)

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 251 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 253 sl29 = true := rfl

private def st_254 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F]] [] [])] 1)
private def t689 : ShortTree := (PL 4 0)
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_254 1 T [F] t689 = true := rfl
private def h691 : HereWit := (DF 4)
private theorem h691_ok : checkHereWit certSigmaS10Tbl st_254 1 [T] h691 = true := rfl
private def t692 : ShortTree := (PL 4 0)
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_254 1 T [T,F] t692 = true := rfl
private def h694 : HereWit := (DF 4)
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_254 1 [T,T] h694 = true := rfl
private def t695 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_254 1 T [T,T,F] t695 = true := rfl
private def t696 : ShortTree := PF
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_254 1 T [T,T,T] t696 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_254 1 T [T,T] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t690 : ShortTree := SN (some h691) t692 t693
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_254 1 T [T] t690 = true := checkShortTree_node_of h691_ok t692_ok t693_ok
private def t688 : ShortTree := SN none t689 t690
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_254 1 T [] t688 = true := checkShortTree_node_of rfl t689_ok t690_ok
private theorem st_254_ok : ∃ st mv, certSigmaS10Tbl.get 254 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_254) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t688) rfl (checkSigmaMove_freeze_of rfl rfl t688_ok)

private def sl30 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 255 sl30 = true := rfl

private def st_256 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T]] [] [])] 1)
private def t698 : ShortTree := (PL 4 0)
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_256 1 T [F] t698 = true := rfl
private def h700 : HereWit := (DF 4)
private theorem h700_ok : checkHereWit certSigmaS10Tbl st_256 1 [T] h700 = true := rfl
private def h702 : HereWit := (DF 4)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_256 1 [T,F] h702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)))
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_256 1 T [T,F,F] t703 = true := rfl
private def t704 : ShortTree := (PL 4 0)
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_256 1 T [T,F,T] t704 = true := rfl
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_256 1 T [T,F] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def t705 : ShortTree := (PL 4 0)
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_256 1 T [T,T] t705 = true := rfl
private def t699 : ShortTree := SN (some h700) t701 t705
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_256 1 T [T] t699 = true := checkShortTree_node_of h700_ok t701_ok t705_ok
private def t697 : ShortTree := SN none t698 t699
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_256 1 T [] t697 = true := checkShortTree_node_of rfl t698_ok t699_ok
private theorem st_256_ok : ∃ st mv, certSigmaS10Tbl.get 256 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_256) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t697) rfl (checkSigmaMove_freeze_of rfl rfl t697_ok)

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 257 sl31 = true := rfl

private def st_258 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [])] 1)
private def t706 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 535 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_258 1 T [] t706 = true := rfl
private theorem st_258_ok : ∃ st mv, certSigmaS10Tbl.get 258 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_258) (mv := MF 1 T (LS (SW 534 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t706) rfl (checkSigmaMove_freeze_of rfl rfl t706_ok)

private def sl32 : List SigmaMove := [
  (MF 0 T (LS (SW 536 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 259 sl32 = true := rfl

private def st_260 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T]] [] [])] 1)
private def h709 : HereWit := (DF 4)
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_260 1 [F] h709 = true := rfl
private def h711 : HereWit := (DF 4)
private theorem h711_ok : checkHereWit certSigmaS10Tbl st_260 1 [F,F] h711 = true := rfl
private def t712 : ShortTree := PF
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,F] t712 = true := rfl
private def h714 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_260 1 [F,F,T] h714 = true := rfl
private def h716 : HereWit := (DF 4)
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_260 1 [F,F,T,F] h716 = true := rfl
private def h718 : HereWit := (DF 4)
private theorem h718_ok : checkHereWit certSigmaS10Tbl st_260 1 [F,F,T,F,F] h718 = true := rfl
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,F,F,F] t719 = true := rfl
private def h721 : HereWit := (DF 4)
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_260 1 [F,F,T,F,F,T] h721 = true := rfl
private def t722 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)))
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,F,F,T,F] t722 = true := rfl
private def t723 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,F,F,T,T] t723 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t723
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,F,F,T] t720 = true := checkShortTree_node_of h721_ok t722_ok t723_ok
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,F,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def t724 : ShortTree := (PL 4 0)
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,F,T] t724 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t724
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,F] t715 = true := checkShortTree_node_of h716_ok t717_ok t724_ok
private def t725 : ShortTree := (PL 4 0)
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T,T] t725 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t725
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F,T] t713 = true := checkShortTree_node_of h714_ok t715_ok t725_ok
private def t710 : ShortTree := SN (some h711) t712 t713
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,F] t710 = true := checkShortTree_node_of h711_ok t712_ok t713_ok
private def t726 : ShortTree := (PL 4 0)
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F,T] t726 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t726
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_260 1 T [F] t708 = true := checkShortTree_node_of h709_ok t710_ok t726_ok
private def t727 : ShortTree := (PL 4 0)
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_260 1 T [T] t727 = true := rfl
private def t707 : ShortTree := SN none t708 t727
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_260 1 T [] t707 = true := checkShortTree_node_of rfl t708_ok t727_ok
private theorem st_260_ok : ∃ st mv, certSigmaS10Tbl.get 260 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_260) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t707) rfl (checkSigmaMove_freeze_of rfl rfl t707_ok)

private def st_261 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F]] [] [])] 1)
private def h730 : HereWit := (DF 4)
private theorem h730_ok : checkHereWit certSigmaS10Tbl st_261 1 [F] h730 = true := rfl
private def t731 : ShortTree := (PL 4 0)
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,F] t731 = true := rfl
private def h733 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_261 1 [F,T] h733 = true := rfl
private def h735 : HereWit := (DF 4)
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_261 1 [F,T,F] h735 = true := rfl
private def h737 : HereWit := (DF 4)
private theorem h737_ok : checkHereWit certSigmaS10Tbl st_261 1 [F,T,F,F] h737 = true := rfl
private def t738 : ShortTree := PF
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,F,F,F] t738 = true := rfl
private def h740 : HereWit := (DF 4)
private theorem h740_ok : checkHereWit certSigmaS10Tbl st_261 1 [F,T,F,F,T] h740 = true := rfl
private def t741 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,F,F,T,F] t741 = true := rfl
private def t742 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,F,F,T,T] t742 = true := rfl
private def t739 : ShortTree := SN (some h740) t741 t742
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,F,F,T] t739 = true := checkShortTree_node_of h740_ok t741_ok t742_ok
private def t736 : ShortTree := SN (some h737) t738 t739
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,F,F] t736 = true := checkShortTree_node_of h737_ok t738_ok t739_ok
private def t743 : ShortTree := (PL 4 0)
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,F,T] t743 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t743
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,F] t734 = true := checkShortTree_node_of h735_ok t736_ok t743_ok
private def t744 : ShortTree := (PL 4 0)
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T,T] t744 = true := rfl
private def t732 : ShortTree := SN (some h733) t734 t744
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F,T] t732 = true := checkShortTree_node_of h733_ok t734_ok t744_ok
private def t729 : ShortTree := SN (some h730) t731 t732
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_261 1 T [F] t729 = true := checkShortTree_node_of h730_ok t731_ok t732_ok
private def t745 : ShortTree := (PL 4 0)
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_261 1 T [T] t745 = true := rfl
private def t728 : ShortTree := SN none t729 t745
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_261 1 T [] t728 = true := checkShortTree_node_of rfl t729_ok t745_ok
private theorem st_261_ok : ∃ st mv, certSigmaS10Tbl.get 261 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_261) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t728) rfl (checkSigmaMove_freeze_of rfl rfl t728_ok)

private def sl33 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (PL 0 0))) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 262 sl33 = true := rfl

private def st_264 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [])] 1)
private def t747 : ShortTree := (PL 4 0)
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_264 1 T [F] t747 = true := rfl
private def h749 : HereWit := (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_264 1 [T] h749 = true := rfl
private def h751 : HereWit := (DF 4)
private theorem h751_ok : checkHereWit certSigmaS10Tbl st_264 1 [T,F] h751 = true := rfl
private def h753 : HereWit := (DF 4)
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_264 1 [T,F,F] h753 = true := rfl
private def t754 : ShortTree := PF
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,F,F,F] t754 = true := rfl
private def h756 : HereWit := (DF 4)
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_264 1 [T,F,F,T] h756 = true := rfl
private def t757 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,F,F,T,F] t757 = true := rfl
private def t758 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,F,F,T,T] t758 = true := rfl
private def t755 : ShortTree := SN (some h756) t757 t758
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,F,F,T] t755 = true := checkShortTree_node_of h756_ok t757_ok t758_ok
private def t752 : ShortTree := SN (some h753) t754 t755
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,F,F] t752 = true := checkShortTree_node_of h753_ok t754_ok t755_ok
private def t759 : ShortTree := (PL 4 0)
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,F,T] t759 = true := rfl
private def t750 : ShortTree := SN (some h751) t752 t759
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,F] t750 = true := checkShortTree_node_of h751_ok t752_ok t759_ok
private def t760 : ShortTree := (PL 4 0)
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T,T] t760 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t760
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_264 1 T [T] t748 = true := checkShortTree_node_of h749_ok t750_ok t760_ok
private def t746 : ShortTree := SN none t747 t748
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_264 1 T [] t746 = true := checkShortTree_node_of rfl t747_ok t748_ok
private theorem st_264_ok : ∃ st mv, certSigmaS10Tbl.get 264 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_264) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t746) rfl (checkSigmaMove_freeze_of rfl rfl t746_ok)

private def sl34 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 265 sl34 = true := rfl

private def st_267 : SState := (SS [(SF [0] [] [F,F,T,T] [F,F,T,T]),(SF [0,0] [[F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T] [F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T] [F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T]] [] [])] 1)
private def h763 : HereWit := (DF 7)
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_267 2 [F] h763 = true := rfl
private def h765 : HereWit := (DF 7)
private theorem h765_ok : checkHereWit certSigmaS10Tbl st_267 2 [F,F] h765 = true := rfl
private def t766 : ShortTree := PF
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_267 2 T [F,F,F] t766 = true := rfl
private def h768 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h768_ok : checkHereWit certSigmaS10Tbl st_267 2 [F,F,T] h768 = true := rfl
private def t769 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0))
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_267 2 T [F,F,T,F] t769 = true := rfl
private def t770 : ShortTree := (PL 7 0)
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_267 2 T [F,F,T,T] t770 = true := rfl
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_267 2 T [F,F,T] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t764 : ShortTree := SN (some h765) t766 t767
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_267 2 T [F,F] t764 = true := checkShortTree_node_of h765_ok t766_ok t767_ok
private def t771 : ShortTree := (PL 7 0)
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_267 2 T [F,T] t771 = true := rfl
private def t762 : ShortTree := SN (some h763) t764 t771
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_267 2 T [F] t762 = true := checkShortTree_node_of h763_ok t764_ok t771_ok
private def t772 : ShortTree := (PL 7 0)
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_267 2 T [T] t772 = true := rfl
private def t761 : ShortTree := SN none t762 t772
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_267 2 T [] t761 = true := checkShortTree_node_of rfl t762_ok t772_ok
private theorem st_267_ok : ∃ st mv, certSigmaS10Tbl.get 267 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_267) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t761) rfl (checkSigmaMove_freeze_of rfl rfl t761_ok)

private def st_268 : SState := (SS [(SF [0] [] [F,F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F] [F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F]] [] [])] 1)
private def h775 : HereWit := (DF 7)
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_268 2 [F] h775 = true := rfl
private def t776 : ShortTree := (PL 7 0)
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,F] t776 = true := rfl
private def h778 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h778_ok : checkHereWit certSigmaS10Tbl st_268 2 [F,T] h778 = true := rfl
private def h780 : HereWit := (DF 7)
private theorem h780_ok : checkHereWit certSigmaS10Tbl st_268 2 [F,T,F] h780 = true := rfl
private def h782 : HereWit := (DF 7)
private theorem h782_ok : checkHereWit certSigmaS10Tbl st_268 2 [F,T,F,F] h782 = true := rfl
private def t783 : ShortTree := PF
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,T,F,F,F] t783 = true := rfl
private def t784 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,T,F,F,T] t784 = true := rfl
private def t781 : ShortTree := SN (some h782) t783 t784
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,T,F,F] t781 = true := checkShortTree_node_of h782_ok t783_ok t784_ok
private def t785 : ShortTree := (PL 7 0)
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,T,F,T] t785 = true := rfl
private def t779 : ShortTree := SN (some h780) t781 t785
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,T,F] t779 = true := checkShortTree_node_of h780_ok t781_ok t785_ok
private def t786 : ShortTree := (PL 7 0)
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,T,T] t786 = true := rfl
private def t777 : ShortTree := SN (some h778) t779 t786
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F,T] t777 = true := checkShortTree_node_of h778_ok t779_ok t786_ok
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_268 2 T [F] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t787 : ShortTree := (PL 7 0)
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_268 2 T [T] t787 = true := rfl
private def t773 : ShortTree := SN none t774 t787
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_268 2 T [] t773 = true := checkShortTree_node_of rfl t774_ok t787_ok
private theorem st_268_ok : ∃ st mv, certSigmaS10Tbl.get 268 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_268) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t773) rfl (checkSigmaMove_freeze_of rfl rfl t773_ok)

private def sl35 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (PL 0 0))) (PL 0 0)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 269 sl35 = true := rfl

private def st_270 : SState := (SS [(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F]] [] [])] 1)
private def t789 : ShortTree := (PL 4 0)
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_270 1 T [F] t789 = true := rfl
private def h791 : HereWit := (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_270 1 [T] h791 = true := rfl
private def h793 : HereWit := (DF 4)
private theorem h793_ok : checkHereWit certSigmaS10Tbl st_270 1 [T,F] h793 = true := rfl
private def h795 : HereWit := (DF 4)
private theorem h795_ok : checkHereWit certSigmaS10Tbl st_270 1 [T,F,F] h795 = true := rfl
private def t796 : ShortTree := PF
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,F,F,F] t796 = true := rfl
private def h798 : HereWit := (DF 4)
private theorem h798_ok : checkHereWit certSigmaS10Tbl st_270 1 [T,F,F,T] h798 = true := rfl
private def t799 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,F,F,T,F] t799 = true := rfl
private def t800 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,F,F,T,T] t800 = true := rfl
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,F,F,T] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t794 : ShortTree := SN (some h795) t796 t797
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,F,F] t794 = true := checkShortTree_node_of h795_ok t796_ok t797_ok
private def t801 : ShortTree := (PL 4 0)
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,F,T] t801 = true := rfl
private def t792 : ShortTree := SN (some h793) t794 t801
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,F] t792 = true := checkShortTree_node_of h793_ok t794_ok t801_ok
private def t802 : ShortTree := (PL 4 0)
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T,T] t802 = true := rfl
private def t790 : ShortTree := SN (some h791) t792 t802
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_270 1 T [T] t790 = true := checkShortTree_node_of h791_ok t792_ok t802_ok
private def t788 : ShortTree := SN none t789 t790
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_270 1 T [] t788 = true := checkShortTree_node_of rfl t789_ok t790_ok
private theorem st_270_ok : ∃ st mv, certSigmaS10Tbl.get 270 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_270) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t788) rfl (checkSigmaMove_freeze_of rfl rfl t788_ok)

private def sl36 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 271 sl36 = true := rfl

private def st_273 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T]] [] [])] 1)
private def h805 : HereWit := (DF 4)
private theorem h805_ok : checkHereWit certSigmaS10Tbl st_273 1 [F] h805 = true := rfl
private def h807 : HereWit := (DF 4)
private theorem h807_ok : checkHereWit certSigmaS10Tbl st_273 1 [F,F] h807 = true := rfl
private def t808 : ShortTree := PF
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_273 1 T [F,F,F] t808 = true := rfl
private def h810 : HereWit := (DF 4)
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_273 1 [F,F,T] h810 = true := rfl
private def t811 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HS (SW 532 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 535 0 2 0 0 [4,0,2,1,3,5,6,7,8]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_273 1 T [F,F,T,F] t811 = true := rfl
private def t812 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_273 1 T [F,F,T,T] t812 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_273 1 T [F,F,T] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_273 1 T [F,F] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t813 : ShortTree := (PL 4 0)
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_273 1 T [F,T] t813 = true := rfl
private def t804 : ShortTree := SN (some h805) t806 t813
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_273 1 T [F] t804 = true := checkShortTree_node_of h805_ok t806_ok t813_ok
private def t814 : ShortTree := (PL 4 0)
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_273 1 T [T] t814 = true := rfl
private def t803 : ShortTree := SN none t804 t814
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_273 1 T [] t803 = true := checkShortTree_node_of rfl t804_ok t814_ok
private theorem st_273_ok : ∃ st mv, certSigmaS10Tbl.get 273 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_273) (mv := MF 1 T (LS (SW 537 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t803) rfl (checkSigmaMove_freeze_of rfl rfl t803_ok)

private def st_274 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F]] [] [])] 1)
private def h817 : HereWit := (DF 7)
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_274 2 [F] h817 = true := rfl
private def t818 : ShortTree := (PL 7 0)
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,F] t818 = true := rfl
private def h820 : HereWit := (DF 7)
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_274 2 [F,T] h820 = true := rfl
private def h822 : HereWit := (DF 7)
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_274 2 [F,T,F] h822 = true := rfl
private def t823 : ShortTree := (PL 7 0)
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,F] t823 = true := rfl
private def h825 : HereWit := (DF 7)
private theorem h825_ok : checkHereWit certSigmaS10Tbl st_274 2 [F,T,F,T] h825 = true := rfl
private def t826 : ShortTree := PF
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,F] t826 = true := rfl
private def h828 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h828_ok : checkHereWit certSigmaS10Tbl st_274 2 [F,T,F,T,T] h828 = true := rfl
private def h830 : HereWit := (DF 7)
private theorem h830_ok : checkHereWit certSigmaS10Tbl st_274 2 [F,T,F,T,T,F] h830 = true := rfl
private def h832 : HereWit := (DF 7)
private theorem h832_ok : checkHereWit certSigmaS10Tbl st_274 2 [F,T,F,T,T,F,F] h832 = true := rfl
private def t833 : ShortTree := PF
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,F,F,F] t833 = true := rfl
private def h835 : HereWit := (DF 7)
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_274 2 [F,T,F,T,T,F,F,T] h835 = true := rfl
private def t836 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)))
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,F,F,T,F] t836 = true := rfl
private def t837 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF)
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,F,F,T,T] t837 = true := rfl
private def t834 : ShortTree := SN (some h835) t836 t837
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,F,F,T] t834 = true := checkShortTree_node_of h835_ok t836_ok t837_ok
private def t831 : ShortTree := SN (some h832) t833 t834
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,F,F] t831 = true := checkShortTree_node_of h832_ok t833_ok t834_ok
private def t838 : ShortTree := PF
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,F,T] t838 = true := rfl
private def t829 : ShortTree := SN (some h830) t831 t838
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,F] t829 = true := checkShortTree_node_of h830_ok t831_ok t838_ok
private def t839 : ShortTree := PF
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T,T] t839 = true := rfl
private def t827 : ShortTree := SN (some h828) t829 t839
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T,T] t827 = true := checkShortTree_node_of h828_ok t829_ok t839_ok
private def t824 : ShortTree := SN (some h825) t826 t827
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F,T] t824 = true := checkShortTree_node_of h825_ok t826_ok t827_ok
private def t821 : ShortTree := SN (some h822) t823 t824
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,F] t821 = true := checkShortTree_node_of h822_ok t823_ok t824_ok
private def t840 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T,T] t840 = true := rfl
private def t819 : ShortTree := SN (some h820) t821 t840
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F,T] t819 = true := checkShortTree_node_of h820_ok t821_ok t840_ok
private def t816 : ShortTree := SN (some h817) t818 t819
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_274 2 T [F] t816 = true := checkShortTree_node_of h817_ok t818_ok t819_ok
private def t841 : ShortTree := (PL 7 0)
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_274 2 T [T] t841 = true := rfl
private def t815 : ShortTree := SN none t816 t841
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_274 2 T [] t815 = true := checkShortTree_node_of rfl t816_ok t841_ok
private theorem st_274_ok : ∃ st mv, certSigmaS10Tbl.get 274 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_274) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t815) rfl (checkSigmaMove_freeze_of rfl rfl t815_ok)

private def sl37 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 275 sl37 = true := rfl

private def st_277 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [] [])] 1)
private def t843 : ShortTree := (PL 7 0)
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_277 2 T [F] t843 = true := rfl
private def h845 : HereWit := (DF 7)
private theorem h845_ok : checkHereWit certSigmaS10Tbl st_277 2 [T] h845 = true := rfl
private def h847 : HereWit := (DF 7)
private theorem h847_ok : checkHereWit certSigmaS10Tbl st_277 2 [T,F] h847 = true := rfl
private def t848 : ShortTree := (PL 7 0)
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,F] t848 = true := rfl
private def h850 : HereWit := (DF 7)
private theorem h850_ok : checkHereWit certSigmaS10Tbl st_277 2 [T,F,T] h850 = true := rfl
private def t851 : ShortTree := PF
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,F] t851 = true := rfl
private def h853 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h853_ok : checkHereWit certSigmaS10Tbl st_277 2 [T,F,T,T] h853 = true := rfl
private def h855 : HereWit := (DF 7)
private theorem h855_ok : checkHereWit certSigmaS10Tbl st_277 2 [T,F,T,T,F] h855 = true := rfl
private def h857 : HereWit := (DF 7)
private theorem h857_ok : checkHereWit certSigmaS10Tbl st_277 2 [T,F,T,T,F,F] h857 = true := rfl
private def t858 : ShortTree := PF
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,F,F,F] t858 = true := rfl
private def h860 : HereWit := (DF 7)
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_277 2 [T,F,T,T,F,F,T] h860 = true := rfl
private def t861 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SL (DF 7)) PF) PF)))
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,F,F,T,F] t861 = true := rfl
private def t862 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 7)) PF)) PF) PF)
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,F,F,T,T] t862 = true := rfl
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,F,F,T] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t856 : ShortTree := SN (some h857) t858 t859
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,F,F] t856 = true := checkShortTree_node_of h857_ok t858_ok t859_ok
private def t863 : ShortTree := PF
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,F,T] t863 = true := rfl
private def t854 : ShortTree := SN (some h855) t856 t863
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,F] t854 = true := checkShortTree_node_of h855_ok t856_ok t863_ok
private def t864 : ShortTree := PF
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T,T] t864 = true := rfl
private def t852 : ShortTree := SN (some h853) t854 t864
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T,T] t852 = true := checkShortTree_node_of h853_ok t854_ok t864_ok
private def t849 : ShortTree := SN (some h850) t851 t852
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F,T] t849 = true := checkShortTree_node_of h850_ok t851_ok t852_ok
private def t846 : ShortTree := SN (some h847) t848 t849
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,F] t846 = true := checkShortTree_node_of h847_ok t848_ok t849_ok
private def t865 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T,T] t865 = true := rfl
private def t844 : ShortTree := SN (some h845) t846 t865
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_277 2 T [T] t844 = true := checkShortTree_node_of h845_ok t846_ok t865_ok
private def t842 : ShortTree := SN none t843 t844
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_277 2 T [] t842 = true := checkShortTree_node_of rfl t843_ok t844_ok
private theorem st_277_ok : ∃ st mv, certSigmaS10Tbl.get 277 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_277) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t842) rfl (checkSigmaMove_freeze_of rfl rfl t842_ok)

private def sl38 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 278 sl38 = true := rfl

private def st_280 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T]] [] [])] 1)
private def t867 : ShortTree := (PR 7 0)
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F] t867 = true := rfl
private def h869 : HereWit := (DF 7)
private theorem h869_ok : checkHereWit certSigmaS10Tbl st_280 2 [T] h869 = true := rfl
private def t870 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) (PR 7 0)) PF))) (PR 7 0))
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F,T] t870 = true := rfl
private def h872 : HereWit := (DF 7)
private theorem h872_ok : checkHereWit certSigmaS10Tbl st_280 2 [T,T] h872 = true := rfl
private def h874 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h874_ok : checkHereWit certSigmaS10Tbl st_280 2 [F,T,T] h874 = true := rfl
private def t875 : ShortTree := (PR 7 0)
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F,F,T,T] t875 = true := rfl
private def h877 : HereWit := (DF 7)
private theorem h877_ok : checkHereWit certSigmaS10Tbl st_280 2 [T,F,T,T] h877 = true := rfl
private def h879 : HereWit := (DF 7)
private theorem h879_ok : checkHereWit certSigmaS10Tbl st_280 2 [F,T,F,T,T] h879 = true := rfl
private def h881 : HereWit := (DF 7)
private theorem h881_ok : checkHereWit certSigmaS10Tbl st_280 2 [F,F,T,F,T,T] h881 = true := rfl
private def t882 : ShortTree := PF
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F,F,F,T,F,T,T] t882 = true := rfl
private def h884 : HereWit := (DF 7)
private theorem h884_ok : checkHereWit certSigmaS10Tbl st_280 2 [T,F,F,T,F,T,T] h884 = true := rfl
private def t885 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) PF)
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F,T,F,F,T,F,T,T] t885 = true := rfl
private def t886 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF)
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T,T,F,F,T,F,T,T] t886 = true := rfl
private def t883 : ShortTree := SN (some h884) t885 t886
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T,F,F,T,F,T,T] t883 = true := checkShortTree_node_of h884_ok t885_ok t886_ok
private def t880 : ShortTree := SN (some h881) t882 t883
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F,F,T,F,T,T] t880 = true := checkShortTree_node_of h881_ok t882_ok t883_ok
private def t887 : ShortTree := PF
private theorem t887_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T,F,T,F,T,T] t887 = true := rfl
private def t878 : ShortTree := SN (some h879) t880 t887
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F,T,F,T,T] t878 = true := checkShortTree_node_of h879_ok t880_ok t887_ok
private def t888 : ShortTree := PF
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T,T,F,T,T] t888 = true := rfl
private def t876 : ShortTree := SN (some h877) t878 t888
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T,F,T,T] t876 = true := checkShortTree_node_of h877_ok t878_ok t888_ok
private def t873 : ShortTree := SN (some h874) t875 t876
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_280 2 F [F,T,T] t873 = true := checkShortTree_node_of h874_ok t875_ok t876_ok
private def t889 : ShortTree := PF
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T,T,T] t889 = true := rfl
private def t871 : ShortTree := SN (some h872) t873 t889
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T,T] t871 = true := checkShortTree_node_of h872_ok t873_ok t889_ok
private def t868 : ShortTree := SN (some h869) t870 t871
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_280 2 F [T] t868 = true := checkShortTree_node_of h869_ok t870_ok t871_ok
private def t866 : ShortTree := SN none t867 t868
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_280 2 F [] t866 = true := checkShortTree_node_of rfl t867_ok t868_ok
private theorem st_280_ok : ∃ st mv, certSigmaS10Tbl.get 280 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_280) (mv := MF 2 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t866) rfl (checkSigmaMove_freeze_of rfl rfl t866_ok)

private def sl39 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 281 sl39 = true := rfl

private def st_283 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F]] [] [])] 1)
private def t891 : ShortTree := (PL 7 0)
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_283 2 T [F] t891 = true := rfl
private def h893 : HereWit := (DF 7)
private theorem h893_ok : checkHereWit certSigmaS10Tbl st_283 2 [T] h893 = true := rfl
private def t894 : ShortTree := (PL 7 0)
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,F] t894 = true := rfl
private def h896 : HereWit := (DF 7)
private theorem h896_ok : checkHereWit certSigmaS10Tbl st_283 2 [T,T] h896 = true := rfl
private def h898 : HereWit := (DF 7)
private theorem h898_ok : checkHereWit certSigmaS10Tbl st_283 2 [T,T,F] h898 = true := rfl
private def h900 : HereWit := (DF 7)
private theorem h900_ok : checkHereWit certSigmaS10Tbl st_283 2 [T,T,F,F] h900 = true := rfl
private def t901 : ShortTree := PF
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,F,F,F] t901 = true := rfl
private def h903 : HereWit := (DF 7)
private theorem h903_ok : checkHereWit certSigmaS10Tbl st_283 2 [T,T,F,F,T] h903 = true := rfl
private def t904 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF) PF)))
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,F,F,T,F] t904 = true := rfl
private def t905 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,F,F,T,T] t905 = true := rfl
private def t902 : ShortTree := SN (some h903) t904 t905
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,F,F,T] t902 = true := checkShortTree_node_of h903_ok t904_ok t905_ok
private def t899 : ShortTree := SN (some h900) t901 t902
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,F,F] t899 = true := checkShortTree_node_of h900_ok t901_ok t902_ok
private def t906 : ShortTree := PF
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,F,T] t906 = true := rfl
private def t897 : ShortTree := SN (some h898) t899 t906
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,F] t897 = true := checkShortTree_node_of h898_ok t899_ok t906_ok
private def t907 : ShortTree := PF
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T,T] t907 = true := rfl
private def t895 : ShortTree := SN (some h896) t897 t907
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T,T] t895 = true := checkShortTree_node_of h896_ok t897_ok t907_ok
private def t892 : ShortTree := SN (some h893) t894 t895
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_283 2 T [T] t892 = true := checkShortTree_node_of h893_ok t894_ok t895_ok
private def t890 : ShortTree := SN none t891 t892
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_283 2 T [] t890 = true := checkShortTree_node_of rfl t891_ok t892_ok
private theorem st_283_ok : ∃ st mv, certSigmaS10Tbl.get 283 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_283) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t890) rfl (checkSigmaMove_freeze_of rfl rfl t890_ok)

private def sl40 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 284 sl40 = true := rfl

private def st_285 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] [])] 1)
private def t909 : ShortTree := (PL 7 0)
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_285 2 T [F] t909 = true := rfl
private def h911 : HereWit := (DF 7)
private theorem h911_ok : checkHereWit certSigmaS10Tbl st_285 2 [T] h911 = true := rfl
private def h913 : HereWit := (DF 7)
private theorem h913_ok : checkHereWit certSigmaS10Tbl st_285 2 [T,F] h913 = true := rfl
private def h915 : HereWit := (DF 7)
private theorem h915_ok : checkHereWit certSigmaS10Tbl st_285 2 [T,F,F] h915 = true := rfl
private def t916 : ShortTree := PF
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,F,F] t916 = true := rfl
private def h918 : HereWit := (DF 7)
private theorem h918_ok : checkHereWit certSigmaS10Tbl st_285 2 [T,F,F,T] h918 = true := rfl
private def h920 : HereWit := (DF 7)
private theorem h920_ok : checkHereWit certSigmaS10Tbl st_285 2 [T,F,F,T,F] h920 = true := rfl
private def t921 : ShortTree := (PL 7 0)
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,F,T,F,F] t921 = true := rfl
private def t922 : ShortTree := (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t922_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,F,T,F,T] t922 = true := rfl
private def t919 : ShortTree := SN (some h920) t921 t922
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,F,T,F] t919 = true := checkShortTree_node_of h920_ok t921_ok t922_ok
private def t923 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,F,T,T] t923 = true := rfl
private def t917 : ShortTree := SN (some h918) t919 t923
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,F,T] t917 = true := checkShortTree_node_of h918_ok t919_ok t923_ok
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,F] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def t924 : ShortTree := (PL 7 0)
private theorem t924_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F,T] t924 = true := rfl
private def t912 : ShortTree := SN (some h913) t914 t924
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,F] t912 = true := checkShortTree_node_of h913_ok t914_ok t924_ok
private def t925 : ShortTree := (PL 7 0)
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T,T] t925 = true := rfl
private def t910 : ShortTree := SN (some h911) t912 t925
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_285 2 T [T] t910 = true := checkShortTree_node_of h911_ok t912_ok t925_ok
private def t908 : ShortTree := SN none t909 t910
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_285 2 T [] t908 = true := checkShortTree_node_of rfl t909_ok t910_ok
private theorem st_285_ok : ∃ st mv, certSigmaS10Tbl.get 285 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_285) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t908) rfl (checkSigmaMove_freeze_of rfl rfl t908_ok)

private def sl41 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 286 sl41 = true := rfl

private def st_287 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T]] [] [])] 1)
private def t926 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_287 1 T [] t926 = true := rfl
private theorem st_287_ok : ∃ st mv, certSigmaS10Tbl.get 287 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_287) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t926) rfl (checkSigmaMove_freeze_of rfl rfl t926_ok)

private def st_288 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [])] 1)
private def t927 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_288 1 T [] t927 = true := rfl
private theorem st_288_ok : ∃ st mv, certSigmaS10Tbl.get 288 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_288) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t927) rfl (checkSigmaMove_freeze_of rfl rfl t927_ok)

private def st_289 : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T] [F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T]] [] [])] 1)
private def lst_289 : SState := ⟨st_289.frags, setBit4 st_289.lmask 2⟩
private def d928_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 0 [(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]
private theorem d928_tl_ok : checkDesubChildren certSigmaS10Tbl lst_289 A0 0 F 4 d928_tl = true := rfl
private def d929 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d929_ok : checkDesubTree certSigmaS10Tbl lst_289 (A0.setP 0 3) d929 = true := rfl
private def d928_l3 : List DesubTree := d929 :: d928_tl
private theorem d928_l3_ok : checkDesubChildren certSigmaS10Tbl lst_289 A0 0 F 3 d928_l3 = true := checkDesubChildren_cons_of d929_ok d928_tl_ok
private def d930 : DesubTree := (DR 0)
private theorem d930_ok : checkDesubTree certSigmaS10Tbl lst_289 (A0.setP 0 2) d930 = true := rfl
private def d928_l2 : List DesubTree := d930 :: d928_l3
private theorem d928_l2_ok : checkDesubChildren certSigmaS10Tbl lst_289 A0 0 F 2 d928_l2 = true := checkDesubChildren_cons_of d930_ok d928_l3_ok
private def d931_tl : List DesubTree := [(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d931_tl_ok : checkDesubChildren certSigmaS10Tbl lst_289 (A0.setP 0 1) 0 T 5 d931_tl = true := rfl
private def d932 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d932_ok : checkDesubTree certSigmaS10Tbl lst_289 ((A0.setP 0 1).setS 0 4) d932 = true := rfl
private def d931_l4 : List DesubTree := d932 :: d931_tl
private theorem d931_l4_ok : checkDesubChildren certSigmaS10Tbl lst_289 (A0.setP 0 1) 0 T 4 d931_l4 = true := checkDesubChildren_cons_of d932_ok d931_tl_ok
private def d933 : DesubTree := (DL 0)
private theorem d933_ok : checkDesubTree certSigmaS10Tbl lst_289 ((A0.setP 0 1).setS 0 3) d933 = true := rfl
private def d931_l3 : List DesubTree := d933 :: d931_l4
private theorem d931_l3_ok : checkDesubChildren certSigmaS10Tbl lst_289 (A0.setP 0 1) 0 T 3 d931_l3 = true := checkDesubChildren_cons_of d933_ok d931_l4_ok
private def d934 : DesubTree := (DL 0)
private theorem d934_ok : checkDesubTree certSigmaS10Tbl lst_289 ((A0.setP 0 1).setS 0 2) d934 = true := rfl
private def d931_l2 : List DesubTree := d934 :: d931_l3
private theorem d931_l2_ok : checkDesubChildren certSigmaS10Tbl lst_289 (A0.setP 0 1) 0 T 2 d931_l2 = true := checkDesubChildren_cons_of d934_ok d931_l3_ok
private def d935 : DesubTree := (DL 0)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl lst_289 ((A0.setP 0 1).setS 0 1) d935 = true := rfl
private def d931_l1 : List DesubTree := d935 :: d931_l2
private theorem d931_l1_ok : checkDesubChildren certSigmaS10Tbl lst_289 (A0.setP 0 1) 0 T 1 d931_l1 = true := checkDesubChildren_cons_of d935_ok d931_l2_ok
private def d936 : DesubTree := (DG 1 0)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl lst_289 ((A0.setP 0 1).setS 0 0) d936 = true := rfl
private def d931_l0 : List DesubTree := d936 :: d931_l1
private theorem d931_l0_ok : checkDesubChildren certSigmaS10Tbl lst_289 (A0.setP 0 1) 0 T 0 d931_l0 = true := checkDesubChildren_cons_of d936_ok d931_l1_ok
private def d931 : DesubTree := BS 0 d931_l0
private theorem d931_ok : checkDesubTree certSigmaS10Tbl lst_289 (A0.setP 0 1) d931 = true := checkDesubTree_branchS_of rfl d931_l0_ok
private def d928_l1 : List DesubTree := d931 :: d928_l2
private theorem d928_l1_ok : checkDesubChildren certSigmaS10Tbl lst_289 A0 0 F 1 d928_l1 = true := checkDesubChildren_cons_of d931_ok d928_l2_ok
private def d937 : DesubTree := (DR 0)
private theorem d937_ok : checkDesubTree certSigmaS10Tbl lst_289 (A0.setP 0 0) d937 = true := rfl
private def d928_l0 : List DesubTree := d937 :: d928_l1
private theorem d928_l0_ok : checkDesubChildren certSigmaS10Tbl lst_289 A0 0 F 0 d928_l0 = true := checkDesubChildren_cons_of d937_ok d928_l1_ok
private def d928 : DesubTree := BP 0 d928_l0
private theorem d928_ok : checkDesubTree certSigmaS10Tbl lst_289 A0 d928 = true := checkDesubTree_branchP_of rfl d928_l0_ok
private def h940 : HereWit := (HS (SW 1279 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h940_ok : checkHereWit certSigmaS10Tbl st_289 2 [F] h940 = true := rfl
private def t941 : ShortTree := (PR 7 0)
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F] t941 = true := rfl
private def h943_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] []),(SF [1] [] [T,F] [T,F])] 1)
private def d944 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d944_ok : checkDesubTree certSigmaS10Tbl h943_st A0 d944 = true := rfl
private def h943 : HereWit := HD d944
private theorem h943_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F] h943 = true := checkHereWit_deadDesub_of (st' := h943_st) rfl d944_ok
private def h946 : HereWit := (DF 7)
private theorem h946_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,F] h946 = true := rfl
private def h948 : HereWit := (DF 7)
private theorem h948_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,F,T,F] h948 = true := rfl
private def t949 : ShortTree := PF
private theorem t949_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,F,T,F] t949 = true := rfl
private def h951_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F])] 1)
private def d952 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d952_ok : checkDesubTree certSigmaS10Tbl h951_st A0 d952 = true := rfl
private def h951 : HereWit := HD d952
private theorem h951_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F,F,T,F] h951 = true := checkHereWit_deadDesub_of (st' := h951_st) rfl d952_ok
private def t953 : ShortTree := (PR 7 0)
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F,F,T,F] t953 = true := rfl
private def h955 : HereWit := (DF 7)
private theorem h955_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,T,F,F,T,F] h955 = true := rfl
private def h957 : HereWit := (DF 7)
private theorem h957_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,T,F,F,T,F] h957 = true := rfl
private def h959 : HereWit := (DF 9)
private theorem h959_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,F,T,T,F,F,T,F] h959 = true := rfl
private def t960 : ShortTree := PF
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,F,T,T,F,F,T,F] t960 = true := rfl
private def h962 : HereWit := (DF 9)
private theorem h962_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F,F,T,T,F,F,T,F] h962 = true := rfl
private def t963 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF)
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F,F,T,T,F,F,T,F] t963 = true := rfl
private def h965 : HereWit := (DF 7)
private theorem h965_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,T,F,F,T,T,F,F,T,F] h965 = true := rfl
private def h967_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F])] 1)
private def d968 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d968_ok : checkDesubTree certSigmaS10Tbl h967_st A0 d968 = true := rfl
private def h967 : HereWit := HD d968
private theorem h967_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,T,F,F,T,T,F,F,T,F] h967 = true := checkHereWit_deadDesub_of (st' := h967_st) rfl d968_ok
private def t969 : ShortTree := PF
private theorem t969_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,T,F,F,T,T,F,F,T,F] t969 = true := rfl
private def t970 : ShortTree := (SL (DF 7))
private theorem t970_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,T,F,F,T,T,F,F,T,F] t970 = true := rfl
private def t966 : ShortTree := SN (some h967) t969 t970
private theorem t966_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,T,F,F,T,T,F,F,T,F] t966 = true := checkShortTree_node_of h967_ok t969_ok t970_ok
private def t971 : ShortTree := PF
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,T,F,F,T,T,F,F,T,F] t971 = true := rfl
private def t964 : ShortTree := SN (some h965) t966 t971
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F,F,T,T,F,F,T,F] t964 = true := checkShortTree_node_of h965_ok t966_ok t971_ok
private def t961 : ShortTree := SN (some h962) t963 t964
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,F,T,T,F,F,T,F] t961 = true := checkShortTree_node_of h962_ok t963_ok t964_ok
private def t958 : ShortTree := SN (some h959) t960 t961
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,T,F,F,T,F] t958 = true := checkShortTree_node_of h959_ok t960_ok t961_ok
private def t972 : ShortTree := (PR 7 0)
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,T,F,F,T,F] t972 = true := rfl
private def t956 : ShortTree := SN (some h957) t958 t972
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,T,F,F,T,F] t956 = true := checkShortTree_node_of h957_ok t958_ok t972_ok
private def t973 : ShortTree := PF
private theorem t973_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,T,F,F,T,F] t973 = true := rfl
private def t954 : ShortTree := SN (some h955) t956 t973
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F,F,T,F] t954 = true := checkShortTree_node_of h955_ok t956_ok t973_ok
private def t950 : ShortTree := SN (some h951) t953 t954
private theorem t950_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,F,T,F] t950 = true := checkShortTree_node_of h951_ok t953_ok t954_ok
private def t947 : ShortTree := SN (some h948) t949 t950
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,F] t947 = true := checkShortTree_node_of h948_ok t949_ok t950_ok
private def t974 : ShortTree := PF
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,F] t974 = true := rfl
private def t945 : ShortTree := SN (some h946) t947 t974
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F] t945 = true := checkShortTree_node_of h946_ok t947_ok t974_ok
private def h976 : HereWit := (DF 7)
private theorem h976_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,T,F] h976 = true := rfl
private def h978_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F]] [] []),(SF [1] [] [F,T,T,F] [F,T,T,F])] 1)
private def d979 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d979_ok : checkDesubTree certSigmaS10Tbl h978_st A0 d979 = true := rfl
private def h978 : HereWit := HD d979
private theorem h978_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,T,F] h978 = true := checkHereWit_deadDesub_of (st' := h978_st) rfl d979_ok
private def h981_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F]] [] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T,F])] 1)
private def d982 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d982_ok : checkDesubTree certSigmaS10Tbl h981_st A0 d982 = true := rfl
private def h981 : HereWit := HD d982
private theorem h981_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,F,T,T,F] h981 = true := checkHereWit_deadDesub_of (st' := h981_st) rfl d982_ok
private def t983 : ShortTree := PF
private theorem t983_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,F,T,T,F] t983 = true := rfl
private def h985 : HereWit := (DF 9)
private theorem h985_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F,F,T,T,F] h985 = true := rfl
private def t986 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF)
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F,F,T,T,F] t986 = true := rfl
private def h988 : HereWit := (DF 7)
private theorem h988_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,T,F,F,T,T,F] h988 = true := rfl
private def h990 : HereWit := (DF 9)
private theorem h990_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,T,F,F,T,T,F] h990 = true := rfl
private def t991 : ShortTree := PF
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,T,F,F,T,T,F] t991 = true := rfl
private def h993 : HereWit := (DF 7)
private theorem h993_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F,T,T,F,F,T,T,F] h993 = true := rfl
private def h995 : HereWit := (DF 7)
private theorem h995_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,F,T,T,F,F,T,T,F] h995 = true := rfl
private def h997_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F])] 1)
private def d998 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d998_ok : checkDesubTree certSigmaS10Tbl h997_st A0 d998 = true := rfl
private def h997 : HereWit := HD d998
private theorem h997_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,F,T,F,T,T,F,F,T,T,F] h997 = true := checkHereWit_deadDesub_of (st' := h997_st) rfl d998_ok
private def t999 : ShortTree := PF
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,F,T,F,T,T,F,F,T,T,F] t999 = true := rfl
private def t1000 : ShortTree := (SL (DF 9))
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,F,T,F,T,T,F,F,T,T,F] t1000 = true := rfl
private def t996 : ShortTree := SN (some h997) t999 t1000
private theorem t996_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,F,T,T,F,F,T,T,F] t996 = true := checkShortTree_node_of h997_ok t999_ok t1000_ok
private def t1001 : ShortTree := PF
private theorem t1001_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,F,T,T,F,F,T,T,F] t1001 = true := rfl
private def t994 : ShortTree := SN (some h995) t996 t1001
private theorem t994_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F,T,T,F,F,T,T,F] t994 = true := checkShortTree_node_of h995_ok t996_ok t1001_ok
private def t1002 : ShortTree := PF
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F,T,T,F,F,T,T,F] t1002 = true := rfl
private def t992 : ShortTree := SN (some h993) t994 t1002
private theorem t992_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,T,F,F,T,T,F] t992 = true := checkShortTree_node_of h993_ok t994_ok t1002_ok
private def t989 : ShortTree := SN (some h990) t991 t992
private theorem t989_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,T,F,F,T,T,F] t989 = true := checkShortTree_node_of h990_ok t991_ok t992_ok
private def t1003 : ShortTree := PF
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,T,F,F,T,T,F] t1003 = true := rfl
private def t987 : ShortTree := SN (some h988) t989 t1003
private theorem t987_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F,F,T,T,F] t987 = true := checkShortTree_node_of h988_ok t989_ok t1003_ok
private def t984 : ShortTree := SN (some h985) t986 t987
private theorem t984_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,F,T,T,F] t984 = true := checkShortTree_node_of h985_ok t986_ok t987_ok
private def t980 : ShortTree := SN (some h981) t983 t984
private theorem t980_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,T,F] t980 = true := checkShortTree_node_of h981_ok t983_ok t984_ok
private def t1004 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) PF) PF)
private theorem t1004_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,T,F] t1004 = true := rfl
private def t977 : ShortTree := SN (some h978) t980 t1004
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,T,F] t977 = true := checkShortTree_node_of h978_ok t980_ok t1004_ok
private def t1005 : ShortTree := PF
private theorem t1005_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,T,F] t1005 = true := rfl
private def t975 : ShortTree := SN (some h976) t977 t1005
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F] t975 = true := checkShortTree_node_of h976_ok t977_ok t1005_ok
private def t942 : ShortTree := SN (some h943) t945 t975
private theorem t942_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F] t942 = true := checkShortTree_node_of h943_ok t945_ok t975_ok
private def t939 : ShortTree := SN (some h940) t941 t942
private theorem t939_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F] t939 = true := checkShortTree_node_of h940_ok t941_ok t942_ok
private def h1007 : HereWit := (DF 7)
private theorem h1007_ok : checkHereWit certSigmaS10Tbl st_289 2 [T] h1007 = true := rfl
private def h1009 : HereWit := (DF 7)
private theorem h1009_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T] h1009 = true := rfl
private def h1011 : HereWit := (DF 9)
private theorem h1011_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,F,T] h1011 = true := rfl
private def t1012 : ShortTree := PF
private theorem t1012_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,F,T] t1012 = true := rfl
private def h1014_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T]] [] []),(SF [1] [] [T,F,F,T] [T,F,F,T])] 1)
private def d1015 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl h1014_st A0 d1015 = true := rfl
private def h1014 : HereWit := HD d1015
private theorem h1014_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F,F,T] h1014 = true := checkHereWit_deadDesub_of (st' := h1014_st) rfl d1015_ok
private def h1017 : HereWit := (DF 7)
private theorem h1017_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,F,F,T] h1017 = true := rfl
private def h1019 : HereWit := (DF 7)
private theorem h1019_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,F,T,F,F,T] h1019 = true := rfl
private def t1020 : ShortTree := PF
private theorem t1020_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,F,T,F,F,T] t1020 = true := rfl
private def h1022 : HereWit := (DF 9)
private theorem h1022_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F,F,T,F,F,T] h1022 = true := rfl
private def t1023 : ShortTree := PF
private theorem t1023_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F,F,T,F,F,T] t1023 = true := rfl
private def h1025 : HereWit := (DF 7)
private theorem h1025_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,T,F,F,T,F,F,T] h1025 = true := rfl
private def h1027 : HereWit := (DF 7)
private theorem h1027_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,T,T,F,F,T,F,F,T] h1027 = true := rfl
private def h1029 : HereWit := (DF 9)
private theorem h1029_ok : checkHereWit certSigmaS10Tbl st_289 2 [F,F,T,T,F,F,T,F,F,T] h1029 = true := rfl
private def t1030 : ShortTree := PF
private theorem t1030_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,F,T,T,F,F,T,F,F,T] t1030 = true := rfl
private def h1032_st : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T])] 1)
private def d1033 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d1033_ok : checkDesubTree certSigmaS10Tbl h1032_st A0 d1033 = true := rfl
private def h1032 : HereWit := HD d1033
private theorem h1032_ok : checkHereWit certSigmaS10Tbl st_289 2 [T,F,F,T,T,F,F,T,F,F,T] h1032 = true := checkHereWit_deadDesub_of (st' := h1032_st) rfl d1033_ok
private def t1034 : ShortTree := (SL (DF 7))
private theorem t1034_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F,F,T,T,F,F,T,F,F,T] t1034 = true := rfl
private def t1035 : ShortTree := (SL (DF 7))
private theorem t1035_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F,F,T,T,F,F,T,F,F,T] t1035 = true := rfl
private def t1031 : ShortTree := SN (some h1032) t1034 t1035
private theorem t1031_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,F,T,T,F,F,T,F,F,T] t1031 = true := checkShortTree_node_of h1032_ok t1034_ok t1035_ok
private def t1028 : ShortTree := SN (some h1029) t1030 t1031
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,T,F,F,T,F,F,T] t1028 = true := checkShortTree_node_of h1029_ok t1030_ok t1031_ok
private def t1036 : ShortTree := PF
private theorem t1036_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,T,F,F,T,F,F,T] t1036 = true := rfl
private def t1026 : ShortTree := SN (some h1027) t1028 t1036
private theorem t1026_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,T,F,F,T,F,F,T] t1026 = true := checkShortTree_node_of h1027_ok t1028_ok t1036_ok
private def t1037 : ShortTree := PF
private theorem t1037_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,T,F,F,T,F,F,T] t1037 = true := rfl
private def t1024 : ShortTree := SN (some h1025) t1026 t1037
private theorem t1024_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F,F,T,F,F,T] t1024 = true := checkShortTree_node_of h1025_ok t1026_ok t1037_ok
private def t1021 : ShortTree := SN (some h1022) t1023 t1024
private theorem t1021_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,F,T,F,F,T] t1021 = true := checkShortTree_node_of h1022_ok t1023_ok t1024_ok
private def t1018 : ShortTree := SN (some h1019) t1020 t1021
private theorem t1018_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T,F,F,T] t1018 = true := checkShortTree_node_of h1019_ok t1020_ok t1021_ok
private def t1038 : ShortTree := PF
private theorem t1038_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T,F,F,T] t1038 = true := rfl
private def t1016 : ShortTree := SN (some h1017) t1018 t1038
private theorem t1016_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T,F,F,T] t1016 = true := checkShortTree_node_of h1017_ok t1018_ok t1038_ok
private def t1039 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (PR 7 0))) PF) PF)) PF)
private theorem t1039_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T,F,F,T] t1039 = true := rfl
private def t1013 : ShortTree := SN (some h1014) t1016 t1039
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,F,T] t1013 = true := checkShortTree_node_of h1014_ok t1016_ok t1039_ok
private def t1010 : ShortTree := SN (some h1011) t1012 t1013
private theorem t1010_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,F,T] t1010 = true := checkShortTree_node_of h1011_ok t1012_ok t1013_ok
private def t1040 : ShortTree := (PR 7 0)
private theorem t1040_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,F,T] t1040 = true := rfl
private def t1008 : ShortTree := SN (some h1009) t1010 t1040
private theorem t1008_ok : checkShortTree certSigmaS10Tbl st_289 2 F [F,T] t1008 = true := checkShortTree_node_of h1009_ok t1010_ok t1040_ok
private def t1041 : ShortTree := (PR 7 0)
private theorem t1041_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T,T] t1041 = true := rfl
private def t1006 : ShortTree := SN (some h1007) t1008 t1041
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_289 2 F [T] t1006 = true := checkShortTree_node_of h1007_ok t1008_ok t1041_ok
private def t938 : ShortTree := SN none t939 t1006
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_289 2 F [] t938 = true := checkShortTree_node_of rfl t939_ok t1006_ok
private theorem st_289_ok : ∃ st mv, certSigmaS10Tbl.get 289 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_289) (mv := MF 2 F (LD d928) t938) rfl (checkSigmaMove_freeze_of rfl d928_ok t938_ok)

private def sl42 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (HS (SW 538 1 0 0 0 [0,1,2,3,4]))) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS10Tbl 290 sl42 = true := rfl

private def sl43 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS10Tbl 291 sl43 = true := rfl

private def sl44 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (PL 1 0)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS10Tbl 292 sl44 = true := rfl

private def sl45 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (PL 1 0)))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS10Tbl 293 sl45 = true := rfl

private def st_294 : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0] [] [T,F,F,T] [T,F,F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1] [] [T,F,F,T] [T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T]] [] [])] 0)
private def t1043 : ShortTree := (SN (some (DF 1)) (PR 0 0) (PR 1 0))
private theorem t1043_ok : checkShortTree certSigmaS10Tbl st_294 0 F [F] t1043 = true := rfl
private def h1045 : HereWit := (DF 0)
private theorem h1045_ok : checkHereWit certSigmaS10Tbl st_294 0 [T] h1045 = true := rfl
private def h1047 : HereWit := (DF 0)
private theorem h1047_ok : checkHereWit certSigmaS10Tbl st_294 0 [F,T] h1047 = true := rfl
private def h1049 : HereWit := (DF 2)
private theorem h1049_ok : checkHereWit certSigmaS10Tbl st_294 0 [F,F,T] h1049 = true := rfl
private def t1050 : ShortTree := PF
private theorem t1050_ok : checkShortTree certSigmaS10Tbl st_294 0 F [F,F,F,T] t1050 = true := rfl
private def h1052 : HereWit := (DF 1)
private theorem h1052_ok : checkHereWit certSigmaS10Tbl st_294 0 [T,F,F,T] h1052 = true := rfl
private def t1053 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t1053_ok : checkShortTree certSigmaS10Tbl st_294 0 F [F,T,F,F,T] t1053 = true := rfl
private def t1054 : ShortTree := (SN (some (DF 0)) (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t1054_ok : checkShortTree certSigmaS10Tbl st_294 0 F [T,T,F,F,T] t1054 = true := rfl
private def t1051 : ShortTree := SN (some h1052) t1053 t1054
private theorem t1051_ok : checkShortTree certSigmaS10Tbl st_294 0 F [T,F,F,T] t1051 = true := checkShortTree_node_of h1052_ok t1053_ok t1054_ok
private def t1048 : ShortTree := SN (some h1049) t1050 t1051
private theorem t1048_ok : checkShortTree certSigmaS10Tbl st_294 0 F [F,F,T] t1048 = true := checkShortTree_node_of h1049_ok t1050_ok t1051_ok
private def t1055 : ShortTree := (PR 0 0)
private theorem t1055_ok : checkShortTree certSigmaS10Tbl st_294 0 F [T,F,T] t1055 = true := rfl
private def t1046 : ShortTree := SN (some h1047) t1048 t1055
private theorem t1046_ok : checkShortTree certSigmaS10Tbl st_294 0 F [F,T] t1046 = true := checkShortTree_node_of h1047_ok t1048_ok t1055_ok
private def t1056 : ShortTree := (PR 0 0)
private theorem t1056_ok : checkShortTree certSigmaS10Tbl st_294 0 F [T,T] t1056 = true := rfl
private def t1044 : ShortTree := SN (some h1045) t1046 t1056
private theorem t1044_ok : checkShortTree certSigmaS10Tbl st_294 0 F [T] t1044 = true := checkShortTree_node_of h1045_ok t1046_ok t1056_ok
private def t1042 : ShortTree := SN none t1043 t1044
private theorem t1042_ok : checkShortTree certSigmaS10Tbl st_294 0 F [] t1042 = true := checkShortTree_node_of rfl t1043_ok t1044_ok
private theorem st_294_ok : ∃ st mv, certSigmaS10Tbl.get 294 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_294) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 1),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) t1042) rfl (checkSigmaMove_freeze_of rfl rfl t1042_ok)

theorem sigmaS10P3_ok :
    ∀ i, 177 ≤ i → i < 295 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 238
  · 
    by_cases h1 : i < 212
    · 
      by_cases h2 : i < 193
      · 
        by_cases h3 : i < 185
        · 
          by_cases h4 : i < 179
          · 
            by_cases h5 : i < 178
            · exact (by omega : 177 = i) ▸ st_177_ok
            · exact (by omega : 178 = i) ▸ st_178_ok
          · 
            by_cases h6 : i < 181
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 181; omega)
            · 
              by_cases h7 : i < 183
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 183; omega)
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 185; omega)
        · 
          by_cases h8 : i < 188
          · 
            by_cases h9 : i < 186
            · exact (by omega : 185 = i) ▸ st_185_ok
            · 
              by_cases h10 : i < 187
              · exact (by omega : 186 = i) ▸ st_186_ok
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 188; omega)
          · 
            by_cases h11 : i < 189
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 189; omega)
            · 
              by_cases h12 : i < 190
              · exact (by omega : 189 = i) ▸ st_189_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 193; omega)
      · 
        by_cases h13 : i < 203
        · 
          by_cases h14 : i < 199
          · 
            by_cases h15 : i < 194
            · exact (by omega : 193 = i) ▸ st_193_ok
            · 
              by_cases h16 : i < 196
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 196; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 199; omega)
          · 
            by_cases h17 : i < 201
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 201; omega)
            · 
              by_cases h18 : i < 202
              · exact (by omega : 201 = i) ▸ st_201_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 203; omega)
        · 
          by_cases h19 : i < 207
          · 
            by_cases h20 : i < 204
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 204; omega)
            · 
              by_cases h21 : i < 205
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 205; omega)
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 207; omega)
          · 
            by_cases h22 : i < 208
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 208; omega)
            · 
              by_cases h23 : i < 209
              · exact (by omega : 208 = i) ▸ st_208_ok
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 212; omega)
    · 
      by_cases h24 : i < 225
      · 
        by_cases h25 : i < 219
        · 
          by_cases h26 : i < 214
          · 
            by_cases h27 : i < 213
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 213; omega)
            · exact (by omega : 213 = i) ▸ st_213_ok
          · 
            by_cases h28 : i < 216
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 216; omega)
            · 
              by_cases h29 : i < 217
              · exact (by omega : 216 = i) ▸ st_216_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 219; omega)
        · 
          by_cases h30 : i < 222
          · 
            by_cases h31 : i < 220
            · exact (by omega : 219 = i) ▸ st_219_ok
            · 
              by_cases h32 : i < 221
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 221; omega)
              · exact (by omega : 221 = i) ▸ st_221_ok
          · 
            by_cases h33 : i < 223
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 223; omega)
            · 
              by_cases h34 : i < 224
              · exact (by omega : 223 = i) ▸ st_223_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 225; omega)
      · 
        by_cases h35 : i < 232
        · 
          by_cases h36 : i < 228
          · 
            by_cases h37 : i < 226
            · exact (by omega : 225 = i) ▸ st_225_ok
            · 
              by_cases h38 : i < 227
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 227; omega)
              · exact (by omega : 227 = i) ▸ st_227_ok
          · 
            by_cases h39 : i < 229
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 229; omega)
            · 
              by_cases h40 : i < 230
              · exact (by omega : 229 = i) ▸ st_229_ok
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 232; omega)
        · 
          by_cases h41 : i < 235
          · 
            by_cases h42 : i < 233
            · exact (by omega : 232 = i) ▸ st_232_ok
            · 
              by_cases h43 : i < 234
              · exact (by omega : 233 = i) ▸ st_233_ok
              · exact (by omega : 234 = i) ▸ st_234_ok
          · 
            by_cases h44 : i < 236
            · exact (by omega : 235 = i) ▸ st_235_ok
            · 
              by_cases h45 : i < 237
              · exact (by omega : 236 = i) ▸ st_236_ok
              · exact (by omega : 237 = i) ▸ st_237_ok
  · 
    by_cases h46 : i < 268
    · 
      by_cases h47 : i < 254
      · 
        by_cases h48 : i < 245
        · 
          by_cases h49 : i < 241
          · 
            by_cases h50 : i < 240
            · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 240; omega)
            · exact (by omega : 240 = i) ▸ st_240_ok
          · 
            by_cases h51 : i < 242
            · exact (by omega : 241 = i) ▸ st_241_ok
            · 
              by_cases h52 : i < 243
              · exact (by omega : 242 = i) ▸ st_242_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 245; omega)
        · 
          by_cases h53 : i < 250
          · 
            by_cases h54 : i < 246
            · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 246; omega)
            · 
              by_cases h55 : i < 247
              · exact (by omega : 246 = i) ▸ st_246_ok
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 250; omega)
          · 
            by_cases h56 : i < 251
            · exact (by omega : 250 = i) ▸ st_250_ok
            · 
              by_cases h57 : i < 253
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 253; omega)
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 254; omega)
      · 
        by_cases h58 : i < 260
        · 
          by_cases h59 : i < 257
          · 
            by_cases h60 : i < 255
            · exact (by omega : 254 = i) ▸ st_254_ok
            · 
              by_cases h61 : i < 256
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 256; omega)
              · exact (by omega : 256 = i) ▸ st_256_ok
          · 
            by_cases h62 : i < 258
            · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 258; omega)
            · 
              by_cases h63 : i < 259
              · exact (by omega : 258 = i) ▸ st_258_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 260; omega)
        · 
          by_cases h64 : i < 264
          · 
            by_cases h65 : i < 261
            · exact (by omega : 260 = i) ▸ st_260_ok
            · 
              by_cases h66 : i < 262
              · exact (by omega : 261 = i) ▸ st_261_ok
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 264; omega)
          · 
            by_cases h67 : i < 265
            · exact (by omega : 264 = i) ▸ st_264_ok
            · 
              by_cases h68 : i < 267
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 267; omega)
              · exact (by omega : 267 = i) ▸ st_267_ok
    · 
      by_cases h69 : i < 283
      · 
        by_cases h70 : i < 274
        · 
          by_cases h71 : i < 270
          · 
            by_cases h72 : i < 269
            · exact (by omega : 268 = i) ▸ st_268_ok
            · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 270; omega)
          · 
            by_cases h73 : i < 271
            · exact (by omega : 270 = i) ▸ st_270_ok
            · 
              by_cases h74 : i < 273
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 273; omega)
              · exact (by omega : 273 = i) ▸ st_273_ok
        · 
          by_cases h75 : i < 278
          · 
            by_cases h76 : i < 275
            · exact (by omega : 274 = i) ▸ st_274_ok
            · 
              by_cases h77 : i < 277
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 277; omega)
              · exact (by omega : 277 = i) ▸ st_277_ok
          · 
            by_cases h78 : i < 280
            · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 280; omega)
            · 
              by_cases h79 : i < 281
              · exact (by omega : 280 = i) ▸ st_280_ok
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 283; omega)
      · 
        by_cases h80 : i < 289
        · 
          by_cases h81 : i < 286
          · 
            by_cases h82 : i < 284
            · exact (by omega : 283 = i) ▸ st_283_ok
            · 
              by_cases h83 : i < 285
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 285; omega)
              · exact (by omega : 285 = i) ▸ st_285_ok
          · 
            by_cases h84 : i < 287
            · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 287; omega)
            · 
              by_cases h85 : i < 288
              · exact (by omega : 287 = i) ▸ st_287_ok
              · exact (by omega : 288 = i) ▸ st_288_ok
        · 
          by_cases h86 : i < 292
          · 
            by_cases h87 : i < 290
            · exact (by omega : 289 = i) ▸ st_289_ok
            · 
              by_cases h88 : i < 291
              · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 291; omega)
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 292; omega)
          · 
            by_cases h89 : i < 293
            · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 293; omega)
            · 
              by_cases h90 : i < 294
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 294; omega)
              · exact (by omega : 294 = i) ▸ st_294_ok

end SigmaS10P3

end XYXAvoid
