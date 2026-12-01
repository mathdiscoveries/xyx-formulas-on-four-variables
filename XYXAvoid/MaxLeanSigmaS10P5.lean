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
# Pure-Kernel `W_sigma` Verification Part 5 for `S10` (states 401..479)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P5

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

private def st_401 : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F] [T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F]] [] [])] 1)
private def lst_401 : SState := ⟨st_401.frags, setBit4 st_401.lmask 2⟩
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_401 A0 0 T 6 d0_tl = true := rfl
private def d1 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_401 (A0.setS 0 5) d1 = true := rfl
private def d0_l5 : List DesubTree := d1 :: d0_tl
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl lst_401 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (DL 0)
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_401 (A0.setS 0 4) d2 = true := rfl
private def d0_l4 : List DesubTree := d2 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl lst_401 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d2_ok d0_l5_ok
private def d3 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d3_ok : checkDesubTree certSigmaS10Tbl lst_401 (A0.setS 0 3) d3 = true := rfl
private def d0_l3 : List DesubTree := d3 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl lst_401 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d3_ok d0_l4_ok
private def d4 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d4_ok : checkDesubTree certSigmaS10Tbl lst_401 (A0.setS 0 2) d4 = true := rfl
private def d0_l2 : List DesubTree := d4 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl lst_401 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d4_ok d0_l3_ok
private def d5 : DesubTree := (DL 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl lst_401 (A0.setS 0 1) d5 = true := rfl
private def d0_l1 : List DesubTree := d5 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl lst_401 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d5_ok d0_l2_ok
private def d6 : DesubTree := (DL 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl lst_401 (A0.setS 0 0) d6 = true := rfl
private def d0_l0 : List DesubTree := d6 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_401 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d6_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_401 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private def h9 : HereWit := (HS (SW 1272 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h9_ok : checkHereWit certSigmaS10Tbl st_401 2 [F] h9 = true := rfl
private def t10 : ShortTree := (PL 7 0)
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,F] t10 = true := rfl
private def h12_st : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] []),(SF [1] [] [F,T] [F,T])] 1)
private def d13_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d13_tl_ok : checkDesubChildren certSigmaS10Tbl h12_st A0 0 T 2 d13_tl = true := rfl
private def d14 : DesubTree := (DL 0)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl h12_st (A0.setS 0 1) d14 = true := rfl
private def d13_l1 : List DesubTree := d14 :: d13_tl
private theorem d13_l1_ok : checkDesubChildren certSigmaS10Tbl h12_st A0 0 T 1 d13_l1 = true := checkDesubChildren_cons_of d14_ok d13_tl_ok
private def d15 : DesubTree := (DL 0)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl h12_st (A0.setS 0 0) d15 = true := rfl
private def d13_l0 : List DesubTree := d15 :: d13_l1
private theorem d13_l0_ok : checkDesubChildren certSigmaS10Tbl h12_st A0 0 T 0 d13_l0 = true := checkDesubChildren_cons_of d15_ok d13_l1_ok
private def d13 : DesubTree := BS 0 d13_l0
private theorem d13_ok : checkDesubTree certSigmaS10Tbl h12_st A0 d13 = true := checkDesubTree_branchS_of rfl d13_l0_ok
private def h12 : HereWit := HD d13
private theorem h12_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T] h12 = true := checkHereWit_deadDesub_of (st' := h12_st) rfl d13_ok
private def h17 : HereWit := (DF 7)
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F] h17 = true := rfl
private def h19 : HereWit := (DF 9)
private theorem h19_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,F] h19 = true := rfl
private def t20 : ShortTree := PF
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,F,F] t20 = true := rfl
private def h22_st : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T]] [] []),(SF [1] [] [F,T,F,F,T] [F,T,F,F,T])] 1)
private def d23_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d23_tl_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 0 T 2 d23_tl = true := rfl
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 0 1) d24 = true := rfl
private def d23_l1 : List DesubTree := d24 :: d23_tl
private theorem d23_l1_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 0 T 1 d23_l1 = true := checkDesubChildren_cons_of d24_ok d23_tl_ok
private def d25 : DesubTree := (DL 0)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 0 0) d25 = true := rfl
private def d23_l0 : List DesubTree := d25 :: d23_l1
private theorem d23_l0_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 0 T 0 d23_l0 = true := checkDesubChildren_cons_of d25_ok d23_l1_ok
private def d23 : DesubTree := BS 0 d23_l0
private theorem d23_ok : checkDesubTree certSigmaS10Tbl h22_st A0 d23 = true := checkDesubTree_branchS_of rfl d23_l0_ok
private def h22 : HereWit := HD d23
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,F,T] h22 = true := checkHereWit_deadDesub_of (st' := h22_st) rfl d23_ok
private def t26 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 9)) (SL (DF 7)) (SL (DF 7)))) PF) PF)))
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,F,T,F] t26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,F,T,T] t27 = true := rfl
private def t21 : ShortTree := SN (some h22) t26 t27
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,F,T] t21 = true := checkShortTree_node_of h22_ok t26_ok t27_ok
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def h29_st : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T]] [] []),(SF [1] [] [F,T,F,T] [F,T,F,T])] 1)
private def d30_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d30_tl_ok : checkDesubChildren certSigmaS10Tbl h29_st A0 0 T 2 d30_tl = true := rfl
private def d31 : DesubTree := (DL 0)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h29_st (A0.setS 0 1) d31 = true := rfl
private def d30_l1 : List DesubTree := d31 :: d30_tl
private theorem d30_l1_ok : checkDesubChildren certSigmaS10Tbl h29_st A0 0 T 1 d30_l1 = true := checkDesubChildren_cons_of d31_ok d30_tl_ok
private def d32 : DesubTree := (DL 0)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl h29_st (A0.setS 0 0) d32 = true := rfl
private def d30_l0 : List DesubTree := d32 :: d30_l1
private theorem d30_l0_ok : checkDesubChildren certSigmaS10Tbl h29_st A0 0 T 0 d30_l0 = true := checkDesubChildren_cons_of d32_ok d30_l1_ok
private def d30 : DesubTree := BS 0 d30_l0
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h29_st A0 d30 = true := checkDesubTree_branchS_of rfl d30_l0_ok
private def h29 : HereWit := HD d30
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T] h29 = true := checkHereWit_deadDesub_of (st' := h29_st) rfl d30_ok
private def t33 : ShortTree := PF
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,F] t33 = true := rfl
private def h35 : HereWit := (DF 7)
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T,T] h35 = true := rfl
private def h37 : HereWit := (DF 7)
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T,T,F] h37 = true := rfl
private def h39 : HereWit := (DF 9)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T,T,F,F] h39 = true := rfl
private def t40 : ShortTree := PF
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,F] t40 = true := rfl
private def h42 : HereWit := (DF 9)
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T,T,F,F,T] h42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF)))
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,F] t43 = true := rfl
private def h45 : HereWit := (DF 7)
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T,T,F,F,T,T] h45 = true := rfl
private def h47 : HereWit := (DF 7)
private theorem h47_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T,T,F,F,T,T,F] h47 = true := rfl
private def h49_st : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F])] 1)
private def d50_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d50_tl_ok : checkDesubChildren certSigmaS10Tbl h49_st A0 0 T 2 d50_tl = true := rfl
private def d51 : DesubTree := (DL 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl h49_st (A0.setS 0 1) d51 = true := rfl
private def d50_l1 : List DesubTree := d51 :: d50_tl
private theorem d50_l1_ok : checkDesubChildren certSigmaS10Tbl h49_st A0 0 T 1 d50_l1 = true := checkDesubChildren_cons_of d51_ok d50_tl_ok
private def d52 : DesubTree := (DL 0)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl h49_st (A0.setS 0 0) d52 = true := rfl
private def d50_l0 : List DesubTree := d52 :: d50_l1
private theorem d50_l0_ok : checkDesubChildren certSigmaS10Tbl h49_st A0 0 T 0 d50_l0 = true := checkDesubChildren_cons_of d52_ok d50_l1_ok
private def d50 : DesubTree := BS 0 d50_l0
private theorem d50_ok : checkDesubTree certSigmaS10Tbl h49_st A0 d50 = true := checkDesubTree_branchS_of rfl d50_l0_ok
private def h49 : HereWit := HD d50
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,F,T,T,F,F,T,T,F,F] h49 = true := checkHereWit_deadDesub_of (st' := h49_st) rfl d50_ok
private def t53 : ShortTree := PF
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,T,F,F,F] t53 = true := rfl
private def t54 : ShortTree := (SL (DF 7))
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,T,F,F,T] t54 = true := rfl
private def t48 : ShortTree := SN (some h49) t53 t54
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,T,F,F] t48 = true := checkShortTree_node_of h49_ok t53_ok t54_ok
private def t55 : ShortTree := PF
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,T,F,T] t55 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t55
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,T,F] t46 = true := checkShortTree_node_of h47_ok t48_ok t55_ok
private def t56 : ShortTree := PF
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,T,T] t56 = true := rfl
private def t44 : ShortTree := SN (some h45) t46 t56
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T,T] t44 = true := checkShortTree_node_of h45_ok t46_ok t56_ok
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F,T] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F,T] t57 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t57
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t57_ok
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T,T] t58 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t58
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T,T] t34 = true := checkShortTree_node_of h35_ok t36_ok t58_ok
private def t28 : ShortTree := SN (some h29) t33 t34
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F,T] t28 = true := checkShortTree_node_of h29_ok t33_ok t34_ok
private def t16 : ShortTree := SN (some h17) t18 t28
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t28_ok
private def h60 : HereWit := (DF 7)
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,T] h60 = true := rfl
private def h62 : HereWit := (DF 7)
private theorem h62_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,T,F] h62 = true := rfl
private def h64_st : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F])] 1)
private def d65_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d65_tl_ok : checkDesubChildren certSigmaS10Tbl h64_st A0 0 T 2 d65_tl = true := rfl
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl h64_st (A0.setS 0 1) d66 = true := rfl
private def d65_l1 : List DesubTree := d66 :: d65_tl
private theorem d65_l1_ok : checkDesubChildren certSigmaS10Tbl h64_st A0 0 T 1 d65_l1 = true := checkDesubChildren_cons_of d66_ok d65_tl_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl h64_st (A0.setS 0 0) d67 = true := rfl
private def d65_l0 : List DesubTree := d67 :: d65_l1
private theorem d65_l0_ok : checkDesubChildren certSigmaS10Tbl h64_st A0 0 T 0 d65_l0 = true := checkDesubChildren_cons_of d67_ok d65_l1_ok
private def d65 : DesubTree := BS 0 d65_l0
private theorem d65_ok : checkDesubTree certSigmaS10Tbl h64_st A0 d65 = true := checkDesubTree_branchS_of rfl d65_l0_ok
private def h64 : HereWit := HD d65
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_401 2 [F,T,T,F,F] h64 = true := checkHereWit_deadDesub_of (st' := h64_st) rfl d65_ok
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,T,F,F,F] t68 = true := rfl
private def t69 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,T,F,F,T] t69 = true := rfl
private def t63 : ShortTree := SN (some h64) t68 t69
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,T,F,F] t63 = true := checkShortTree_node_of h64_ok t68_ok t69_ok
private def t70 : ShortTree := PF
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,T,F,T] t70 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t70
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,T,F] t61 = true := checkShortTree_node_of h62_ok t63_ok t70_ok
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,T,T] t71 = true := rfl
private def t59 : ShortTree := SN (some h60) t61 t71
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T,T] t59 = true := checkShortTree_node_of h60_ok t61_ok t71_ok
private def t11 : ShortTree := SN (some h12) t16 t59
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F,T] t11 = true := checkShortTree_node_of h12_ok t16_ok t59_ok
private def t8 : ShortTree := SN (some h9) t10 t11
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_401 2 T [F] t8 = true := checkShortTree_node_of h9_ok t10_ok t11_ok
private def h73 : HereWit := (DF 9)
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_401 2 [T] h73 = true := rfl
private def t74 : ShortTree := (PL 7 0)
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,F] t74 = true := rfl
private def h76 : HereWit := (DF 7)
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T] h76 = true := rfl
private def h78 : HereWit := (DF 7)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F] h78 = true := rfl
private def h80_st : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F]] [] []),(SF [1] [] [T,T,F,F] [T,T,F,F])] 1)
private def d81_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d81_tl_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 0 T 2 d81_tl = true := rfl
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl h80_st (A0.setS 0 1) d82 = true := rfl
private def d81_l1 : List DesubTree := d82 :: d81_tl
private theorem d81_l1_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 0 T 1 d81_l1 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d83 : DesubTree := (DL 0)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl h80_st (A0.setS 0 0) d83 = true := rfl
private def d81_l0 : List DesubTree := d83 :: d81_l1
private theorem d81_l0_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 0 T 0 d81_l0 = true := checkDesubChildren_cons_of d83_ok d81_l1_ok
private def d81 : DesubTree := BS 0 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS10Tbl h80_st A0 d81 = true := checkDesubTree_branchS_of rfl d81_l0_ok
private def h80 : HereWit := HD d81
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F] h80 = true := checkHereWit_deadDesub_of (st' := h80_st) rfl d81_ok
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,F] t84 = true := rfl
private def h86 : HereWit := (DF 9)
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F,T] h86 = true := rfl
private def t87 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) PF) PF)))
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,F] t87 = true := rfl
private def h89 : HereWit := (DF 7)
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F,T,T] h89 = true := rfl
private def h91 : HereWit := (DF 7)
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F,T,T,F] h91 = true := rfl
private def h93 : HereWit := (DF 9)
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F,T,T,F,F] h93 = true := rfl
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,F] t94 = true := rfl
private def h96 : HereWit := (DF 7)
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F,T,T,F,F,T] h96 = true := rfl
private def h98 : HereWit := (DF 7)
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F,T,T,F,F,T,F] h98 = true := rfl
private def h100_st : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F])] 1)
private def d101_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d101_tl_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 0 T 2 d101_tl = true := rfl
private def d102 : DesubTree := (DL 0)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl h100_st (A0.setS 0 1) d102 = true := rfl
private def d101_l1 : List DesubTree := d102 :: d101_tl
private theorem d101_l1_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 0 T 1 d101_l1 = true := checkDesubChildren_cons_of d102_ok d101_tl_ok
private def d103 : DesubTree := (DL 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl h100_st (A0.setS 0 0) d103 = true := rfl
private def d101_l0 : List DesubTree := d103 :: d101_l1
private theorem d101_l0_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 0 T 0 d101_l0 = true := checkDesubChildren_cons_of d103_ok d101_l1_ok
private def d101 : DesubTree := BS 0 d101_l0
private theorem d101_ok : checkDesubTree certSigmaS10Tbl h100_st A0 d101 = true := checkDesubTree_branchS_of rfl d101_l0_ok
private def h100 : HereWit := HD d101
private theorem h100_ok : checkHereWit certSigmaS10Tbl st_401 2 [T,T,F,F,T,T,F,F,T,F,F] h100 = true := checkHereWit_deadDesub_of (st' := h100_st) rfl d101_ok
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,T,F,F,F] t104 = true := rfl
private def t105 : ShortTree := (SL (DF 9))
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,T,F,F,T] t105 = true := rfl
private def t99 : ShortTree := SN (some h100) t104 t105
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,T,F,F] t99 = true := checkShortTree_node_of h100_ok t104_ok t105_ok
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,T,F,T] t106 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t106
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,T,F] t97 = true := checkShortTree_node_of h98_ok t99_ok t106_ok
private def t107 : ShortTree := PF
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,T,T] t107 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t107
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t107_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F,T] t108 = true := rfl
private def t90 : ShortTree := SN (some h91) t92 t108
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t108_ok
private def t109 : ShortTree := PF
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T,T] t109 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t109
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T,T] t88 = true := checkShortTree_node_of h89_ok t90_ok t109_ok
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F,T] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t79 : ShortTree := SN (some h80) t84 t85
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,F] t79 = true := checkShortTree_node_of h80_ok t84_ok t85_ok
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F,T] t110 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t110
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t110_ok
private def t111 : ShortTree := PF
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T,T] t111 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t111
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T,T] t75 = true := checkShortTree_node_of h76_ok t77_ok t111_ok
private def t72 : ShortTree := SN (some h73) t74 t75
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_401 2 T [T] t72 = true := checkShortTree_node_of h73_ok t74_ok t75_ok
private def t7 : ShortTree := SN none t8 t72
private theorem t7_ok : checkShortTree certSigmaS10Tbl st_401 2 T [] t7 = true := checkShortTree_node_of rfl t8_ok t72_ok
private theorem st_401_ok : ∃ st mv, certSigmaS10Tbl.get 401 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_401) (mv := MF 2 T (LD d0) t7) rfl (checkSigmaMove_freeze_of rfl d0_ok t7_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 402 sl0 = true := rfl

private def st_404 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F] [T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F]] [] [])] 1)
private def lst_404 : SState := ⟨st_404.frags, setBit4 st_404.lmask 2⟩
private def d112_tl : List DesubTree := []
private theorem d112_tl_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 11 d112_tl = true := rfl
private def d113_tl : List DesubTree := [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d113_tl_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 10) 0 F 4 d113_tl = true := rfl
private def d114 : DesubTree := (DG 1 0)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 10).setP 0 3) d114 = true := rfl
private def d113_l3 : List DesubTree := d114 :: d113_tl
private theorem d113_l3_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 10) 0 F 3 d113_l3 = true := checkDesubChildren_cons_of d114_ok d113_tl_ok
private def d115 : DesubTree := (DR 0)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 10).setP 0 2) d115 = true := rfl
private def d113_l2 : List DesubTree := d115 :: d113_l3
private theorem d113_l2_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 10) 0 F 2 d113_l2 = true := checkDesubChildren_cons_of d115_ok d113_l3_ok
private def d116 : DesubTree := (DR 0)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 10).setP 0 1) d116 = true := rfl
private def d113_l1 : List DesubTree := d116 :: d113_l2
private theorem d113_l1_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 10) 0 F 1 d113_l1 = true := checkDesubChildren_cons_of d116_ok d113_l2_ok
private def d117 : DesubTree := (DR 0)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 10).setP 0 0) d117 = true := rfl
private def d113_l0 : List DesubTree := d117 :: d113_l1
private theorem d113_l0_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 10) 0 F 0 d113_l0 = true := checkDesubChildren_cons_of d117_ok d113_l1_ok
private def d113 : DesubTree := BP 0 d113_l0
private theorem d113_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 10) d113 = true := checkDesubTree_branchP_of rfl d113_l0_ok
private def d112_l10 : List DesubTree := d113 :: d112_tl
private theorem d112_l10_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 10 d112_l10 = true := checkDesubChildren_cons_of d113_ok d112_tl_ok
private def d118 : DesubTree := (DL 0)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 9) d118 = true := rfl
private def d112_l9 : List DesubTree := d118 :: d112_l10
private theorem d112_l9_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 9 d112_l9 = true := checkDesubChildren_cons_of d118_ok d112_l10_ok
private def d119_tl : List DesubTree := [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d119_tl_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 8) 0 F 4 d119_tl = true := rfl
private def d120 : DesubTree := (DG 1 0)
private theorem d120_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 8).setP 0 3) d120 = true := rfl
private def d119_l3 : List DesubTree := d120 :: d119_tl
private theorem d119_l3_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 8) 0 F 3 d119_l3 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d121 : DesubTree := (DR 0)
private theorem d121_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 8).setP 0 2) d121 = true := rfl
private def d119_l2 : List DesubTree := d121 :: d119_l3
private theorem d119_l2_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 8) 0 F 2 d119_l2 = true := checkDesubChildren_cons_of d121_ok d119_l3_ok
private def d122 : DesubTree := (DR 0)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 8).setP 0 1) d122 = true := rfl
private def d119_l1 : List DesubTree := d122 :: d119_l2
private theorem d119_l1_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 8) 0 F 1 d119_l1 = true := checkDesubChildren_cons_of d122_ok d119_l2_ok
private def d123 : DesubTree := (DR 0)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl lst_404 ((A0.setS 0 8).setP 0 0) d123 = true := rfl
private def d119_l0 : List DesubTree := d123 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS10Tbl lst_404 (A0.setS 0 8) 0 F 0 d119_l0 = true := checkDesubChildren_cons_of d123_ok d119_l1_ok
private def d119 : DesubTree := BP 0 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 8) d119 = true := checkDesubTree_branchP_of rfl d119_l0_ok
private def d112_l8 : List DesubTree := d119 :: d112_l9
private theorem d112_l8_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 8 d112_l8 = true := checkDesubChildren_cons_of d119_ok d112_l9_ok
private def d124 : DesubTree := (DL 0)
private theorem d124_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 7) d124 = true := rfl
private def d112_l7 : List DesubTree := d124 :: d112_l8
private theorem d112_l7_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 7 d112_l7 = true := checkDesubChildren_cons_of d124_ok d112_l8_ok
private def d125 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d125_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 6) d125 = true := rfl
private def d112_l6 : List DesubTree := d125 :: d112_l7
private theorem d112_l6_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 6 d112_l6 = true := checkDesubChildren_cons_of d125_ok d112_l7_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 5) d126 = true := rfl
private def d112_l5 : List DesubTree := d126 :: d112_l6
private theorem d112_l5_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 5 d112_l5 = true := checkDesubChildren_cons_of d126_ok d112_l6_ok
private def d127 : DesubTree := (DL 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 4) d127 = true := rfl
private def d112_l4 : List DesubTree := d127 :: d112_l5
private theorem d112_l4_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 4 d112_l4 = true := checkDesubChildren_cons_of d127_ok d112_l5_ok
private def d128 : DesubTree := (DL 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 3) d128 = true := rfl
private def d112_l3 : List DesubTree := d128 :: d112_l4
private theorem d112_l3_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 3 d112_l3 = true := checkDesubChildren_cons_of d128_ok d112_l4_ok
private def d129 : DesubTree := (DL 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 2) d129 = true := rfl
private def d112_l2 : List DesubTree := d129 :: d112_l3
private theorem d112_l2_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 2 d112_l2 = true := checkDesubChildren_cons_of d129_ok d112_l3_ok
private def d130 : DesubTree := (DL 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 1) d130 = true := rfl
private def d112_l1 : List DesubTree := d130 :: d112_l2
private theorem d112_l1_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 1 d112_l1 = true := checkDesubChildren_cons_of d130_ok d112_l2_ok
private def d131 : DesubTree := (DL 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl lst_404 (A0.setS 0 0) d131 = true := rfl
private def d112_l0 : List DesubTree := d131 :: d112_l1
private theorem d112_l0_ok : checkDesubChildren certSigmaS10Tbl lst_404 A0 0 T 0 d112_l0 = true := checkDesubChildren_cons_of d131_ok d112_l1_ok
private def d112 : DesubTree := BS 0 d112_l0
private theorem d112_ok : checkDesubTree certSigmaS10Tbl lst_404 A0 d112 = true := checkDesubTree_branchS_of rfl d112_l0_ok
private def t133 : ShortTree := (PL 7 0)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_404 2 T [F] t133 = true := rfl
private def h135 : HereWit := (HS (SW 1301 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_404 2 [T] h135 = true := rfl
private def h137 : HereWit := (DF 7)
private theorem h137_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F] h137 = true := rfl
private def h139 : HereWit := (DF 7)
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F] h139 = true := rfl
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,F] t140 = true := rfl
private def h142 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F,T] h142 = true := rfl
private def h144 : HereWit := (DF 7)
private theorem h144_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F,T,F] h144 = true := rfl
private def t145 : ShortTree := (PL 7 0)
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,F] t145 = true := rfl
private def h147 : HereWit := (DF 9)
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F,T,F,T] h147 = true := rfl
private def t148 : ShortTree := PF
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,F] t148 = true := rfl
private def h150 : HereWit := (DF 7)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F,T,F,T,T] h150 = true := rfl
private def h152 : HereWit := (DF 7)
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F,T,F,T,T,F] h152 = true := rfl
private def h154 : HereWit := (DF 7)
private theorem h154_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F,T,F,T,T,F,F] h154 = true := rfl
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,F,F,F] t155 = true := rfl
private def h157 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,F,T,F,T,T,F,F,T] h157 = true := rfl
private def t158 : ShortTree := (SN (some (DF 7)) PF (SL (DF 9)))
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,F,F,T,F] t158 = true := rfl
private def t159 : ShortTree := (SN (some (DF 7)) (SL (DF 7)) PF)
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,F,F,T,T] t159 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,F,F,T] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t153 : ShortTree := SN (some h154) t155 t156
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,F,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t156_ok
private def t160 : ShortTree := PF
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,F,T] t160 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t160
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,F] t151 = true := checkShortTree_node_of h152_ok t153_ok t160_ok
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T,T] t161 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t161
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T,T] t149 = true := checkShortTree_node_of h150_ok t151_ok t161_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F,T] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,F] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def t162 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (PL 7 0))) PF) PF)) PF) PF)
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T,T] t162 = true := rfl
private def t141 : ShortTree := SN (some h142) t143 t162
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F,T] t141 = true := checkShortTree_node_of h142_ok t143_ok t162_ok
private def t138 : ShortTree := SN (some h139) t140 t141
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,F] t138 = true := checkShortTree_node_of h139_ok t140_ok t141_ok
private def h164 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T] h164 = true := rfl
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,F] t165 = true := rfl
private def h167 : HereWit := (DF 7)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T,T] h167 = true := rfl
private def h169 : HereWit := (DF 7)
private theorem h169_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T,T,F] h169 = true := rfl
private def h171 : HereWit := (DF 7)
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T,T,F,F] h171 = true := rfl
private def t172 : ShortTree := PF
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,F] t172 = true := rfl
private def h174 : HereWit := (DF 9)
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T,T,F,F,T] h174 = true := rfl
private def t175 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)))
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,F] t175 = true := rfl
private def h177 : HereWit := (DF 7)
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T,T,F,F,T,T] h177 = true := rfl
private def h179 : HereWit := (DF 7)
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T,T,F,F,T,T,F] h179 = true := rfl
private def h181 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h181_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,F,T,T,F,F,T,T,F,F] h181 = true := rfl
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,T,F,F,F] t182 = true := rfl
private def t183 : ShortTree := (SN (some (DF 7)) (SL (DF 7)) PF)
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,T,F,F,T] t183 = true := rfl
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,T,F,F] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t184 : ShortTree := PF
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,T,F,T] t184 = true := rfl
private def t178 : ShortTree := SN (some h179) t180 t184
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,T,F] t178 = true := checkShortTree_node_of h179_ok t180_ok t184_ok
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,T,T] t185 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t185
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t185_ok
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F,T] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t170 : ShortTree := SN (some h171) t172 t173
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,F] t170 = true := checkShortTree_node_of h171_ok t172_ok t173_ok
private def t186 : ShortTree := PF
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F,T] t186 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t186
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,F] t168 = true := checkShortTree_node_of h169_ok t170_ok t186_ok
private def t187 : ShortTree := PF
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T,T] t187 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t187
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t187_ok
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F,T] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t136 : ShortTree := SN (some h137) t138 t163
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,F] t136 = true := checkShortTree_node_of h137_ok t138_ok t163_ok
private def h189 : HereWit := (DF 7)
private theorem h189_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,T] h189 = true := rfl
private def h191 : HereWit := (DF 7)
private theorem h191_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,T,F] h191 = true := rfl
private def h193 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h193_ok : checkHereWit certSigmaS10Tbl st_404 2 [T,T,F,F] h193 = true := rfl
private def t194 : ShortTree := PF
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,T,F,F,F] t194 = true := rfl
private def t195 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,T,F,F,T] t195 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,T,F,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,T,F,T] t196 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t196
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,T,F] t190 = true := checkShortTree_node_of h191_ok t192_ok t196_ok
private def t197 : ShortTree := PF
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,T,T] t197 = true := rfl
private def t188 : ShortTree := SN (some h189) t190 t197
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T,T] t188 = true := checkShortTree_node_of h189_ok t190_ok t197_ok
private def t134 : ShortTree := SN (some h135) t136 t188
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_404 2 T [T] t134 = true := checkShortTree_node_of h135_ok t136_ok t188_ok
private def t132 : ShortTree := SN none t133 t134
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_404 2 T [] t132 = true := checkShortTree_node_of rfl t133_ok t134_ok
private theorem st_404_ok : ∃ st mv, certSigmaS10Tbl.get 404 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_404) (mv := MF 2 T (LD d112) t132) rfl (checkSigmaMove_freeze_of rfl d112_ok t132_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 405 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 407 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 409 sl3 = true := rfl

private def st_410 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T] [T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T] [T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T]] [] [])] 1)
private def lst_410 : SState := ⟨st_410.frags, setBit4 st_410.lmask 2⟩
private def d198_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0)]
private theorem d198_tl_ok : checkDesubChildren certSigmaS10Tbl lst_410 A0 0 T 5 d198_tl = true := rfl
private def d199 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d199_ok : checkDesubTree certSigmaS10Tbl lst_410 (A0.setS 0 4) d199 = true := rfl
private def d198_l4 : List DesubTree := d199 :: d198_tl
private theorem d198_l4_ok : checkDesubChildren certSigmaS10Tbl lst_410 A0 0 T 4 d198_l4 = true := checkDesubChildren_cons_of d199_ok d198_tl_ok
private def d200 : DesubTree := (DL 0)
private theorem d200_ok : checkDesubTree certSigmaS10Tbl lst_410 (A0.setS 0 3) d200 = true := rfl
private def d198_l3 : List DesubTree := d200 :: d198_l4
private theorem d198_l3_ok : checkDesubChildren certSigmaS10Tbl lst_410 A0 0 T 3 d198_l3 = true := checkDesubChildren_cons_of d200_ok d198_l4_ok
private def d201 : DesubTree := (DL 0)
private theorem d201_ok : checkDesubTree certSigmaS10Tbl lst_410 (A0.setS 0 2) d201 = true := rfl
private def d198_l2 : List DesubTree := d201 :: d198_l3
private theorem d198_l2_ok : checkDesubChildren certSigmaS10Tbl lst_410 A0 0 T 2 d198_l2 = true := checkDesubChildren_cons_of d201_ok d198_l3_ok
private def d202 : DesubTree := (DL 0)
private theorem d202_ok : checkDesubTree certSigmaS10Tbl lst_410 (A0.setS 0 1) d202 = true := rfl
private def d198_l1 : List DesubTree := d202 :: d198_l2
private theorem d198_l1_ok : checkDesubChildren certSigmaS10Tbl lst_410 A0 0 T 1 d198_l1 = true := checkDesubChildren_cons_of d202_ok d198_l2_ok
private def d203 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d203_ok : checkDesubTree certSigmaS10Tbl lst_410 (A0.setS 0 0) d203 = true := rfl
private def d198_l0 : List DesubTree := d203 :: d198_l1
private theorem d198_l0_ok : checkDesubChildren certSigmaS10Tbl lst_410 A0 0 T 0 d198_l0 = true := checkDesubChildren_cons_of d203_ok d198_l1_ok
private def d198 : DesubTree := BS 0 d198_l0
private theorem d198_ok : checkDesubTree certSigmaS10Tbl lst_410 A0 d198 = true := checkDesubTree_branchS_of rfl d198_l0_ok
private def h206 : HereWit := (DF 7)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_410 2 [F] h206 = true := rfl
private def h208 : HereWit := (DF 7)
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,F] h208 = true := rfl
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,F] t209 = true := rfl
private def h211 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_410 2 [T,F,F] h211 = true := rfl
private def t212 : ShortTree := (PR 7 0)
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T,F,F] t212 = true := rfl
private def h214 : HereWit := (DF 7)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_410 2 [T,T,F,F] h214 = true := rfl
private def h216 : HereWit := (DF 7)
private theorem h216_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,T,T,F,F] h216 = true := rfl
private def h218 : HereWit := (DF 9)
private theorem h218_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,F,T,T,F,F] h218 = true := rfl
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,F,T,T,F,F] t219 = true := rfl
private def h221 : HereWit := (DF 7)
private theorem h221_ok : checkHereWit certSigmaS10Tbl st_410 2 [T,F,F,T,T,F,F] h221 = true := rfl
private def t222 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) PF)
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T,F,F,T,T,F,F] t222 = true := rfl
private def h224 : HereWit := (DF 7)
private theorem h224_ok : checkHereWit certSigmaS10Tbl st_410 2 [T,T,F,F,T,T,F,F] h224 = true := rfl
private def h226 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h226_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,T,T,F,F,T,T,F,F] h226 = true := rfl
private def t227 : ShortTree := PF
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,T,T,F,F,T,T,F,F] t227 = true := rfl
private def t228 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF)
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,T,T,F,F,T,T,F,F] t228 = true := rfl
private def t225 : ShortTree := SN (some h226) t227 t228
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T,T,F,F,T,T,F,F] t225 = true := checkShortTree_node_of h226_ok t227_ok t228_ok
private def t229 : ShortTree := PF
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T,T,F,F,T,T,F,F] t229 = true := rfl
private def t223 : ShortTree := SN (some h224) t225 t229
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T,F,F,T,T,F,F] t223 = true := checkShortTree_node_of h224_ok t225_ok t229_ok
private def t220 : ShortTree := SN (some h221) t222 t223
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,F,T,T,F,F] t220 = true := checkShortTree_node_of h221_ok t222_ok t223_ok
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,T,T,F,F] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t230 : ShortTree := (PR 7 0)
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,T,T,F,F] t230 = true := rfl
private def t215 : ShortTree := SN (some h216) t217 t230
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T,T,F,F] t215 = true := checkShortTree_node_of h216_ok t217_ok t230_ok
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T,T,F,F] t231 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t231
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T,F,F] t213 = true := checkShortTree_node_of h214_ok t215_ok t231_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t232 : ShortTree := (PR 7 0)
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F] t232 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t232
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F] t205 = true := checkShortTree_node_of h206_ok t207_ok t232_ok
private def h234 : HereWit := (DF 7)
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_410 2 [T] h234 = true := rfl
private def h236 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,T] h236 = true := rfl
private def h238 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,F,T] h238 = true := rfl
private def t239 : ShortTree := PF
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,F,T] t239 = true := rfl
private def h241 : HereWit := (DF 7)
private theorem h241_ok : checkHereWit certSigmaS10Tbl st_410 2 [T,F,F,T] h241 = true := rfl
private def t242 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T,F,F,T] t242 = true := rfl
private def h244 : HereWit := (DF 7)
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_410 2 [T,T,F,F,T] h244 = true := rfl
private def h246 : HereWit := (DF 9)
private theorem h246_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,T,T,F,F,T] h246 = true := rfl
private def t247 : ShortTree := (PR 7 0)
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,T,T,F,F,T] t247 = true := rfl
private def h249 : HereWit := (DF 7)
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_410 2 [T,F,T,T,F,F,T] h249 = true := rfl
private def h251 : HereWit := (DF 7)
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,T,F,T,T,F,F,T] h251 = true := rfl
private def h253 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_410 2 [F,F,T,F,T,T,F,F,T] h253 = true := rfl
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,F,T,F,T,T,F,F,T] t254 = true := rfl
private def t255 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (SN (some (DF 7)) (SL (DF 9)) PF))
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,F,T,F,T,T,F,F,T] t255 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,T,F,T,T,F,F,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def t256 : ShortTree := PF
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,T,F,T,T,F,F,T] t256 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t256
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T,F,T,T,F,F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t256_ok
private def t257 : ShortTree := PF
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T,F,T,T,F,F,T] t257 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t257
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,T,T,F,F,T] t248 = true := checkShortTree_node_of h249_ok t250_ok t257_ok
private def t245 : ShortTree := SN (some h246) t247 t248
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T,T,F,F,T] t245 = true := checkShortTree_node_of h246_ok t247_ok t248_ok
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T,T,F,F,T] t258 = true := rfl
private def t243 : ShortTree := SN (some h244) t245 t258
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T,F,F,T] t243 = true := checkShortTree_node_of h244_ok t245_ok t258_ok
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,F,T] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,F,T] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def t259 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF))) PF) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF)) PF))) PF) PF)
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,F,T] t259 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t259
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_410 2 F [F,T] t235 = true := checkShortTree_node_of h236_ok t237_ok t259_ok
private def t260 : ShortTree := (PR 7 0)
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T,T] t260 = true := rfl
private def t233 : ShortTree := SN (some h234) t235 t260
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_410 2 F [T] t233 = true := checkShortTree_node_of h234_ok t235_ok t260_ok
private def t204 : ShortTree := SN none t205 t233
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_410 2 F [] t204 = true := checkShortTree_node_of rfl t205_ok t233_ok
private theorem st_410_ok : ∃ st mv, certSigmaS10Tbl.get 410 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_410) (mv := MF 2 F (LD d198) t204) rfl (checkSigmaMove_freeze_of rfl d198_ok t204_ok)

private def st_411 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F]] [] [])] 1)
private def lst_411 : SState := ⟨st_411.frags, setBit4 st_411.lmask 2⟩
private def d261_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0)]
private theorem d261_tl_ok : checkDesubChildren certSigmaS10Tbl lst_411 A0 0 T 6 d261_tl = true := rfl
private def d262 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d262_ok : checkDesubTree certSigmaS10Tbl lst_411 (A0.setS 0 5) d262 = true := rfl
private def d261_l5 : List DesubTree := d262 :: d261_tl
private theorem d261_l5_ok : checkDesubChildren certSigmaS10Tbl lst_411 A0 0 T 5 d261_l5 = true := checkDesubChildren_cons_of d262_ok d261_tl_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl lst_411 (A0.setS 0 4) d263 = true := rfl
private def d261_l4 : List DesubTree := d263 :: d261_l5
private theorem d261_l4_ok : checkDesubChildren certSigmaS10Tbl lst_411 A0 0 T 4 d261_l4 = true := checkDesubChildren_cons_of d263_ok d261_l5_ok
private def d264 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d264_ok : checkDesubTree certSigmaS10Tbl lst_411 (A0.setS 0 3) d264 = true := rfl
private def d261_l3 : List DesubTree := d264 :: d261_l4
private theorem d261_l3_ok : checkDesubChildren certSigmaS10Tbl lst_411 A0 0 T 3 d261_l3 = true := checkDesubChildren_cons_of d264_ok d261_l4_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl lst_411 (A0.setS 0 2) d265 = true := rfl
private def d261_l2 : List DesubTree := d265 :: d261_l3
private theorem d261_l2_ok : checkDesubChildren certSigmaS10Tbl lst_411 A0 0 T 2 d261_l2 = true := checkDesubChildren_cons_of d265_ok d261_l3_ok
private def d266 : DesubTree := (DL 0)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl lst_411 (A0.setS 0 1) d266 = true := rfl
private def d261_l1 : List DesubTree := d266 :: d261_l2
private theorem d261_l1_ok : checkDesubChildren certSigmaS10Tbl lst_411 A0 0 T 1 d261_l1 = true := checkDesubChildren_cons_of d266_ok d261_l2_ok
private def d267 : DesubTree := (DL 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl lst_411 (A0.setS 0 0) d267 = true := rfl
private def d261_l0 : List DesubTree := d267 :: d261_l1
private theorem d261_l0_ok : checkDesubChildren certSigmaS10Tbl lst_411 A0 0 T 0 d261_l0 = true := checkDesubChildren_cons_of d267_ok d261_l1_ok
private def d261 : DesubTree := BS 0 d261_l0
private theorem d261_ok : checkDesubTree certSigmaS10Tbl lst_411 A0 d261 = true := checkDesubTree_branchS_of rfl d261_l0_ok
private def h270 : HereWit := (DF 7)
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_411 2 [F] h270 = true := rfl
private def t271 : ShortTree := (PL 7 0)
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,F] t271 = true := rfl
private def h273 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0)]))
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_411 2 [F,T] h273 = true := rfl
private def h275 : HereWit := (DF 7)
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_411 2 [F,T,F] h275 = true := rfl
private def t276 : ShortTree := (PL 7 0)
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,F] t276 = true := rfl
private def h278 : HereWit := (DF 9)
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_411 2 [F,T,F,T] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,F] t279 = true := rfl
private def h281 : HereWit := (DF 7)
private theorem h281_ok : checkHereWit certSigmaS10Tbl st_411 2 [F,T,F,T,T] h281 = true := rfl
private def h283 : HereWit := (DF 7)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_411 2 [F,T,F,T,T,F] h283 = true := rfl
private def h285 : HereWit := (DF 7)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_411 2 [F,T,F,T,T,F,F] h285 = true := rfl
private def t286 : ShortTree := PF
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,F,F,F] t286 = true := rfl
private def h288 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0)]))
private theorem h288_ok : checkHereWit certSigmaS10Tbl st_411 2 [F,T,F,T,T,F,F,T] h288 = true := rfl
private def t289 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF)))
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,F,F,T,F] t289 = true := rfl
private def t290 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,F,F,T,T] t290 = true := rfl
private def t287 : ShortTree := SN (some h288) t289 t290
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,F,F,T] t287 = true := checkShortTree_node_of h288_ok t289_ok t290_ok
private def t284 : ShortTree := SN (some h285) t286 t287
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,F,F] t284 = true := checkShortTree_node_of h285_ok t286_ok t287_ok
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,F,T] t291 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t291
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t291_ok
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T,T] t292 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t292
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T,T] t280 = true := checkShortTree_node_of h281_ok t282_ok t292_ok
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F,T] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,F] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def t293 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T,T] t293 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t293
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t293_ok
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_411 2 T [F] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def h295 : HereWit := (HS (SW 1302 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_411 2 [T] h295 = true := rfl
private def t296 : ShortTree := (PL 7 0)
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,F] t296 = true := rfl
private def h298 : HereWit := (DF 7)
private theorem h298_ok : checkHereWit certSigmaS10Tbl st_411 2 [T,T] h298 = true := rfl
private def h300 : HereWit := (DF 7)
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_411 2 [T,T,F] h300 = true := rfl
private def h302 : HereWit := (DF 7)
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_411 2 [T,T,F,F] h302 = true := rfl
private def t303 : ShortTree := PF
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,F] t303 = true := rfl
private def h305 : HereWit := (DF 9)
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_411 2 [T,T,F,F,T] h305 = true := rfl
private def t306 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) PF) PF)))
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,F] t306 = true := rfl
private def h308 : HereWit := (DF 7)
private theorem h308_ok : checkHereWit certSigmaS10Tbl st_411 2 [T,T,F,F,T,T] h308 = true := rfl
private def h310 : HereWit := (DF 7)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_411 2 [T,T,F,F,T,T,F] h310 = true := rfl
private def h312 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0)]))
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_411 2 [T,T,F,F,T,T,F,F] h312 = true := rfl
private def t313 : ShortTree := PF
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,T,F,F,F] t313 = true := rfl
private def t314 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF)
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,T,F,F,T] t314 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,T,F,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,T,F,T] t315 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t315
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,T,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t315_ok
private def t316 : ShortTree := PF
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,T,T] t316 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t316
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T,T] t307 = true := checkShortTree_node_of h308_ok t309_ok t316_ok
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F,T] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,F] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t317 : ShortTree := PF
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F,T] t317 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t317
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,F] t299 = true := checkShortTree_node_of h300_ok t301_ok t317_ok
private def t318 : ShortTree := PF
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T,T] t318 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t318
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T,T] t297 = true := checkShortTree_node_of h298_ok t299_ok t318_ok
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_411 2 T [T] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t268 : ShortTree := SN none t269 t294
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_411 2 T [] t268 = true := checkShortTree_node_of rfl t269_ok t294_ok
private theorem st_411_ok : ∃ st mv, certSigmaS10Tbl.get 411 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_411) (mv := MF 2 T (LD d261) t268) rfl (checkSigmaMove_freeze_of rfl d261_ok t268_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 1)) (PL 0 0) (PL 1 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 412 sl4 = true := rfl

private def st_413 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F]] [] [])] 1)
private def t320 : ShortTree := (PR 4 0)
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_413 1 F [F] t320 = true := rfl
private def h322 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h322_ok : checkHereWit certSigmaS10Tbl st_413 1 [T] h322 = true := rfl
private def h324 : HereWit := (DF 4)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_413 1 [F,T] h324 = true := rfl
private def h326 : HereWit := (DF 4)
private theorem h326_ok : checkHereWit certSigmaS10Tbl st_413 1 [F,F,T] h326 = true := rfl
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_413 1 F [F,F,F,T] t327 = true := rfl
private def h329 : HereWit := (DF 4)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_413 1 [T,F,F,T] h329 = true := rfl
private def t330 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_413 1 F [F,T,F,F,T] t330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_413 1 F [T,T,F,F,T] t331 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_413 1 F [T,F,F,T] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t325 : ShortTree := SN (some h326) t327 t328
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_413 1 F [F,F,T] t325 = true := checkShortTree_node_of h326_ok t327_ok t328_ok
private def t332 : ShortTree := (PR 4 0)
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_413 1 F [T,F,T] t332 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t332
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_413 1 F [F,T] t323 = true := checkShortTree_node_of h324_ok t325_ok t332_ok
private def t333 : ShortTree := (PR 4 0)
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_413 1 F [T,T] t333 = true := rfl
private def t321 : ShortTree := SN (some h322) t323 t333
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_413 1 F [T] t321 = true := checkShortTree_node_of h322_ok t323_ok t333_ok
private def t319 : ShortTree := SN none t320 t321
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_413 1 F [] t319 = true := checkShortTree_node_of rfl t320_ok t321_ok
private theorem st_413_ok : ∃ st mv, certSigmaS10Tbl.get 413 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_413) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t319) rfl (checkSigmaMove_freeze_of rfl rfl t319_ok)

private def sl5 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 414 sl5 = true := rfl

private def st_415 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T]] [] [])] 1)
private def t335 : ShortTree := (PR 4 0)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_415 1 F [F] t335 = true := rfl
private def h337 : HereWit := (DF 4)
private theorem h337_ok : checkHereWit certSigmaS10Tbl st_415 1 [T] h337 = true := rfl
private def h339 : HereWit := (DF 4)
private theorem h339_ok : checkHereWit certSigmaS10Tbl st_415 1 [F,T] h339 = true := rfl
private def h341 : HereWit := (DF 4)
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_415 1 [F,F,T] h341 = true := rfl
private def t342 : ShortTree := PF
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_415 1 F [F,F,F,T] t342 = true := rfl
private def h344 : HereWit := (DF 4)
private theorem h344_ok : checkHereWit certSigmaS10Tbl st_415 1 [T,F,F,T] h344 = true := rfl
private def t345 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_415 1 F [F,T,F,F,T] t345 = true := rfl
private def t346 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 557 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (HS (SW 553 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) PF))) PF) PF)) PF)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_415 1 F [T,T,F,F,T] t346 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t346
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_415 1 F [T,F,F,T] t343 = true := checkShortTree_node_of h344_ok t345_ok t346_ok
private def t340 : ShortTree := SN (some h341) t342 t343
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_415 1 F [F,F,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t343_ok
private def t347 : ShortTree := (PR 4 0)
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_415 1 F [T,F,T] t347 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t347
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_415 1 F [F,T] t338 = true := checkShortTree_node_of h339_ok t340_ok t347_ok
private def t348 : ShortTree := (PR 4 0)
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_415 1 F [T,T] t348 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t348
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_415 1 F [T] t336 = true := checkShortTree_node_of h337_ok t338_ok t348_ok
private def t334 : ShortTree := SN none t335 t336
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_415 1 F [] t334 = true := checkShortTree_node_of rfl t335_ok t336_ok
private theorem st_415_ok : ∃ st mv, certSigmaS10Tbl.get 415 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_415) (mv := MF 1 F (LS (SW 556 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t334) rfl (checkSigmaMove_freeze_of rfl rfl t334_ok)

private def st_416 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [] [])] 1)
private def t350 : ShortTree := (PL 7 0)
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_416 2 T [F] t350 = true := rfl
private def h352 : HereWit := (DF 7)
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_416 2 [T] h352 = true := rfl
private def t353 : ShortTree := (PL 7 0)
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,F] t353 = true := rfl
private def h355 : HereWit := (DF 7)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_416 2 [T,T] h355 = true := rfl
private def h357 : HereWit := (DF 7)
private theorem h357_ok : checkHereWit certSigmaS10Tbl st_416 2 [T,T,F] h357 = true := rfl
private def h359 : HereWit := (DF 7)
private theorem h359_ok : checkHereWit certSigmaS10Tbl st_416 2 [T,T,F,F] h359 = true := rfl
private def t360 : ShortTree := PF
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,F,F,F] t360 = true := rfl
private def h362 : HereWit := (DF 7)
private theorem h362_ok : checkHereWit certSigmaS10Tbl st_416 2 [T,T,F,F,T] h362 = true := rfl
private def t363 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) PF (SL (DF 7)))) PF) PF)))
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,F,F,T,F] t363 = true := rfl
private def t364 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF)) PF) PF)
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,F,F,T,T] t364 = true := rfl
private def t361 : ShortTree := SN (some h362) t363 t364
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,F,F,T] t361 = true := checkShortTree_node_of h362_ok t363_ok t364_ok
private def t358 : ShortTree := SN (some h359) t360 t361
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,F,F] t358 = true := checkShortTree_node_of h359_ok t360_ok t361_ok
private def t365 : ShortTree := PF
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,F,T] t365 = true := rfl
private def t356 : ShortTree := SN (some h357) t358 t365
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,F] t356 = true := checkShortTree_node_of h357_ok t358_ok t365_ok
private def t366 : ShortTree := PF
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T,T] t366 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t366
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T,T] t354 = true := checkShortTree_node_of h355_ok t356_ok t366_ok
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_416 2 T [T] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t349 : ShortTree := SN none t350 t351
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_416 2 T [] t349 = true := checkShortTree_node_of rfl t350_ok t351_ok
private theorem st_416_ok : ∃ st mv, certSigmaS10Tbl.get 416 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_416) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t349) rfl (checkSigmaMove_freeze_of rfl rfl t349_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 417 sl6 = true := rfl

private def st_418 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [] [])] 1)
private def t368 : ShortTree := (PL 7 0)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_418 2 T [F] t368 = true := rfl
private def h370 : HereWit := (DF 7)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_418 2 [T] h370 = true := rfl
private def h372 : HereWit := (DF 7)
private theorem h372_ok : checkHereWit certSigmaS10Tbl st_418 2 [T,F] h372 = true := rfl
private def h374 : HereWit := (DF 7)
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_418 2 [T,F,F] h374 = true := rfl
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,F,F] t375 = true := rfl
private def h377 : HereWit := (DF 7)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_418 2 [T,F,F,T] h377 = true := rfl
private def h379 : HereWit := (DF 7)
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_418 2 [T,F,F,T,F] h379 = true := rfl
private def t380 : ShortTree := (PL 7 0)
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,F,T,F,F] t380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,F,T,F,T] t381 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,F,T,F] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t382 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PL 7 0) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,F,T,T] t382 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t382
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t382_ok
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t383 : ShortTree := (PL 7 0)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F,T] t383 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t383
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,F] t371 = true := checkShortTree_node_of h372_ok t373_ok t383_ok
private def t384 : ShortTree := (PL 7 0)
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T,T] t384 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t384
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_418 2 T [T] t369 = true := checkShortTree_node_of h370_ok t371_ok t384_ok
private def t367 : ShortTree := SN none t368 t369
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_418 2 T [] t367 = true := checkShortTree_node_of rfl t368_ok t369_ok
private theorem st_418_ok : ∃ st mv, certSigmaS10Tbl.get 418 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_418) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t367) rfl (checkSigmaMove_freeze_of rfl rfl t367_ok)

private def sl7 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 419 sl7 = true := rfl

private def st_420 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [] [])] 1)
private def t386 : ShortTree := (PR 7 0)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_420 2 F [F] t386 = true := rfl
private def h388 : HereWit := (DF 7)
private theorem h388_ok : checkHereWit certSigmaS10Tbl st_420 2 [T] h388 = true := rfl
private def h390 : HereWit := (DF 7)
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_420 2 [F,T] h390 = true := rfl
private def h392 : HereWit := (DF 7)
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_420 2 [F,F,T] h392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_420 2 F [F,F,F,T] t393 = true := rfl
private def h395 : HereWit := (DF 7)
private theorem h395_ok : checkHereWit certSigmaS10Tbl st_420 2 [T,F,F,T] h395 = true := rfl
private def t396 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_420 2 F [F,T,F,F,T] t396 = true := rfl
private def h398 : HereWit := (DF 7)
private theorem h398_ok : checkHereWit certSigmaS10Tbl st_420 2 [T,T,F,F,T] h398 = true := rfl
private def t399 : ShortTree := (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_420 2 F [F,T,T,F,F,T] t399 = true := rfl
private def t400 : ShortTree := PF
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_420 2 F [T,T,T,F,F,T] t400 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t400
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_420 2 F [T,T,F,F,T] t397 = true := checkShortTree_node_of h398_ok t399_ok t400_ok
private def t394 : ShortTree := SN (some h395) t396 t397
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_420 2 F [T,F,F,T] t394 = true := checkShortTree_node_of h395_ok t396_ok t397_ok
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_420 2 F [F,F,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t401 : ShortTree := (PR 7 0)
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_420 2 F [T,F,T] t401 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t401
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_420 2 F [F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t401_ok
private def t402 : ShortTree := (PR 7 0)
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_420 2 F [T,T] t402 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t402
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_420 2 F [T] t387 = true := checkShortTree_node_of h388_ok t389_ok t402_ok
private def t385 : ShortTree := SN none t386 t387
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_420 2 F [] t385 = true := checkShortTree_node_of rfl t386_ok t387_ok
private theorem st_420_ok : ∃ st mv, certSigmaS10Tbl.get 420 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_420) (mv := MF 2 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t385) rfl (checkSigmaMove_freeze_of rfl rfl t385_ok)

private def st_421 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F]] [] [])] 1)
private def t404 : ShortTree := (PR 7 0)
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_421 2 F [F] t404 = true := rfl
private def h406 : HereWit := (DF 7)
private theorem h406_ok : checkHereWit certSigmaS10Tbl st_421 2 [T] h406 = true := rfl
private def h408 : HereWit := (DF 7)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_421 2 [F,T] h408 = true := rfl
private def h410 : HereWit := (DF 7)
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_421 2 [F,F,T] h410 = true := rfl
private def t411 : ShortTree := PF
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_421 2 F [F,F,F,T] t411 = true := rfl
private def h413 : HereWit := (DF 7)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_421 2 [T,F,F,T] h413 = true := rfl
private def t414 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_421 2 F [F,T,F,F,T] t414 = true := rfl
private def h416 : HereWit := (DF 7)
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_421 2 [T,T,F,F,T] h416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_421 2 F [F,T,T,F,F,T] t417 = true := rfl
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_421 2 F [T,T,T,F,F,T] t418 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_421 2 F [T,T,F,F,T] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t412 : ShortTree := SN (some h413) t414 t415
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_421 2 F [T,F,F,T] t412 = true := checkShortTree_node_of h413_ok t414_ok t415_ok
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_421 2 F [F,F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t419 : ShortTree := (PR 7 0)
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_421 2 F [T,F,T] t419 = true := rfl
private def t407 : ShortTree := SN (some h408) t409 t419
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_421 2 F [F,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t419_ok
private def t420 : ShortTree := (PR 7 0)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_421 2 F [T,T] t420 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t420
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_421 2 F [T] t405 = true := checkShortTree_node_of h406_ok t407_ok t420_ok
private def t403 : ShortTree := SN none t404 t405
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_421 2 F [] t403 = true := checkShortTree_node_of rfl t404_ok t405_ok
private theorem st_421_ok : ∃ st mv, certSigmaS10Tbl.get 421 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_421) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t403) rfl (checkSigmaMove_freeze_of rfl rfl t403_ok)

private def st_422 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] [])] 1)
private def t422 : ShortTree := (PR 7 0)
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_422 2 F [F] t422 = true := rfl
private def h424 : HereWit := (DF 7)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_422 2 [T] h424 = true := rfl
private def h426 : HereWit := (DF 7)
private theorem h426_ok : checkHereWit certSigmaS10Tbl st_422 2 [F,T] h426 = true := rfl
private def h428 : HereWit := (DF 7)
private theorem h428_ok : checkHereWit certSigmaS10Tbl st_422 2 [F,F,T] h428 = true := rfl
private def t429 : ShortTree := PF
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_422 2 F [F,F,F,T] t429 = true := rfl
private def h431 : HereWit := (DF 7)
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_422 2 [T,F,F,T] h431 = true := rfl
private def t432 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_422 2 F [F,T,F,F,T] t432 = true := rfl
private def h434 : HereWit := (DF 7)
private theorem h434_ok : checkHereWit certSigmaS10Tbl st_422 2 [T,T,F,F,T] h434 = true := rfl
private def t435 : ShortTree := (SN (some (DF 7)) (PR 7 0) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_422 2 F [F,T,T,F,F,T] t435 = true := rfl
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_422 2 F [T,T,T,F,F,T] t436 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_422 2 F [T,T,F,F,T] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_422 2 F [T,F,F,T] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t427 : ShortTree := SN (some h428) t429 t430
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_422 2 F [F,F,T] t427 = true := checkShortTree_node_of h428_ok t429_ok t430_ok
private def t437 : ShortTree := (PR 7 0)
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_422 2 F [T,F,T] t437 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t437
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_422 2 F [F,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t437_ok
private def t438 : ShortTree := (PR 7 0)
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_422 2 F [T,T] t438 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t438
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_422 2 F [T] t423 = true := checkShortTree_node_of h424_ok t425_ok t438_ok
private def t421 : ShortTree := SN none t422 t423
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_422 2 F [] t421 = true := checkShortTree_node_of rfl t422_ok t423_ok
private theorem st_422_ok : ∃ st mv, certSigmaS10Tbl.get 422 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_422) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t421) rfl (checkSigmaMove_freeze_of rfl rfl t421_ok)

private def sl8 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 423 sl8 = true := rfl

private def st_424 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [] [])] 1)
private def t439 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_424 1 T [] t439 = true := rfl
private theorem st_424_ok : ∃ st mv, certSigmaS10Tbl.get 424 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_424) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t439) rfl (checkSigmaMove_freeze_of rfl rfl t439_ok)

private def st_425 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F] [T,F,F,T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F] [T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F] [T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F]] [] [])] 1)
private def t440 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_425 1 T [] t440 = true := rfl
private theorem st_425_ok : ∃ st mv, certSigmaS10Tbl.get 425 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_425) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t440) rfl (checkSigmaMove_freeze_of rfl rfl t440_ok)

private def st_426 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F]] [] [])] 1)
private def t441 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_426 1 T [] t441 = true := rfl
private theorem st_426_ok : ∃ st mv, certSigmaS10Tbl.get 426 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_426) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_427 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [] [])] 1)
private def t442 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_427 1 T [] t442 = true := rfl
private theorem st_427_ok : ∃ st mv, certSigmaS10Tbl.get 427 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_427) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t442) rfl (checkSigmaMove_freeze_of rfl rfl t442_ok)

private def st_428 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] [])] 1)
private def t443 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_428 1 T [] t443 = true := rfl
private theorem st_428_ok : ∃ st mv, certSigmaS10Tbl.get 428 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_428) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t443) rfl (checkSigmaMove_freeze_of rfl rfl t443_ok)

private def st_429 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T]] [] [])] 1)
private def t445 : ShortTree := (PL 4 0)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_429 1 T [F] t445 = true := rfl
private def h447 : HereWit := (DF 4)
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_429 1 [T] h447 = true := rfl
private def h449 : HereWit := (DF 4)
private theorem h449_ok : checkHereWit certSigmaS10Tbl st_429 1 [T,F] h449 = true := rfl
private def h451 : HereWit := (DF 4)
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_429 1 [T,F,F] h451 = true := rfl
private def t452 : ShortTree := PF
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,F,F,F] t452 = true := rfl
private def h454 : HereWit := (DF 4)
private theorem h454_ok : checkHereWit certSigmaS10Tbl st_429 1 [T,F,F,T] h454 = true := rfl
private def t455 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,F,F,T,F] t455 = true := rfl
private def t456 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 559 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,F,F,T,T] t456 = true := rfl
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,F,F,T] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,F,F] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t457 : ShortTree := (PL 4 0)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,F,T] t457 = true := rfl
private def t448 : ShortTree := SN (some h449) t450 t457
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,F] t448 = true := checkShortTree_node_of h449_ok t450_ok t457_ok
private def t458 : ShortTree := (PL 4 0)
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T,T] t458 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t458
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_429 1 T [T] t446 = true := checkShortTree_node_of h447_ok t448_ok t458_ok
private def t444 : ShortTree := SN none t445 t446
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_429 1 T [] t444 = true := checkShortTree_node_of rfl t445_ok t446_ok
private theorem st_429_ok : ∃ st mv, certSigmaS10Tbl.get 429 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_429) (mv := MF 1 T (LS (SW 558 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t444) rfl (checkSigmaMove_freeze_of rfl rfl t444_ok)

private def st_430 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 0)
private def t460 : ShortTree := (PL 0 0)
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_430 0 T [F] t460 = true := rfl
private def h462 : HereWit := (DF 0)
private theorem h462_ok : checkHereWit certSigmaS10Tbl st_430 0 [T] h462 = true := rfl
private def h464 : HereWit := (DF 0)
private theorem h464_ok : checkHereWit certSigmaS10Tbl st_430 0 [T,F] h464 = true := rfl
private def h466 : HereWit := (DF 0)
private theorem h466_ok : checkHereWit certSigmaS10Tbl st_430 0 [T,F,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,F,F,F] t467 = true := rfl
private def h469 : HereWit := (DF 0)
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_430 0 [T,F,F,T] h469 = true := rfl
private def t470 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,F,F,T,F] t470 = true := rfl
private def t471 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 1 0))) PF) PF)) PF) PF)
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,F,F,T,T] t471 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,F,F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,F,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t472 : ShortTree := (PL 0 0)
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,F,T] t472 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t472
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,F] t463 = true := checkShortTree_node_of h464_ok t465_ok t472_ok
private def t473 : ShortTree := (PL 0 0)
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T,T] t473 = true := rfl
private def t461 : ShortTree := SN (some h462) t463 t473
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_430 0 T [T] t461 = true := checkShortTree_node_of h462_ok t463_ok t473_ok
private def t459 : ShortTree := SN none t460 t461
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_430 0 T [] t459 = true := checkShortTree_node_of rfl t460_ok t461_ok
private theorem st_430_ok : ∃ st mv, certSigmaS10Tbl.get 430 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_430) (mv := MF 0 T (LS (SW 560 0 1 0 0 [0,1,2,3,4,5,6,7])) t459) rfl (checkSigmaMove_freeze_of rfl rfl t459_ok)

private def st_431 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T]] [] [])] 1)
private def h476 : HereWit := (DF 4)
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_431 1 [F] h476 = true := rfl
private def h478 : HereWit := (DF 4)
private theorem h478_ok : checkHereWit certSigmaS10Tbl st_431 1 [F,F] h478 = true := rfl
private def t479 : ShortTree := PF
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,F] t479 = true := rfl
private def h481 : HereWit := (DF 4)
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_431 1 [F,F,T] h481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) PF))) PF) PF)))
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,F] t482 = true := rfl
private def h484 : HereWit := (DF 4)
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_431 1 [F,F,T,T] h484 = true := rfl
private def h486 : HereWit := (DF 4)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_431 1 [F,F,T,T,F] h486 = true := rfl
private def h488 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_431 1 [F,F,T,T,F,F] h488 = true := rfl
private def t489 : ShortTree := PF
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,T,F,F,F] t489 = true := rfl
private def t490 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,T,F,F,T] t490 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,T,F,F] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,T,F,T] t491 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t491
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,T,F] t485 = true := checkShortTree_node_of h486_ok t487_ok t491_ok
private def t492 : ShortTree := PF
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,T,T] t492 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t492
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T,T] t483 = true := checkShortTree_node_of h484_ok t485_ok t492_ok
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,F] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t493 : ShortTree := (PL 4 0)
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F,T] t493 = true := rfl
private def t475 : ShortTree := SN (some h476) t477 t493
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_431 1 T [F] t475 = true := checkShortTree_node_of h476_ok t477_ok t493_ok
private def t494 : ShortTree := (PL 4 0)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_431 1 T [T] t494 = true := rfl
private def t474 : ShortTree := SN none t475 t494
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_431 1 T [] t474 = true := checkShortTree_node_of rfl t475_ok t494_ok
private theorem st_431_ok : ∃ st mv, certSigmaS10Tbl.get 431 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_431) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t474) rfl (checkSigmaMove_freeze_of rfl rfl t474_ok)

private def st_432 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F]] [] [])] 1)
private def lst_432 : SState := ⟨st_432.frags, setBit4 st_432.lmask 2⟩
private def d495_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d495_tl_ok : checkDesubChildren certSigmaS10Tbl lst_432 A0 0 T 4 d495_tl = true := rfl
private def d496 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d496_ok : checkDesubTree certSigmaS10Tbl lst_432 (A0.setS 0 3) d496 = true := rfl
private def d495_l3 : List DesubTree := d496 :: d495_tl
private theorem d495_l3_ok : checkDesubChildren certSigmaS10Tbl lst_432 A0 0 T 3 d495_l3 = true := checkDesubChildren_cons_of d496_ok d495_tl_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl lst_432 (A0.setS 0 2) d497 = true := rfl
private def d495_l2 : List DesubTree := d497 :: d495_l3
private theorem d495_l2_ok : checkDesubChildren certSigmaS10Tbl lst_432 A0 0 T 2 d495_l2 = true := checkDesubChildren_cons_of d497_ok d495_l3_ok
private def d498 : DesubTree := (DL 0)
private theorem d498_ok : checkDesubTree certSigmaS10Tbl lst_432 (A0.setS 0 1) d498 = true := rfl
private def d495_l1 : List DesubTree := d498 :: d495_l2
private theorem d495_l1_ok : checkDesubChildren certSigmaS10Tbl lst_432 A0 0 T 1 d495_l1 = true := checkDesubChildren_cons_of d498_ok d495_l2_ok
private def d499 : DesubTree := (DL 0)
private theorem d499_ok : checkDesubTree certSigmaS10Tbl lst_432 (A0.setS 0 0) d499 = true := rfl
private def d495_l0 : List DesubTree := d499 :: d495_l1
private theorem d495_l0_ok : checkDesubChildren certSigmaS10Tbl lst_432 A0 0 T 0 d495_l0 = true := checkDesubChildren_cons_of d499_ok d495_l1_ok
private def d495 : DesubTree := BS 0 d495_l0
private theorem d495_ok : checkDesubTree certSigmaS10Tbl lst_432 A0 d495 = true := checkDesubTree_branchS_of rfl d495_l0_ok
private def h502 : HereWit := (DF 7)
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_432 2 [F] h502 = true := rfl
private def t503 : ShortTree := (PL 7 0)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,F] t503 = true := rfl
private def h505 : HereWit := (DF 7)
private theorem h505_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T] h505 = true := rfl
private def h507 : HereWit := (DF 7)
private theorem h507_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,F] h507 = true := rfl
private def t508 : ShortTree := (PL 7 0)
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,F] t508 = true := rfl
private def h510 : HereWit := (DF 7)
private theorem h510_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,F,T] h510 = true := rfl
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,F] t511 = true := rfl
private def h513 : HereWit := (DF 7)
private theorem h513_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,F,T,T] h513 = true := rfl
private def h515 : HereWit := (DF 7)
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,F,T,T,F] h515 = true := rfl
private def h517 : HereWit := (DF 7)
private theorem h517_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,F,T,T,F,F] h517 = true := rfl
private def t518 : ShortTree := PF
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,F,F,F] t518 = true := rfl
private def h520 : HereWit := (DF 7)
private theorem h520_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,F,T,T,F,F,T] h520 = true := rfl
private def t521 : ShortTree := (PL 7 0)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,F,F,T,F] t521 = true := rfl
private def t522 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 7))) PF) PF)
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,F,F,T,T] t522 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t522
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,F,F,T] t519 = true := checkShortTree_node_of h520_ok t521_ok t522_ok
private def t516 : ShortTree := SN (some h517) t518 t519
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,F,F] t516 = true := checkShortTree_node_of h517_ok t518_ok t519_ok
private def t523 : ShortTree := PF
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,F,T] t523 = true := rfl
private def t514 : ShortTree := SN (some h515) t516 t523
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,F] t514 = true := checkShortTree_node_of h515_ok t516_ok t523_ok
private def t524 : ShortTree := PF
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T,T] t524 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t524
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T,T] t512 = true := checkShortTree_node_of h513_ok t514_ok t524_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F,T] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t506 : ShortTree := SN (some h507) t508 t509
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,F] t506 = true := checkShortTree_node_of h507_ok t508_ok t509_ok
private def h526 : HereWit := (DF 7)
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,T] h526 = true := rfl
private def h528 : HereWit := (DF 7)
private theorem h528_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,T,F] h528 = true := rfl
private def h530 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,T,F,F] h530 = true := rfl
private def t531 : ShortTree := PF
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,F] t531 = true := rfl
private def h533 : HereWit := (DF 7)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,T,F,F,T] h533 = true := rfl
private def h535 : HereWit := (DF 7)
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,T,F,F,T,F] h535 = true := rfl
private def h537 : HereWit := (DF 7)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,T,F,F,T,F,F] h537 = true := rfl
private def t538 : ShortTree := PF
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,F,F,F] t538 = true := rfl
private def h540 : HereWit := (DF 7)
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_432 2 [F,T,T,F,F,T,F,F,T] h540 = true := rfl
private def t541 : ShortTree := (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 7))))
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,F,F,T,F] t541 = true := rfl
private def t542 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF)
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,F,F,T,T] t542 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,F,F,T] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,F,F] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t543 : ShortTree := (PL 7 0)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,F,T] t543 = true := rfl
private def t534 : ShortTree := SN (some h535) t536 t543
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t543_ok
private def t544 : ShortTree := (PL 7 0)
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T,T] t544 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t544
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F,T] t532 = true := checkShortTree_node_of h533_ok t534_ok t544_ok
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t545 : ShortTree := PF
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F,T] t545 = true := rfl
private def t527 : ShortTree := SN (some h528) t529 t545
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,F] t527 = true := checkShortTree_node_of h528_ok t529_ok t545_ok
private def t546 : ShortTree := PF
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T,T] t546 = true := rfl
private def t525 : ShortTree := SN (some h526) t527 t546
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T,T] t525 = true := checkShortTree_node_of h526_ok t527_ok t546_ok
private def t504 : ShortTree := SN (some h505) t506 t525
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F,T] t504 = true := checkShortTree_node_of h505_ok t506_ok t525_ok
private def t501 : ShortTree := SN (some h502) t503 t504
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_432 2 T [F] t501 = true := checkShortTree_node_of h502_ok t503_ok t504_ok
private def t547 : ShortTree := (PL 7 0)
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_432 2 T [T] t547 = true := rfl
private def t500 : ShortTree := SN none t501 t547
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_432 2 T [] t500 = true := checkShortTree_node_of rfl t501_ok t547_ok
private theorem st_432_ok : ∃ st mv, certSigmaS10Tbl.get 432 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_432) (mv := MF 2 T (LD d495) t500) rfl (checkSigmaMove_freeze_of rfl d495_ok t500_ok)

private def st_433 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F]] [] [])] 1)
private def lst_433 : SState := ⟨st_433.frags, setBit4 st_433.lmask 2⟩
private def d548_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])]
private theorem d548_tl_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 9 d548_tl = true := rfl
private def d549 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d549_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 8) d549 = true := rfl
private def d548_l8 : List DesubTree := d549 :: d548_tl
private theorem d548_l8_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 8 d548_l8 = true := checkDesubChildren_cons_of d549_ok d548_tl_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 7) d550 = true := rfl
private def d548_l7 : List DesubTree := d550 :: d548_l8
private theorem d548_l7_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 7 d548_l7 = true := checkDesubChildren_cons_of d550_ok d548_l8_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 6) d551 = true := rfl
private def d548_l6 : List DesubTree := d551 :: d548_l7
private theorem d548_l6_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 6 d548_l6 = true := checkDesubChildren_cons_of d551_ok d548_l7_ok
private def d552 : DesubTree := (DL 0)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 5) d552 = true := rfl
private def d548_l5 : List DesubTree := d552 :: d548_l6
private theorem d548_l5_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 5 d548_l5 = true := checkDesubChildren_cons_of d552_ok d548_l6_ok
private def d553 : DesubTree := (DL 0)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 4) d553 = true := rfl
private def d548_l4 : List DesubTree := d553 :: d548_l5
private theorem d548_l4_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 4 d548_l4 = true := checkDesubChildren_cons_of d553_ok d548_l5_ok
private def d554 : DesubTree := (DL 0)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 3) d554 = true := rfl
private def d548_l3 : List DesubTree := d554 :: d548_l4
private theorem d548_l3_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 3 d548_l3 = true := checkDesubChildren_cons_of d554_ok d548_l4_ok
private def d555 : DesubTree := (DL 0)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 2) d555 = true := rfl
private def d548_l2 : List DesubTree := d555 :: d548_l3
private theorem d548_l2_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 2 d548_l2 = true := checkDesubChildren_cons_of d555_ok d548_l3_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 1) d556 = true := rfl
private def d548_l1 : List DesubTree := d556 :: d548_l2
private theorem d548_l1_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 1 d548_l1 = true := checkDesubChildren_cons_of d556_ok d548_l2_ok
private def d557 : DesubTree := (DL 0)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl lst_433 (A0.setS 0 0) d557 = true := rfl
private def d548_l0 : List DesubTree := d557 :: d548_l1
private theorem d548_l0_ok : checkDesubChildren certSigmaS10Tbl lst_433 A0 0 T 0 d548_l0 = true := checkDesubChildren_cons_of d557_ok d548_l1_ok
private def d548 : DesubTree := BS 0 d548_l0
private theorem d548_ok : checkDesubTree certSigmaS10Tbl lst_433 A0 d548 = true := checkDesubTree_branchS_of rfl d548_l0_ok
private def t559 : ShortTree := (PL 7 0)
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_433 2 T [F] t559 = true := rfl
private def h561 : HereWit := (DF 7)
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_433 2 [T] h561 = true := rfl
private def h563 : HereWit := (DF 7)
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,F] h563 = true := rfl
private def t564 : ShortTree := (PL 7 0)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,F] t564 = true := rfl
private def h566 : HereWit := (DF 7)
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,F,T] h566 = true := rfl
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,F] t567 = true := rfl
private def h569 : HereWit := (DF 7)
private theorem h569_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,F,T,T] h569 = true := rfl
private def h571 : HereWit := (DF 7)
private theorem h571_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,F,T,T,F] h571 = true := rfl
private def h573 : HereWit := (DF 7)
private theorem h573_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,F,T,T,F,F] h573 = true := rfl
private def t574 : ShortTree := PF
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,F,F] t574 = true := rfl
private def h576 : HereWit := (DF 7)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,F,T,T,F,F,T] h576 = true := rfl
private def t577 : ShortTree := (PL 7 0)
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,F,T,F] t577 = true := rfl
private def h579 : HereWit := (DF 7)
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,F,T,T,F,F,T,T] h579 = true := rfl
private def t580 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF)
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,F,T,T,F] t580 = true := rfl
private def t581 : ShortTree := PF
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,F,T,T,T] t581 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t581
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,F,T,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t581_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,F,T] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t572 : ShortTree := SN (some h573) t574 t575
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,F] t572 = true := checkShortTree_node_of h573_ok t574_ok t575_ok
private def t582 : ShortTree := PF
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F,T] t582 = true := rfl
private def t570 : ShortTree := SN (some h571) t572 t582
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,F] t570 = true := checkShortTree_node_of h571_ok t572_ok t582_ok
private def t583 : ShortTree := PF
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T,T] t583 = true := rfl
private def t568 : ShortTree := SN (some h569) t570 t583
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T,T] t568 = true := checkShortTree_node_of h569_ok t570_ok t583_ok
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def h585 : HereWit := (DF 7)
private theorem h585_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,T] h585 = true := rfl
private def h587 : HereWit := (DF 7)
private theorem h587_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,T,F] h587 = true := rfl
private def h589 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h589_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,T,F,F] h589 = true := rfl
private def t590 : ShortTree := PF
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,F] t590 = true := rfl
private def h592 : HereWit := (DF 7)
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,T,F,F,T] h592 = true := rfl
private def h594 : HereWit := (DF 7)
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,T,F,F,T,F] h594 = true := rfl
private def h596 : HereWit := (DF 7)
private theorem h596_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,T,F,F,T,F,F] h596 = true := rfl
private def t597 : ShortTree := PF
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,F,F,F] t597 = true := rfl
private def h599 : HereWit := (DF 7)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_433 2 [T,T,F,F,T,F,F,T] h599 = true := rfl
private def t600 : ShortTree := (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))) PF (SN (some (DF 7)) (SL (DF 7)) PF)))
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,F,F,T,F] t600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF)
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,F,F,T,T] t601 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,F,F,T] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t595 : ShortTree := SN (some h596) t597 t598
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,F,F] t595 = true := checkShortTree_node_of h596_ok t597_ok t598_ok
private def t602 : ShortTree := (PL 7 0)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,F,T] t602 = true := rfl
private def t593 : ShortTree := SN (some h594) t595 t602
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,F] t593 = true := checkShortTree_node_of h594_ok t595_ok t602_ok
private def t603 : ShortTree := (PL 7 0)
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T,T] t603 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t603
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F,T] t591 = true := checkShortTree_node_of h592_ok t593_ok t603_ok
private def t588 : ShortTree := SN (some h589) t590 t591
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,F] t588 = true := checkShortTree_node_of h589_ok t590_ok t591_ok
private def t604 : ShortTree := PF
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F,T] t604 = true := rfl
private def t586 : ShortTree := SN (some h587) t588 t604
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,F] t586 = true := checkShortTree_node_of h587_ok t588_ok t604_ok
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T,T] t605 = true := rfl
private def t584 : ShortTree := SN (some h585) t586 t605
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T,T] t584 = true := checkShortTree_node_of h585_ok t586_ok t605_ok
private def t560 : ShortTree := SN (some h561) t562 t584
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_433 2 T [T] t560 = true := checkShortTree_node_of h561_ok t562_ok t584_ok
private def t558 : ShortTree := SN none t559 t560
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_433 2 T [] t558 = true := checkShortTree_node_of rfl t559_ok t560_ok
private theorem st_433_ok : ∃ st mv, certSigmaS10Tbl.get 433 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_433) (mv := MF 2 T (LD d548) t558) rfl (checkSigmaMove_freeze_of rfl d548_ok t558_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 434 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 436 sl10 = true := rfl

private def st_437 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [] [])] 1)
private def lst_437 : SState := ⟨st_437.frags, setBit4 st_437.lmask 2⟩
private def d606_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0)]
private theorem d606_tl_ok : checkDesubChildren certSigmaS10Tbl lst_437 A0 0 T 5 d606_tl = true := rfl
private def d607 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d607_ok : checkDesubTree certSigmaS10Tbl lst_437 (A0.setS 0 4) d607 = true := rfl
private def d606_l4 : List DesubTree := d607 :: d606_tl
private theorem d606_l4_ok : checkDesubChildren certSigmaS10Tbl lst_437 A0 0 T 4 d606_l4 = true := checkDesubChildren_cons_of d607_ok d606_tl_ok
private def d608 : DesubTree := (DL 0)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl lst_437 (A0.setS 0 3) d608 = true := rfl
private def d606_l3 : List DesubTree := d608 :: d606_l4
private theorem d606_l3_ok : checkDesubChildren certSigmaS10Tbl lst_437 A0 0 T 3 d606_l3 = true := checkDesubChildren_cons_of d608_ok d606_l4_ok
private def d609 : DesubTree := (DL 0)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl lst_437 (A0.setS 0 2) d609 = true := rfl
private def d606_l2 : List DesubTree := d609 :: d606_l3
private theorem d606_l2_ok : checkDesubChildren certSigmaS10Tbl lst_437 A0 0 T 2 d606_l2 = true := checkDesubChildren_cons_of d609_ok d606_l3_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl lst_437 (A0.setS 0 1) d610 = true := rfl
private def d606_l1 : List DesubTree := d610 :: d606_l2
private theorem d606_l1_ok : checkDesubChildren certSigmaS10Tbl lst_437 A0 0 T 1 d606_l1 = true := checkDesubChildren_cons_of d610_ok d606_l2_ok
private def d611 : DesubTree := (DL 0)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl lst_437 (A0.setS 0 0) d611 = true := rfl
private def d606_l0 : List DesubTree := d611 :: d606_l1
private theorem d606_l0_ok : checkDesubChildren certSigmaS10Tbl lst_437 A0 0 T 0 d606_l0 = true := checkDesubChildren_cons_of d611_ok d606_l1_ok
private def d606 : DesubTree := BS 0 d606_l0
private theorem d606_ok : checkDesubTree certSigmaS10Tbl lst_437 A0 d606 = true := checkDesubTree_branchS_of rfl d606_l0_ok
private def h614 : HereWit := (DF 7)
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_437 2 [F] h614 = true := rfl
private def t615 : ShortTree := (PL 7 0)
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,F] t615 = true := rfl
private def h617 : HereWit := (DF 7)
private theorem h617_ok : checkHereWit certSigmaS10Tbl st_437 2 [F,T] h617 = true := rfl
private def t618 : ShortTree := (PL 7 0)
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,F] t618 = true := rfl
private def h620 : HereWit := (DF 7)
private theorem h620_ok : checkHereWit certSigmaS10Tbl st_437 2 [F,T,T] h620 = true := rfl
private def h622 : HereWit := (DF 7)
private theorem h622_ok : checkHereWit certSigmaS10Tbl st_437 2 [F,T,T,F] h622 = true := rfl
private def h624 : HereWit := (DF 7)
private theorem h624_ok : checkHereWit certSigmaS10Tbl st_437 2 [F,T,T,F,F] h624 = true := rfl
private def t625 : ShortTree := PF
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,F] t625 = true := rfl
private def h627 : HereWit := (DF 7)
private theorem h627_ok : checkHereWit certSigmaS10Tbl st_437 2 [F,T,T,F,F,T] h627 = true := rfl
private def t628 : ShortTree := (PL 7 0)
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,T,F] t628 = true := rfl
private def h630 : HereWit := (DF 7)
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_437 2 [F,T,T,F,F,T,T] h630 = true := rfl
private def h632 : HereWit := (DF 7)
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_437 2 [F,T,T,F,F,T,T,F] h632 = true := rfl
private def t633 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,T,T,F,F] t633 = true := rfl
private def t634 : ShortTree := PF
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,T,T,F,T] t634 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t634
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,T,T,F] t631 = true := checkShortTree_node_of h632_ok t633_ok t634_ok
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,T,T,T] t635 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t635
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,T,T] t629 = true := checkShortTree_node_of h630_ok t631_ok t635_ok
private def t626 : ShortTree := SN (some h627) t628 t629
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F,T] t626 = true := checkShortTree_node_of h627_ok t628_ok t629_ok
private def t623 : ShortTree := SN (some h624) t625 t626
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,F] t623 = true := checkShortTree_node_of h624_ok t625_ok t626_ok
private def t636 : ShortTree := PF
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F,T] t636 = true := rfl
private def t621 : ShortTree := SN (some h622) t623 t636
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,F] t621 = true := checkShortTree_node_of h622_ok t623_ok t636_ok
private def t637 : ShortTree := PF
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T,T] t637 = true := rfl
private def t619 : ShortTree := SN (some h620) t621 t637
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T,T] t619 = true := checkShortTree_node_of h620_ok t621_ok t637_ok
private def t616 : ShortTree := SN (some h617) t618 t619
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F,T] t616 = true := checkShortTree_node_of h617_ok t618_ok t619_ok
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_437 2 T [F] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def h639 : HereWit := (DF 7)
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_437 2 [T] h639 = true := rfl
private def h641 : HereWit := (DF 7)
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_437 2 [T,F] h641 = true := rfl
private def h643 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_437 2 [T,F,F] h643 = true := rfl
private def t644 : ShortTree := PF
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,F] t644 = true := rfl
private def h646 : HereWit := (DF 7)
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_437 2 [T,F,F,T] h646 = true := rfl
private def h648 : HereWit := (DF 7)
private theorem h648_ok : checkHereWit certSigmaS10Tbl st_437 2 [T,F,F,T,F] h648 = true := rfl
private def h650 : HereWit := (DF 7)
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_437 2 [T,F,F,T,F,F] h650 = true := rfl
private def t651 : ShortTree := PF
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,F,F] t651 = true := rfl
private def h653 : HereWit := (DF 7)
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_437 2 [T,F,F,T,F,F,T] h653 = true := rfl
private def h655 : HereWit := (DF 7)
private theorem h655_ok : checkHereWit certSigmaS10Tbl st_437 2 [T,F,F,T,F,F,T,F] h655 = true := rfl
private def t656 : ShortTree := PF
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,F,T,F,F] t656 = true := rfl
private def t657 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,F,T,F,T] t657 = true := rfl
private def t654 : ShortTree := SN (some h655) t656 t657
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,F,T,F] t654 = true := checkShortTree_node_of h655_ok t656_ok t657_ok
private def t658 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF) PF)
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,F,T,T] t658 = true := rfl
private def t652 : ShortTree := SN (some h653) t654 t658
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,F,T] t652 = true := checkShortTree_node_of h653_ok t654_ok t658_ok
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t659 : ShortTree := (PL 7 0)
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F,T] t659 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t659
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,F] t647 = true := checkShortTree_node_of h648_ok t649_ok t659_ok
private def t660 : ShortTree := (PL 7 0)
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T,T] t660 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t660
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t660_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,F] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def t661 : ShortTree := (PL 7 0)
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F,T] t661 = true := rfl
private def t640 : ShortTree := SN (some h641) t642 t661
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,F] t640 = true := checkShortTree_node_of h641_ok t642_ok t661_ok
private def t662 : ShortTree := (PL 7 0)
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T,T] t662 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t662
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_437 2 T [T] t638 = true := checkShortTree_node_of h639_ok t640_ok t662_ok
private def t612 : ShortTree := SN none t613 t638
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_437 2 T [] t612 = true := checkShortTree_node_of rfl t613_ok t638_ok
private theorem st_437_ok : ∃ st mv, certSigmaS10Tbl.get 437 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_437) (mv := MF 2 T (LD d606) t612) rfl (checkSigmaMove_freeze_of rfl d606_ok t612_ok)

private def st_438 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [] [])] 1)
private def t664 : ShortTree := (PL 4 0)
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_438 1 T [F] t664 = true := rfl
private def h666 : HereWit := (DF 4)
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_438 1 [T] h666 = true := rfl
private def t667 : ShortTree := (PL 4 0)
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_438 1 T [T,F] t667 = true := rfl
private def h669 : HereWit := (DF 4)
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_438 1 [T,T] h669 = true := rfl
private def t670 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_438 1 T [T,T,F] t670 = true := rfl
private def t671 : ShortTree := PF
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_438 1 T [T,T,T] t671 = true := rfl
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_438 1 T [T,T] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t665 : ShortTree := SN (some h666) t667 t668
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_438 1 T [T] t665 = true := checkShortTree_node_of h666_ok t667_ok t668_ok
private def t663 : ShortTree := SN none t664 t665
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_438 1 T [] t663 = true := checkShortTree_node_of rfl t664_ok t665_ok
private theorem st_438_ok : ∃ st mv, certSigmaS10Tbl.get 438 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_438) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t663) rfl (checkSigmaMove_freeze_of rfl rfl t663_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 1 0))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 439 sl11 = true := rfl

private def st_440 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [])] 1)
private def t672 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 562 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_440 1 T [] t672 = true := rfl
private theorem st_440_ok : ∃ st mv, certSigmaS10Tbl.get 440 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_440) (mv := MF 1 T (LS (SW 561 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t672) rfl (checkSigmaMove_freeze_of rfl rfl t672_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 563 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 441 sl12 = true := rfl

private def st_442 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [] [])] 1)
private def h675 : HereWit := (DF 4)
private theorem h675_ok : checkHereWit certSigmaS10Tbl st_442 1 [F] h675 = true := rfl
private def h677 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h677_ok : checkHereWit certSigmaS10Tbl st_442 1 [F,F] h677 = true := rfl
private def t678 : ShortTree := PF
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,F] t678 = true := rfl
private def h680 : HereWit := (DF 4)
private theorem h680_ok : checkHereWit certSigmaS10Tbl st_442 1 [F,F,T] h680 = true := rfl
private def h682 : HereWit := (DF 4)
private theorem h682_ok : checkHereWit certSigmaS10Tbl st_442 1 [F,F,T,F] h682 = true := rfl
private def h684 : HereWit := (DF 4)
private theorem h684_ok : checkHereWit certSigmaS10Tbl st_442 1 [F,F,T,F,F] h684 = true := rfl
private def t685 : ShortTree := PF
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,F,F,F] t685 = true := rfl
private def h687 : HereWit := (DF 4)
private theorem h687_ok : checkHereWit certSigmaS10Tbl st_442 1 [F,F,T,F,F,T] h687 = true := rfl
private def t688 : ShortTree := (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)))
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,F,F,T,F] t688 = true := rfl
private def t689 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,F,F,T,T] t689 = true := rfl
private def t686 : ShortTree := SN (some h687) t688 t689
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,F,F,T] t686 = true := checkShortTree_node_of h687_ok t688_ok t689_ok
private def t683 : ShortTree := SN (some h684) t685 t686
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,F,F] t683 = true := checkShortTree_node_of h684_ok t685_ok t686_ok
private def t690 : ShortTree := (PL 4 0)
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,F,T] t690 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t690
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,F] t681 = true := checkShortTree_node_of h682_ok t683_ok t690_ok
private def t691 : ShortTree := (PL 4 0)
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T,T] t691 = true := rfl
private def t679 : ShortTree := SN (some h680) t681 t691
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F,T] t679 = true := checkShortTree_node_of h680_ok t681_ok t691_ok
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,F] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t692 : ShortTree := (PL 4 0)
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F,T] t692 = true := rfl
private def t674 : ShortTree := SN (some h675) t676 t692
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_442 1 T [F] t674 = true := checkShortTree_node_of h675_ok t676_ok t692_ok
private def t693 : ShortTree := (PL 4 0)
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_442 1 T [T] t693 = true := rfl
private def t673 : ShortTree := SN none t674 t693
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_442 1 T [] t673 = true := checkShortTree_node_of rfl t674_ok t693_ok
private theorem st_442_ok : ∃ st mv, certSigmaS10Tbl.get 442 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_442) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t673) rfl (checkSigmaMove_freeze_of rfl rfl t673_ok)

private def st_443 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] [])] 1)
private def h696 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h696_ok : checkHereWit certSigmaS10Tbl st_443 1 [F] h696 = true := rfl
private def t697 : ShortTree := (PL 4 0)
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,F] t697 = true := rfl
private def h699 : HereWit := (DF 4)
private theorem h699_ok : checkHereWit certSigmaS10Tbl st_443 1 [F,T] h699 = true := rfl
private def h701 : HereWit := (DF 4)
private theorem h701_ok : checkHereWit certSigmaS10Tbl st_443 1 [F,T,F] h701 = true := rfl
private def h703 : HereWit := (DF 4)
private theorem h703_ok : checkHereWit certSigmaS10Tbl st_443 1 [F,T,F,F] h703 = true := rfl
private def t704 : ShortTree := PF
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,F,F,F] t704 = true := rfl
private def h706 : HereWit := (DF 4)
private theorem h706_ok : checkHereWit certSigmaS10Tbl st_443 1 [F,T,F,F,T] h706 = true := rfl
private def t707 : ShortTree := (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,F,F,T,F] t707 = true := rfl
private def t708 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,F,F,T,T] t708 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t708
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,F,F,T] t705 = true := checkShortTree_node_of h706_ok t707_ok t708_ok
private def t702 : ShortTree := SN (some h703) t704 t705
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,F,F] t702 = true := checkShortTree_node_of h703_ok t704_ok t705_ok
private def t709 : ShortTree := (PL 4 0)
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,F,T] t709 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t709
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,F] t700 = true := checkShortTree_node_of h701_ok t702_ok t709_ok
private def t710 : ShortTree := (PL 4 0)
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T,T] t710 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t710
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t710_ok
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_443 1 T [F] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t711 : ShortTree := (PL 4 0)
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_443 1 T [T] t711 = true := rfl
private def t694 : ShortTree := SN none t695 t711
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_443 1 T [] t694 = true := checkShortTree_node_of rfl t695_ok t711_ok
private theorem st_443_ok : ∃ st mv, certSigmaS10Tbl.get 443 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_443) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t694) rfl (checkSigmaMove_freeze_of rfl rfl t694_ok)

private def st_444 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T]] [] [])] 1)
private def h714 : HereWit := (DF 7)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_444 2 [F] h714 = true := rfl
private def h716 : HereWit := (HS (SW 1290 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_444 2 [F,F] h716 = true := rfl
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_444 2 T [F,F,F] t717 = true := rfl
private def t718 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_444 2 T [F,F,T] t718 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_444 2 T [F,F] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t719 : ShortTree := (PL 7 0)
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_444 2 T [F,T] t719 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t719
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_444 2 T [F] t713 = true := checkShortTree_node_of h714_ok t715_ok t719_ok
private def t720 : ShortTree := (PL 7 0)
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_444 2 T [T] t720 = true := rfl
private def t712 : ShortTree := SN none t713 t720
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_444 2 T [] t712 = true := checkShortTree_node_of rfl t713_ok t720_ok
private theorem st_444_ok : ∃ st mv, certSigmaS10Tbl.get 444 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_444) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t712) rfl (checkSigmaMove_freeze_of rfl rfl t712_ok)

private def st_445 : SState := (SS [(SF [0] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F]] [] [])] 1)
private def h723 : HereWit := (HS (SW 1276 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_445 2 [F] h723 = true := rfl
private def t724 : ShortTree := (PL 7 0)
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,F] t724 = true := rfl
private def h726 : HereWit := (DF 7)
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_445 2 [F,T] h726 = true := rfl
private def h728 : HereWit := (DF 7)
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_445 2 [F,T,F] h728 = true := rfl
private def h730 : HereWit := (DF 7)
private theorem h730_ok : checkHereWit certSigmaS10Tbl st_445 2 [F,T,F,F] h730 = true := rfl
private def t731 : ShortTree := PF
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,T,F,F,F] t731 = true := rfl
private def t732 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,T,F,F,T] t732 = true := rfl
private def t729 : ShortTree := SN (some h730) t731 t732
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,T,F,F] t729 = true := checkShortTree_node_of h730_ok t731_ok t732_ok
private def t733 : ShortTree := (PL 7 0)
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,T,F,T] t733 = true := rfl
private def t727 : ShortTree := SN (some h728) t729 t733
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,T,F] t727 = true := checkShortTree_node_of h728_ok t729_ok t733_ok
private def t734 : ShortTree := (PL 7 0)
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,T,T] t734 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t734
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F,T] t725 = true := checkShortTree_node_of h726_ok t727_ok t734_ok
private def t722 : ShortTree := SN (some h723) t724 t725
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_445 2 T [F] t722 = true := checkShortTree_node_of h723_ok t724_ok t725_ok
private def t735 : ShortTree := (PL 7 0)
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_445 2 T [T] t735 = true := rfl
private def t721 : ShortTree := SN none t722 t735
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_445 2 T [] t721 = true := checkShortTree_node_of rfl t722_ok t735_ok
private theorem st_445_ok : ∃ st mv, certSigmaS10Tbl.get 445 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_445) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t721) rfl (checkSigmaMove_freeze_of rfl rfl t721_ok)

private def st_446 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F]] [] [])] 1)
private def t737 : ShortTree := (PL 4 0)
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_446 1 T [F] t737 = true := rfl
private def h739 : HereWit := (DF 4)
private theorem h739_ok : checkHereWit certSigmaS10Tbl st_446 1 [T] h739 = true := rfl
private def h741 : HereWit := (DF 4)
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_446 1 [T,F] h741 = true := rfl
private def h743 : HereWit := (DF 4)
private theorem h743_ok : checkHereWit certSigmaS10Tbl st_446 1 [T,F,F] h743 = true := rfl
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,F,F,F] t744 = true := rfl
private def h746 : HereWit := (DF 4)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_446 1 [T,F,F,T] h746 = true := rfl
private def t747 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 559 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 562 0 2 0 0 [4,0,2,1,3,5,6,7,8])))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,F,F,T,F] t747 = true := rfl
private def t748 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,F,F,T,T] t748 = true := rfl
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,F,F,T] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t742 : ShortTree := SN (some h743) t744 t745
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,F,F] t742 = true := checkShortTree_node_of h743_ok t744_ok t745_ok
private def t749 : ShortTree := (PL 4 0)
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,F,T] t749 = true := rfl
private def t740 : ShortTree := SN (some h741) t742 t749
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,F] t740 = true := checkShortTree_node_of h741_ok t742_ok t749_ok
private def t750 : ShortTree := (PL 4 0)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T,T] t750 = true := rfl
private def t738 : ShortTree := SN (some h739) t740 t750
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_446 1 T [T] t738 = true := checkShortTree_node_of h739_ok t740_ok t750_ok
private def t736 : ShortTree := SN none t737 t738
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_446 1 T [] t736 = true := checkShortTree_node_of rfl t737_ok t738_ok
private theorem st_446_ok : ∃ st mv, certSigmaS10Tbl.get 446 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_446) (mv := MF 1 T (LS (SW 564 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t736) rfl (checkSigmaMove_freeze_of rfl rfl t736_ok)

private def st_447 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [])] 1)
private def h753 : HereWit := (DF 7)
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_447 2 [F] h753 = true := rfl
private def h755 : HereWit := (DF 7)
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_447 2 [F,F] h755 = true := rfl
private def t756 : ShortTree := PF
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,F] t756 = true := rfl
private def h758 : HereWit := (DF 7)
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_447 2 [F,F,T] h758 = true := rfl
private def h760 : HereWit := (DF 7)
private theorem h760_ok : checkHereWit certSigmaS10Tbl st_447 2 [F,F,T,F] h760 = true := rfl
private def t761 : ShortTree := (PL 7 0)
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,F] t761 = true := rfl
private def h763 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_447 2 [F,F,T,F,T] h763 = true := rfl
private def t764 : ShortTree := PF
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,T,F] t764 = true := rfl
private def h766 : HereWit := (DF 7)
private theorem h766_ok : checkHereWit certSigmaS10Tbl st_447 2 [F,F,T,F,T,T] h766 = true := rfl
private def h768 : HereWit := (DF 7)
private theorem h768_ok : checkHereWit certSigmaS10Tbl st_447 2 [F,F,T,F,T,T,F] h768 = true := rfl
private def t769 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF)))
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,T,T,F,F] t769 = true := rfl
private def t770 : ShortTree := PF
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,T,T,F,T] t770 = true := rfl
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,T,T,F] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t771 : ShortTree := PF
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,T,T,T] t771 = true := rfl
private def t765 : ShortTree := SN (some h766) t767 t771
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,T,T] t765 = true := checkShortTree_node_of h766_ok t767_ok t771_ok
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F,T] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t759 : ShortTree := SN (some h760) t761 t762
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,F] t759 = true := checkShortTree_node_of h760_ok t761_ok t762_ok
private def t772 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T,T] t772 = true := rfl
private def t757 : ShortTree := SN (some h758) t759 t772
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F,T] t757 = true := checkShortTree_node_of h758_ok t759_ok t772_ok
private def t754 : ShortTree := SN (some h755) t756 t757
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,F] t754 = true := checkShortTree_node_of h755_ok t756_ok t757_ok
private def t773 : ShortTree := (PL 7 0)
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F,T] t773 = true := rfl
private def t752 : ShortTree := SN (some h753) t754 t773
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_447 2 T [F] t752 = true := checkShortTree_node_of h753_ok t754_ok t773_ok
private def t774 : ShortTree := (PL 7 0)
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_447 2 T [T] t774 = true := rfl
private def t751 : ShortTree := SN none t752 t774
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_447 2 T [] t751 = true := checkShortTree_node_of rfl t752_ok t774_ok
private theorem st_447_ok : ∃ st mv, certSigmaS10Tbl.get 447 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_447) (mv := MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t751) rfl (checkSigmaMove_freeze_of rfl rfl t751_ok)

private def st_448 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F]] [] [])] 1)
private def lst_448 : SState := ⟨st_448.frags, setBit4 st_448.lmask 2⟩
private def d775_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d775_tl_ok : checkDesubChildren certSigmaS10Tbl lst_448 A0 0 T 4 d775_tl = true := rfl
private def d776 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d776_ok : checkDesubTree certSigmaS10Tbl lst_448 (A0.setS 0 3) d776 = true := rfl
private def d775_l3 : List DesubTree := d776 :: d775_tl
private theorem d775_l3_ok : checkDesubChildren certSigmaS10Tbl lst_448 A0 0 T 3 d775_l3 = true := checkDesubChildren_cons_of d776_ok d775_tl_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl lst_448 (A0.setS 0 2) d777 = true := rfl
private def d775_l2 : List DesubTree := d777 :: d775_l3
private theorem d775_l2_ok : checkDesubChildren certSigmaS10Tbl lst_448 A0 0 T 2 d775_l2 = true := checkDesubChildren_cons_of d777_ok d775_l3_ok
private def d778 : DesubTree := (DL 0)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl lst_448 (A0.setS 0 1) d778 = true := rfl
private def d775_l1 : List DesubTree := d778 :: d775_l2
private theorem d775_l1_ok : checkDesubChildren certSigmaS10Tbl lst_448 A0 0 T 1 d775_l1 = true := checkDesubChildren_cons_of d778_ok d775_l2_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl lst_448 (A0.setS 0 0) d779 = true := rfl
private def d775_l0 : List DesubTree := d779 :: d775_l1
private theorem d775_l0_ok : checkDesubChildren certSigmaS10Tbl lst_448 A0 0 T 0 d775_l0 = true := checkDesubChildren_cons_of d779_ok d775_l1_ok
private def d775 : DesubTree := BS 0 d775_l0
private theorem d775_ok : checkDesubTree certSigmaS10Tbl lst_448 A0 d775 = true := checkDesubTree_branchS_of rfl d775_l0_ok
private def h782 : HereWit := (DF 7)
private theorem h782_ok : checkHereWit certSigmaS10Tbl st_448 2 [F] h782 = true := rfl
private def t783 : ShortTree := (PL 7 0)
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,F] t783 = true := rfl
private def h785 : HereWit := (DF 7)
private theorem h785_ok : checkHereWit certSigmaS10Tbl st_448 2 [F,T] h785 = true := rfl
private def h787 : HereWit := (DF 7)
private theorem h787_ok : checkHereWit certSigmaS10Tbl st_448 2 [F,T,F] h787 = true := rfl
private def t788 : ShortTree := (PL 7 0)
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,F] t788 = true := rfl
private def h790 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h790_ok : checkHereWit certSigmaS10Tbl st_448 2 [F,T,F,T] h790 = true := rfl
private def t791 : ShortTree := PF
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,F] t791 = true := rfl
private def h793 : HereWit := (DF 7)
private theorem h793_ok : checkHereWit certSigmaS10Tbl st_448 2 [F,T,F,T,T] h793 = true := rfl
private def h795 : HereWit := (DF 7)
private theorem h795_ok : checkHereWit certSigmaS10Tbl st_448 2 [F,T,F,T,T,F] h795 = true := rfl
private def h797 : HereWit := (DF 7)
private theorem h797_ok : checkHereWit certSigmaS10Tbl st_448 2 [F,T,F,T,T,F,F] h797 = true := rfl
private def t798 : ShortTree := PF
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,F,F,F] t798 = true := rfl
private def h800 : HereWit := (DF 7)
private theorem h800_ok : checkHereWit certSigmaS10Tbl st_448 2 [F,T,F,T,T,F,F,T] h800 = true := rfl
private def t801 : ShortTree := (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) PF)))
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,F,F,T,F] t801 = true := rfl
private def t802 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF)
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,F,F,T,T] t802 = true := rfl
private def t799 : ShortTree := SN (some h800) t801 t802
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,F,F,T] t799 = true := checkShortTree_node_of h800_ok t801_ok t802_ok
private def t796 : ShortTree := SN (some h797) t798 t799
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,F,F] t796 = true := checkShortTree_node_of h797_ok t798_ok t799_ok
private def t803 : ShortTree := PF
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,F,T] t803 = true := rfl
private def t794 : ShortTree := SN (some h795) t796 t803
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,F] t794 = true := checkShortTree_node_of h795_ok t796_ok t803_ok
private def t804 : ShortTree := PF
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T,T] t804 = true := rfl
private def t792 : ShortTree := SN (some h793) t794 t804
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T,T] t792 = true := checkShortTree_node_of h793_ok t794_ok t804_ok
private def t789 : ShortTree := SN (some h790) t791 t792
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F,T] t789 = true := checkShortTree_node_of h790_ok t791_ok t792_ok
private def t786 : ShortTree := SN (some h787) t788 t789
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,F] t786 = true := checkShortTree_node_of h787_ok t788_ok t789_ok
private def t805 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T,T] t805 = true := rfl
private def t784 : ShortTree := SN (some h785) t786 t805
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F,T] t784 = true := checkShortTree_node_of h785_ok t786_ok t805_ok
private def t781 : ShortTree := SN (some h782) t783 t784
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_448 2 T [F] t781 = true := checkShortTree_node_of h782_ok t783_ok t784_ok
private def t806 : ShortTree := (PL 7 0)
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_448 2 T [T] t806 = true := rfl
private def t780 : ShortTree := SN none t781 t806
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_448 2 T [] t780 = true := checkShortTree_node_of rfl t781_ok t806_ok
private theorem st_448_ok : ∃ st mv, certSigmaS10Tbl.get 448 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_448) (mv := MF 2 T (LD d775) t780) rfl (checkSigmaMove_freeze_of rfl d775_ok t780_ok)

private def st_449 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F]] [] [])] 1)
private def lst_449 : SState := ⟨st_449.frags, setBit4 st_449.lmask 2⟩
private def d807_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0)])]
private theorem d807_tl_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 9 d807_tl = true := rfl
private def d808 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d808_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 8) d808 = true := rfl
private def d807_l8 : List DesubTree := d808 :: d807_tl
private theorem d807_l8_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 8 d807_l8 = true := checkDesubChildren_cons_of d808_ok d807_tl_ok
private def d809 : DesubTree := (DL 0)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 7) d809 = true := rfl
private def d807_l7 : List DesubTree := d809 :: d807_l8
private theorem d807_l7_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 7 d807_l7 = true := checkDesubChildren_cons_of d809_ok d807_l8_ok
private def d810 : DesubTree := (DL 0)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 6) d810 = true := rfl
private def d807_l6 : List DesubTree := d810 :: d807_l7
private theorem d807_l6_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 6 d807_l6 = true := checkDesubChildren_cons_of d810_ok d807_l7_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 5) d811 = true := rfl
private def d807_l5 : List DesubTree := d811 :: d807_l6
private theorem d807_l5_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 5 d807_l5 = true := checkDesubChildren_cons_of d811_ok d807_l6_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 4) d812 = true := rfl
private def d807_l4 : List DesubTree := d812 :: d807_l5
private theorem d807_l4_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 4 d807_l4 = true := checkDesubChildren_cons_of d812_ok d807_l5_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 3) d813 = true := rfl
private def d807_l3 : List DesubTree := d813 :: d807_l4
private theorem d807_l3_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 3 d807_l3 = true := checkDesubChildren_cons_of d813_ok d807_l4_ok
private def d814 : DesubTree := (DL 0)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 2) d814 = true := rfl
private def d807_l2 : List DesubTree := d814 :: d807_l3
private theorem d807_l2_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 2 d807_l2 = true := checkDesubChildren_cons_of d814_ok d807_l3_ok
private def d815 : DesubTree := (DL 0)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 1) d815 = true := rfl
private def d807_l1 : List DesubTree := d815 :: d807_l2
private theorem d807_l1_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 1 d807_l1 = true := checkDesubChildren_cons_of d815_ok d807_l2_ok
private def d816 : DesubTree := (DL 0)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl lst_449 (A0.setS 0 0) d816 = true := rfl
private def d807_l0 : List DesubTree := d816 :: d807_l1
private theorem d807_l0_ok : checkDesubChildren certSigmaS10Tbl lst_449 A0 0 T 0 d807_l0 = true := checkDesubChildren_cons_of d816_ok d807_l1_ok
private def d807 : DesubTree := BS 0 d807_l0
private theorem d807_ok : checkDesubTree certSigmaS10Tbl lst_449 A0 d807 = true := checkDesubTree_branchS_of rfl d807_l0_ok
private def t818 : ShortTree := (PL 7 0)
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_449 2 T [F] t818 = true := rfl
private def h820 : HereWit := (DF 7)
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_449 2 [T] h820 = true := rfl
private def h822 : HereWit := (DF 7)
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_449 2 [T,F] h822 = true := rfl
private def t823 : ShortTree := (PL 7 0)
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,F] t823 = true := rfl
private def h825 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)])]))
private theorem h825_ok : checkHereWit certSigmaS10Tbl st_449 2 [T,F,T] h825 = true := rfl
private def t826 : ShortTree := PF
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,F] t826 = true := rfl
private def h828 : HereWit := (DF 7)
private theorem h828_ok : checkHereWit certSigmaS10Tbl st_449 2 [T,F,T,T] h828 = true := rfl
private def h830 : HereWit := (DF 7)
private theorem h830_ok : checkHereWit certSigmaS10Tbl st_449 2 [T,F,T,T,F] h830 = true := rfl
private def h832 : HereWit := (DF 7)
private theorem h832_ok : checkHereWit certSigmaS10Tbl st_449 2 [T,F,T,T,F,F] h832 = true := rfl
private def t833 : ShortTree := PF
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,F,F] t833 = true := rfl
private def h835 : HereWit := (DF 7)
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_449 2 [T,F,T,T,F,F,T] h835 = true := rfl
private def h837 : HereWit := (DF 7)
private theorem h837_ok : checkHereWit certSigmaS10Tbl st_449 2 [T,F,T,T,F,F,T,F] h837 = true := rfl
private def t838 : ShortTree := PF
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,F,T,F,F] t838 = true := rfl
private def t839 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)])]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,F,T,F,T] t839 = true := rfl
private def t836 : ShortTree := SN (some h837) t838 t839
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,F,T,F] t836 = true := checkShortTree_node_of h837_ok t838_ok t839_ok
private def t840 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF) PF)
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,F,T,T] t840 = true := rfl
private def t834 : ShortTree := SN (some h835) t836 t840
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,F,T] t834 = true := checkShortTree_node_of h835_ok t836_ok t840_ok
private def t831 : ShortTree := SN (some h832) t833 t834
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,F] t831 = true := checkShortTree_node_of h832_ok t833_ok t834_ok
private def t841 : ShortTree := PF
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F,T] t841 = true := rfl
private def t829 : ShortTree := SN (some h830) t831 t841
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,F] t829 = true := checkShortTree_node_of h830_ok t831_ok t841_ok
private def t842 : ShortTree := PF
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T,T] t842 = true := rfl
private def t827 : ShortTree := SN (some h828) t829 t842
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T,T] t827 = true := checkShortTree_node_of h828_ok t829_ok t842_ok
private def t824 : ShortTree := SN (some h825) t826 t827
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F,T] t824 = true := checkShortTree_node_of h825_ok t826_ok t827_ok
private def t821 : ShortTree := SN (some h822) t823 t824
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,F] t821 = true := checkShortTree_node_of h822_ok t823_ok t824_ok
private def t843 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T,T] t843 = true := rfl
private def t819 : ShortTree := SN (some h820) t821 t843
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_449 2 T [T] t819 = true := checkShortTree_node_of h820_ok t821_ok t843_ok
private def t817 : ShortTree := SN none t818 t819
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_449 2 T [] t817 = true := checkShortTree_node_of rfl t818_ok t819_ok
private theorem st_449_ok : ∃ st mv, certSigmaS10Tbl.get 449 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_449) (mv := MF 2 T (LD d807) t817) rfl (checkSigmaMove_freeze_of rfl d807_ok t817_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 450 sl13 = true := rfl

private def st_452 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [] [])] 1)
private def lst_452 : SState := ⟨st_452.frags, setBit4 st_452.lmask 2⟩
private def d844_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d844_tl_ok : checkDesubChildren certSigmaS10Tbl lst_452 A0 0 T 5 d844_tl = true := rfl
private def d845 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d845_ok : checkDesubTree certSigmaS10Tbl lst_452 (A0.setS 0 4) d845 = true := rfl
private def d844_l4 : List DesubTree := d845 :: d844_tl
private theorem d844_l4_ok : checkDesubChildren certSigmaS10Tbl lst_452 A0 0 T 4 d844_l4 = true := checkDesubChildren_cons_of d845_ok d844_tl_ok
private def d846 : DesubTree := (DL 0)
private theorem d846_ok : checkDesubTree certSigmaS10Tbl lst_452 (A0.setS 0 3) d846 = true := rfl
private def d844_l3 : List DesubTree := d846 :: d844_l4
private theorem d844_l3_ok : checkDesubChildren certSigmaS10Tbl lst_452 A0 0 T 3 d844_l3 = true := checkDesubChildren_cons_of d846_ok d844_l4_ok
private def d847 : DesubTree := (DL 0)
private theorem d847_ok : checkDesubTree certSigmaS10Tbl lst_452 (A0.setS 0 2) d847 = true := rfl
private def d844_l2 : List DesubTree := d847 :: d844_l3
private theorem d844_l2_ok : checkDesubChildren certSigmaS10Tbl lst_452 A0 0 T 2 d844_l2 = true := checkDesubChildren_cons_of d847_ok d844_l3_ok
private def d848 : DesubTree := (DL 0)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl lst_452 (A0.setS 0 1) d848 = true := rfl
private def d844_l1 : List DesubTree := d848 :: d844_l2
private theorem d844_l1_ok : checkDesubChildren certSigmaS10Tbl lst_452 A0 0 T 1 d844_l1 = true := checkDesubChildren_cons_of d848_ok d844_l2_ok
private def d849 : DesubTree := (DL 0)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl lst_452 (A0.setS 0 0) d849 = true := rfl
private def d844_l0 : List DesubTree := d849 :: d844_l1
private theorem d844_l0_ok : checkDesubChildren certSigmaS10Tbl lst_452 A0 0 T 0 d844_l0 = true := checkDesubChildren_cons_of d849_ok d844_l1_ok
private def d844 : DesubTree := BS 0 d844_l0
private theorem d844_ok : checkDesubTree certSigmaS10Tbl lst_452 A0 d844 = true := checkDesubTree_branchS_of rfl d844_l0_ok
private def h852 : HereWit := (DF 7)
private theorem h852_ok : checkHereWit certSigmaS10Tbl st_452 2 [F] h852 = true := rfl
private def t853 : ShortTree := (PL 7 0)
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,F] t853 = true := rfl
private def h855 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h855_ok : checkHereWit certSigmaS10Tbl st_452 2 [F,T] h855 = true := rfl
private def t856 : ShortTree := (PL 7 0)
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,F] t856 = true := rfl
private def h858 : HereWit := (DF 7)
private theorem h858_ok : checkHereWit certSigmaS10Tbl st_452 2 [F,T,T] h858 = true := rfl
private def h860 : HereWit := (DF 7)
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_452 2 [F,T,T,F] h860 = true := rfl
private def h862 : HereWit := (DF 7)
private theorem h862_ok : checkHereWit certSigmaS10Tbl st_452 2 [F,T,T,F,F] h862 = true := rfl
private def t863 : ShortTree := PF
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,F] t863 = true := rfl
private def h865 : HereWit := (DF 7)
private theorem h865_ok : checkHereWit certSigmaS10Tbl st_452 2 [F,T,T,F,F,T] h865 = true := rfl
private def h867 : HereWit := (DF 7)
private theorem h867_ok : checkHereWit certSigmaS10Tbl st_452 2 [F,T,T,F,F,T,F] h867 = true := rfl
private def t868 : ShortTree := (PL 7 0)
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,T,F,F] t868 = true := rfl
private def h870 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h870_ok : checkHereWit certSigmaS10Tbl st_452 2 [F,T,T,F,F,T,F,T] h870 = true := rfl
private def t871 : ShortTree := PF
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,T,F,T,F] t871 = true := rfl
private def t872 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,T,F,T,T] t872 = true := rfl
private def t869 : ShortTree := SN (some h870) t871 t872
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,T,F,T] t869 = true := checkShortTree_node_of h870_ok t871_ok t872_ok
private def t866 : ShortTree := SN (some h867) t868 t869
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,T,F] t866 = true := checkShortTree_node_of h867_ok t868_ok t869_ok
private def t873 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF) PF)
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,T,T] t873 = true := rfl
private def t864 : ShortTree := SN (some h865) t866 t873
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F,T] t864 = true := checkShortTree_node_of h865_ok t866_ok t873_ok
private def t861 : ShortTree := SN (some h862) t863 t864
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,F] t861 = true := checkShortTree_node_of h862_ok t863_ok t864_ok
private def t874 : ShortTree := PF
private theorem t874_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F,T] t874 = true := rfl
private def t859 : ShortTree := SN (some h860) t861 t874
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,F] t859 = true := checkShortTree_node_of h860_ok t861_ok t874_ok
private def t875 : ShortTree := PF
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T,T] t875 = true := rfl
private def t857 : ShortTree := SN (some h858) t859 t875
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T,T] t857 = true := checkShortTree_node_of h858_ok t859_ok t875_ok
private def t854 : ShortTree := SN (some h855) t856 t857
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F,T] t854 = true := checkShortTree_node_of h855_ok t856_ok t857_ok
private def t851 : ShortTree := SN (some h852) t853 t854
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_452 2 T [F] t851 = true := checkShortTree_node_of h852_ok t853_ok t854_ok
private def t876 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_452 2 T [T] t876 = true := rfl
private def t850 : ShortTree := SN none t851 t876
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_452 2 T [] t850 = true := checkShortTree_node_of rfl t851_ok t876_ok
private theorem st_452_ok : ∃ st mv, certSigmaS10Tbl.get 452 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_452) (mv := MF 2 T (LD d844) t850) rfl (checkSigmaMove_freeze_of rfl d844_ok t850_ok)

private def st_453 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] [])] 1)
private def t878 : ShortTree := (PL 7 0)
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_453 2 T [F] t878 = true := rfl
private def h880 : HereWit := (DF 7)
private theorem h880_ok : checkHereWit certSigmaS10Tbl st_453 2 [T] h880 = true := rfl
private def t881 : ShortTree := (PL 7 0)
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,F] t881 = true := rfl
private def h883 : HereWit := (DF 7)
private theorem h883_ok : checkHereWit certSigmaS10Tbl st_453 2 [T,T] h883 = true := rfl
private def h885 : HereWit := (DF 7)
private theorem h885_ok : checkHereWit certSigmaS10Tbl st_453 2 [T,T,F] h885 = true := rfl
private def h887 : HereWit := (DF 7)
private theorem h887_ok : checkHereWit certSigmaS10Tbl st_453 2 [T,T,F,F] h887 = true := rfl
private def t888 : ShortTree := PF
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,F,F,F] t888 = true := rfl
private def h890 : HereWit := (DF 7)
private theorem h890_ok : checkHereWit certSigmaS10Tbl st_453 2 [T,T,F,F,T] h890 = true := rfl
private def t891 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF) PF)))
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,F,F,T,F] t891 = true := rfl
private def t892 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,F,F,T,T] t892 = true := rfl
private def t889 : ShortTree := SN (some h890) t891 t892
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,F,F,T] t889 = true := checkShortTree_node_of h890_ok t891_ok t892_ok
private def t886 : ShortTree := SN (some h887) t888 t889
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,F,F] t886 = true := checkShortTree_node_of h887_ok t888_ok t889_ok
private def t893 : ShortTree := PF
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,F,T] t893 = true := rfl
private def t884 : ShortTree := SN (some h885) t886 t893
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,F] t884 = true := checkShortTree_node_of h885_ok t886_ok t893_ok
private def t894 : ShortTree := PF
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T,T] t894 = true := rfl
private def t882 : ShortTree := SN (some h883) t884 t894
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T,T] t882 = true := checkShortTree_node_of h883_ok t884_ok t894_ok
private def t879 : ShortTree := SN (some h880) t881 t882
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_453 2 T [T] t879 = true := checkShortTree_node_of h880_ok t881_ok t882_ok
private def t877 : ShortTree := SN none t878 t879
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_453 2 T [] t877 = true := checkShortTree_node_of rfl t878_ok t879_ok
private theorem st_453_ok : ∃ st mv, certSigmaS10Tbl.get 453 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_453) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0)])) t877) rfl (checkSigmaMove_freeze_of rfl rfl t877_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 1 0))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 454 sl14 = true := rfl

private def st_455 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [])] 1)
private def t895 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_455 1 T [] t895 = true := rfl
private theorem st_455_ok : ∃ st mv, certSigmaS10Tbl.get 455 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_455) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t895) rfl (checkSigmaMove_freeze_of rfl rfl t895_ok)

private def st_456 : SState := (SS [(SF [0] [] [T,F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T] [T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T] [T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T]] [] [])] 1)
private def t897 : ShortTree := (PL 4 0)
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_456 1 T [F] t897 = true := rfl
private def h899 : HereWit := (DF 4)
private theorem h899_ok : checkHereWit certSigmaS10Tbl st_456 1 [T] h899 = true := rfl
private def h901 : HereWit := (DF 4)
private theorem h901_ok : checkHereWit certSigmaS10Tbl st_456 1 [T,F] h901 = true := rfl
private def h903 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h903_ok : checkHereWit certSigmaS10Tbl st_456 1 [T,F,F] h903 = true := rfl
private def t904 : ShortTree := PF
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,F,F,F] t904 = true := rfl
private def h906 : HereWit := (DF 4)
private theorem h906_ok : checkHereWit certSigmaS10Tbl st_456 1 [T,F,F,T] h906 = true := rfl
private def t907 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,F,F,T,F] t907 = true := rfl
private def t908 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,F,F,T,T] t908 = true := rfl
private def t905 : ShortTree := SN (some h906) t907 t908
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,F,F,T] t905 = true := checkShortTree_node_of h906_ok t907_ok t908_ok
private def t902 : ShortTree := SN (some h903) t904 t905
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,F,F] t902 = true := checkShortTree_node_of h903_ok t904_ok t905_ok
private def t909 : ShortTree := (PL 4 0)
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,F,T] t909 = true := rfl
private def t900 : ShortTree := SN (some h901) t902 t909
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,F] t900 = true := checkShortTree_node_of h901_ok t902_ok t909_ok
private def t910 : ShortTree := (PL 4 0)
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T,T] t910 = true := rfl
private def t898 : ShortTree := SN (some h899) t900 t910
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_456 1 T [T] t898 = true := checkShortTree_node_of h899_ok t900_ok t910_ok
private def t896 : ShortTree := SN none t897 t898
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_456 1 T [] t896 = true := checkShortTree_node_of rfl t897_ok t898_ok
private theorem st_456_ok : ∃ st mv, certSigmaS10Tbl.get 456 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_456) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t896) rfl (checkSigmaMove_freeze_of rfl rfl t896_ok)

private def st_457 : SState := (SS [(SF [0] [] [T,F,T,T] [T,F,T,T]),(SF [0,0] [[T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T] [T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T] [T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T]] [] [])] 1)
private def h913 : HereWit := (DF 4)
private theorem h913_ok : checkHereWit certSigmaS10Tbl st_457 1 [F] h913 = true := rfl
private def h915 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h915_ok : checkHereWit certSigmaS10Tbl st_457 1 [F,F] h915 = true := rfl
private def t916 : ShortTree := PF
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_457 1 T [F,F,F] t916 = true := rfl
private def h918 : HereWit := (DF 4)
private theorem h918_ok : checkHereWit certSigmaS10Tbl st_457 1 [F,F,T] h918 = true := rfl
private def t919 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_457 1 T [F,F,T,F] t919 = true := rfl
private def t920 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_457 1 T [F,F,T,T] t920 = true := rfl
private def t917 : ShortTree := SN (some h918) t919 t920
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_457 1 T [F,F,T] t917 = true := checkShortTree_node_of h918_ok t919_ok t920_ok
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_457 1 T [F,F] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def t921 : ShortTree := (PL 4 0)
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_457 1 T [F,T] t921 = true := rfl
private def t912 : ShortTree := SN (some h913) t914 t921
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_457 1 T [F] t912 = true := checkShortTree_node_of h913_ok t914_ok t921_ok
private def t922 : ShortTree := (PL 4 0)
private theorem t922_ok : checkShortTree certSigmaS10Tbl st_457 1 T [T] t922 = true := rfl
private def t911 : ShortTree := SN none t912 t922
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_457 1 T [] t911 = true := checkShortTree_node_of rfl t912_ok t922_ok
private theorem st_457_ok : ∃ st mv, certSigmaS10Tbl.get 457 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_457) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t911) rfl (checkSigmaMove_freeze_of rfl rfl t911_ok)

private def st_458 : SState := (SS [(SF [0] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F]] [] [])] 1)
private def h925 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h925_ok : checkHereWit certSigmaS10Tbl st_458 1 [F] h925 = true := rfl
private def h927 : HereWit := (DF 4)
private theorem h927_ok : checkHereWit certSigmaS10Tbl st_458 1 [F,F] h927 = true := rfl
private def t928 : ShortTree := PF
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_458 1 F [F,F,F] t928 = true := rfl
private def h930 : HereWit := (DF 4)
private theorem h930_ok : checkHereWit certSigmaS10Tbl st_458 1 [T,F,F] h930 = true := rfl
private def t931 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_458 1 F [F,T,F,F] t931 = true := rfl
private def t932 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_458 1 F [T,T,F,F] t932 = true := rfl
private def t929 : ShortTree := SN (some h930) t931 t932
private theorem t929_ok : checkShortTree certSigmaS10Tbl st_458 1 F [T,F,F] t929 = true := checkShortTree_node_of h930_ok t931_ok t932_ok
private def t926 : ShortTree := SN (some h927) t928 t929
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_458 1 F [F,F] t926 = true := checkShortTree_node_of h927_ok t928_ok t929_ok
private def t933 : ShortTree := (PR 4 0)
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_458 1 F [T,F] t933 = true := rfl
private def t924 : ShortTree := SN (some h925) t926 t933
private theorem t924_ok : checkShortTree certSigmaS10Tbl st_458 1 F [F] t924 = true := checkShortTree_node_of h925_ok t926_ok t933_ok
private def t934 : ShortTree := (PR 4 0)
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_458 1 F [T] t934 = true := rfl
private def t923 : ShortTree := SN none t924 t934
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_458 1 F [] t923 = true := checkShortTree_node_of rfl t924_ok t934_ok
private theorem st_458_ok : ∃ st mv, certSigmaS10Tbl.get 458 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_458) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t923) rfl (checkSigmaMove_freeze_of rfl rfl t923_ok)

private def st_459 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F]] [] [])] 1)
private def h937 : HereWit := (DF 4)
private theorem h937_ok : checkHereWit certSigmaS10Tbl st_459 1 [F] h937 = true := rfl
private def h939 : HereWit := (DF 4)
private theorem h939_ok : checkHereWit certSigmaS10Tbl st_459 1 [F,F] h939 = true := rfl
private def t940 : ShortTree := PF
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_459 1 F [F,F,F] t940 = true := rfl
private def h942 : HereWit := (DF 4)
private theorem h942_ok : checkHereWit certSigmaS10Tbl st_459 1 [T,F,F] h942 = true := rfl
private def t943 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 566 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_459 1 F [F,T,F,F] t943 = true := rfl
private def t944 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_459 1 F [T,T,F,F] t944 = true := rfl
private def t941 : ShortTree := SN (some h942) t943 t944
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_459 1 F [T,F,F] t941 = true := checkShortTree_node_of h942_ok t943_ok t944_ok
private def t938 : ShortTree := SN (some h939) t940 t941
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_459 1 F [F,F] t938 = true := checkShortTree_node_of h939_ok t940_ok t941_ok
private def t945 : ShortTree := (PR 4 0)
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_459 1 F [T,F] t945 = true := rfl
private def t936 : ShortTree := SN (some h937) t938 t945
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_459 1 F [F] t936 = true := checkShortTree_node_of h937_ok t938_ok t945_ok
private def t946 : ShortTree := (PR 4 0)
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_459 1 F [T] t946 = true := rfl
private def t935 : ShortTree := SN none t936 t946
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_459 1 F [] t935 = true := checkShortTree_node_of rfl t936_ok t946_ok
private theorem st_459_ok : ∃ st mv, certSigmaS10Tbl.get 459 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_459) (mv := MF 1 F (LS (SW 565 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t935) rfl (checkSigmaMove_freeze_of rfl rfl t935_ok)

private def st_460 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 0)
private def h949 : HereWit := (DF 0)
private theorem h949_ok : checkHereWit certSigmaS10Tbl st_460 0 [F] h949 = true := rfl
private def h951 : HereWit := (DF 0)
private theorem h951_ok : checkHereWit certSigmaS10Tbl st_460 0 [F,F] h951 = true := rfl
private def t952 : ShortTree := PF
private theorem t952_ok : checkShortTree certSigmaS10Tbl st_460 0 F [F,F,F] t952 = true := rfl
private def h954 : HereWit := (DF 0)
private theorem h954_ok : checkHereWit certSigmaS10Tbl st_460 0 [T,F,F] h954 = true := rfl
private def t955 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t955_ok : checkShortTree certSigmaS10Tbl st_460 0 F [F,T,F,F] t955 = true := rfl
private def t956 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_460 0 F [T,T,F,F] t956 = true := rfl
private def t953 : ShortTree := SN (some h954) t955 t956
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_460 0 F [T,F,F] t953 = true := checkShortTree_node_of h954_ok t955_ok t956_ok
private def t950 : ShortTree := SN (some h951) t952 t953
private theorem t950_ok : checkShortTree certSigmaS10Tbl st_460 0 F [F,F] t950 = true := checkShortTree_node_of h951_ok t952_ok t953_ok
private def t957 : ShortTree := (PR 0 0)
private theorem t957_ok : checkShortTree certSigmaS10Tbl st_460 0 F [T,F] t957 = true := rfl
private def t948 : ShortTree := SN (some h949) t950 t957
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_460 0 F [F] t948 = true := checkShortTree_node_of h949_ok t950_ok t957_ok
private def t958 : ShortTree := (PR 0 0)
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_460 0 F [T] t958 = true := rfl
private def t947 : ShortTree := SN none t948 t958
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_460 0 F [] t947 = true := checkShortTree_node_of rfl t948_ok t958_ok
private theorem st_460_ok : ∃ st mv, certSigmaS10Tbl.get 460 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_460) (mv := MF 0 F (LS (SW 567 0 1 0 0 [0,1,2,3,4,5,6,7])) t947) rfl (checkSigmaMove_freeze_of rfl rfl t947_ok)

private def st_461 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T]] [] [])] 1)
private def h961 : HereWit := (DF 4)
private theorem h961_ok : checkHereWit certSigmaS10Tbl st_461 1 [F] h961 = true := rfl
private def h963 : HereWit := (DF 4)
private theorem h963_ok : checkHereWit certSigmaS10Tbl st_461 1 [F,F] h963 = true := rfl
private def t964 : ShortTree := PF
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_461 1 F [F,F,F] t964 = true := rfl
private def h966 : HereWit := (DF 4)
private theorem h966_ok : checkHereWit certSigmaS10Tbl st_461 1 [T,F,F] h966 = true := rfl
private def h968 : HereWit := (DF 4)
private theorem h968_ok : checkHereWit certSigmaS10Tbl st_461 1 [F,T,F,F] h968 = true := rfl
private def h970 : HereWit := (DF 4)
private theorem h970_ok : checkHereWit certSigmaS10Tbl st_461 1 [F,F,T,F,F] h970 = true := rfl
private def t971 : ShortTree := PF
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_461 1 F [F,F,F,T,F,F] t971 = true := rfl
private def h973 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h973_ok : checkHereWit certSigmaS10Tbl st_461 1 [T,F,F,T,F,F] h973 = true := rfl
private def t974 : ShortTree := PF
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_461 1 F [F,T,F,F,T,F,F] t974 = true := rfl
private def t975 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF))) PF) PF)
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_461 1 F [T,T,F,F,T,F,F] t975 = true := rfl
private def t972 : ShortTree := SN (some h973) t974 t975
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_461 1 F [T,F,F,T,F,F] t972 = true := checkShortTree_node_of h973_ok t974_ok t975_ok
private def t969 : ShortTree := SN (some h970) t971 t972
private theorem t969_ok : checkShortTree certSigmaS10Tbl st_461 1 F [F,F,T,F,F] t969 = true := checkShortTree_node_of h970_ok t971_ok t972_ok
private def t976 : ShortTree := PF
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_461 1 F [T,F,T,F,F] t976 = true := rfl
private def t967 : ShortTree := SN (some h968) t969 t976
private theorem t967_ok : checkShortTree certSigmaS10Tbl st_461 1 F [F,T,F,F] t967 = true := checkShortTree_node_of h968_ok t969_ok t976_ok
private def t977 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_461 1 F [T,T,F,F] t977 = true := rfl
private def t965 : ShortTree := SN (some h966) t967 t977
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_461 1 F [T,F,F] t965 = true := checkShortTree_node_of h966_ok t967_ok t977_ok
private def t962 : ShortTree := SN (some h963) t964 t965
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_461 1 F [F,F] t962 = true := checkShortTree_node_of h963_ok t964_ok t965_ok
private def t978 : ShortTree := (PR 4 0)
private theorem t978_ok : checkShortTree certSigmaS10Tbl st_461 1 F [T,F] t978 = true := rfl
private def t960 : ShortTree := SN (some h961) t962 t978
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_461 1 F [F] t960 = true := checkShortTree_node_of h961_ok t962_ok t978_ok
private def t979 : ShortTree := (PR 4 0)
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_461 1 F [T] t979 = true := rfl
private def t959 : ShortTree := SN none t960 t979
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_461 1 F [] t959 = true := checkShortTree_node_of rfl t960_ok t979_ok
private theorem st_461_ok : ∃ st mv, certSigmaS10Tbl.get 461 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_461) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t959) rfl (checkSigmaMove_freeze_of rfl rfl t959_ok)

private def st_462 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [])] 1)
private def t981 : ShortTree := (PL 4 0)
private theorem t981_ok : checkShortTree certSigmaS10Tbl st_462 1 T [F] t981 = true := rfl
private def h983 : HereWit := (DF 4)
private theorem h983_ok : checkHereWit certSigmaS10Tbl st_462 1 [T] h983 = true := rfl
private def t984 : ShortTree := (PL 4 0)
private theorem t984_ok : checkShortTree certSigmaS10Tbl st_462 1 T [T,F] t984 = true := rfl
private def h986 : HereWit := (DF 4)
private theorem h986_ok : checkHereWit certSigmaS10Tbl st_462 1 [T,T] h986 = true := rfl
private def t987 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t987_ok : checkShortTree certSigmaS10Tbl st_462 1 T [T,T,F] t987 = true := rfl
private def t988 : ShortTree := PF
private theorem t988_ok : checkShortTree certSigmaS10Tbl st_462 1 T [T,T,T] t988 = true := rfl
private def t985 : ShortTree := SN (some h986) t987 t988
private theorem t985_ok : checkShortTree certSigmaS10Tbl st_462 1 T [T,T] t985 = true := checkShortTree_node_of h986_ok t987_ok t988_ok
private def t982 : ShortTree := SN (some h983) t984 t985
private theorem t982_ok : checkShortTree certSigmaS10Tbl st_462 1 T [T] t982 = true := checkShortTree_node_of h983_ok t984_ok t985_ok
private def t980 : ShortTree := SN none t981 t982
private theorem t980_ok : checkShortTree certSigmaS10Tbl st_462 1 T [] t980 = true := checkShortTree_node_of rfl t981_ok t982_ok
private theorem st_462_ok : ∃ st mv, certSigmaS10Tbl.get 462 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_462) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t980) rfl (checkSigmaMove_freeze_of rfl rfl t980_ok)

private def sl15 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 463 sl15 = true := rfl

private def st_464 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [] [])] 1)
private def t990 : ShortTree := (PL 4 0)
private theorem t990_ok : checkShortTree certSigmaS10Tbl st_464 1 T [F] t990 = true := rfl
private def h992 : HereWit := (DF 4)
private theorem h992_ok : checkHereWit certSigmaS10Tbl st_464 1 [T] h992 = true := rfl
private def h994 : HereWit := (DF 4)
private theorem h994_ok : checkHereWit certSigmaS10Tbl st_464 1 [T,F] h994 = true := rfl
private def t995 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)))
private theorem t995_ok : checkShortTree certSigmaS10Tbl st_464 1 T [T,F,F] t995 = true := rfl
private def t996 : ShortTree := (PL 4 0)
private theorem t996_ok : checkShortTree certSigmaS10Tbl st_464 1 T [T,F,T] t996 = true := rfl
private def t993 : ShortTree := SN (some h994) t995 t996
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_464 1 T [T,F] t993 = true := checkShortTree_node_of h994_ok t995_ok t996_ok
private def t997 : ShortTree := (PL 4 0)
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_464 1 T [T,T] t997 = true := rfl
private def t991 : ShortTree := SN (some h992) t993 t997
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_464 1 T [T] t991 = true := checkShortTree_node_of h992_ok t993_ok t997_ok
private def t989 : ShortTree := SN none t990 t991
private theorem t989_ok : checkShortTree certSigmaS10Tbl st_464 1 T [] t989 = true := checkShortTree_node_of rfl t990_ok t991_ok
private theorem st_464_ok : ∃ st mv, certSigmaS10Tbl.get 464 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_464) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t989) rfl (checkSigmaMove_freeze_of rfl rfl t989_ok)

private def st_465 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [] [])] 1)
private def h1000 : HereWit := (DF 4)
private theorem h1000_ok : checkHereWit certSigmaS10Tbl st_465 1 [F] h1000 = true := rfl
private def h1002 : HereWit := (DF 4)
private theorem h1002_ok : checkHereWit certSigmaS10Tbl st_465 1 [F,F] h1002 = true := rfl
private def t1003 : ShortTree := PF
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_465 1 T [F,F,F] t1003 = true := rfl
private def h1005 : HereWit := (DF 4)
private theorem h1005_ok : checkHereWit certSigmaS10Tbl st_465 1 [F,F,T] h1005 = true := rfl
private def t1006 : ShortTree := (PL 4 0)
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_465 1 T [F,F,T,F] t1006 = true := rfl
private def t1007 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_465 1 T [F,F,T,T] t1007 = true := rfl
private def t1004 : ShortTree := SN (some h1005) t1006 t1007
private theorem t1004_ok : checkShortTree certSigmaS10Tbl st_465 1 T [F,F,T] t1004 = true := checkShortTree_node_of h1005_ok t1006_ok t1007_ok
private def t1001 : ShortTree := SN (some h1002) t1003 t1004
private theorem t1001_ok : checkShortTree certSigmaS10Tbl st_465 1 T [F,F] t1001 = true := checkShortTree_node_of h1002_ok t1003_ok t1004_ok
private def t1008 : ShortTree := (PL 4 0)
private theorem t1008_ok : checkShortTree certSigmaS10Tbl st_465 1 T [F,T] t1008 = true := rfl
private def t999 : ShortTree := SN (some h1000) t1001 t1008
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_465 1 T [F] t999 = true := checkShortTree_node_of h1000_ok t1001_ok t1008_ok
private def t1009 : ShortTree := (PL 4 0)
private theorem t1009_ok : checkShortTree certSigmaS10Tbl st_465 1 T [T] t1009 = true := rfl
private def t998 : ShortTree := SN none t999 t1009
private theorem t998_ok : checkShortTree certSigmaS10Tbl st_465 1 T [] t998 = true := checkShortTree_node_of rfl t999_ok t1009_ok
private theorem st_465_ok : ∃ st mv, certSigmaS10Tbl.get 465 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_465) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t998) rfl (checkSigmaMove_freeze_of rfl rfl t998_ok)

private def st_466 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F]] [] [])] 1)
private def h1012 : HereWit := (DF 4)
private theorem h1012_ok : checkHereWit certSigmaS10Tbl st_466 1 [F] h1012 = true := rfl
private def h1014 : HereWit := (DF 4)
private theorem h1014_ok : checkHereWit certSigmaS10Tbl st_466 1 [F,F] h1014 = true := rfl
private def t1015 : ShortTree := PF
private theorem t1015_ok : checkShortTree certSigmaS10Tbl st_466 1 F [F,F,F] t1015 = true := rfl
private def h1017 : HereWit := (DF 4)
private theorem h1017_ok : checkHereWit certSigmaS10Tbl st_466 1 [T,F,F] h1017 = true := rfl
private def t1018 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t1018_ok : checkShortTree certSigmaS10Tbl st_466 1 F [F,T,F,F] t1018 = true := rfl
private def t1019 : ShortTree := (PR 4 0)
private theorem t1019_ok : checkShortTree certSigmaS10Tbl st_466 1 F [T,T,F,F] t1019 = true := rfl
private def t1016 : ShortTree := SN (some h1017) t1018 t1019
private theorem t1016_ok : checkShortTree certSigmaS10Tbl st_466 1 F [T,F,F] t1016 = true := checkShortTree_node_of h1017_ok t1018_ok t1019_ok
private def t1013 : ShortTree := SN (some h1014) t1015 t1016
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_466 1 F [F,F] t1013 = true := checkShortTree_node_of h1014_ok t1015_ok t1016_ok
private def t1020 : ShortTree := (PR 4 0)
private theorem t1020_ok : checkShortTree certSigmaS10Tbl st_466 1 F [T,F] t1020 = true := rfl
private def t1011 : ShortTree := SN (some h1012) t1013 t1020
private theorem t1011_ok : checkShortTree certSigmaS10Tbl st_466 1 F [F] t1011 = true := checkShortTree_node_of h1012_ok t1013_ok t1020_ok
private def t1021 : ShortTree := (PR 4 0)
private theorem t1021_ok : checkShortTree certSigmaS10Tbl st_466 1 F [T] t1021 = true := rfl
private def t1010 : ShortTree := SN none t1011 t1021
private theorem t1010_ok : checkShortTree certSigmaS10Tbl st_466 1 F [] t1010 = true := checkShortTree_node_of rfl t1011_ok t1021_ok
private theorem st_466_ok : ∃ st mv, certSigmaS10Tbl.get 466 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_466) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t1010) rfl (checkSigmaMove_freeze_of rfl rfl t1010_ok)

private def st_467 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [])] 1)
private def t1022 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 569 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0))
private theorem t1022_ok : checkShortTree certSigmaS10Tbl st_467 1 F [] t1022 = true := rfl
private theorem st_467_ok : ∃ st mv, certSigmaS10Tbl.get 467 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_467) (mv := MF 1 F (LS (SW 568 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t1022) rfl (checkSigmaMove_freeze_of rfl rfl t1022_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LS (SW 570 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 468 sl16 = true := rfl

private def st_469 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [] [])] 1)
private def h1025 : HereWit := (DF 4)
private theorem h1025_ok : checkHereWit certSigmaS10Tbl st_469 1 [F] h1025 = true := rfl
private def h1027 : HereWit := (DF 4)
private theorem h1027_ok : checkHereWit certSigmaS10Tbl st_469 1 [F,F] h1027 = true := rfl
private def t1028 : ShortTree := PF
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,F] t1028 = true := rfl
private def h1030 : HereWit := (DF 4)
private theorem h1030_ok : checkHereWit certSigmaS10Tbl st_469 1 [F,F,T] h1030 = true := rfl
private def h1032 : HereWit := (DF 4)
private theorem h1032_ok : checkHereWit certSigmaS10Tbl st_469 1 [F,F,T,F] h1032 = true := rfl
private def h1034 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h1034_ok : checkHereWit certSigmaS10Tbl st_469 1 [F,F,T,F,F] h1034 = true := rfl
private def t1035 : ShortTree := PF
private theorem t1035_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,F,F,F] t1035 = true := rfl
private def h1037 : HereWit := (DF 4)
private theorem h1037_ok : checkHereWit certSigmaS10Tbl st_469 1 [F,F,T,F,F,T] h1037 = true := rfl
private def t1038 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 4))) PF) PF)))
private theorem t1038_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,F,F,T,F] t1038 = true := rfl
private def t1039 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)
private theorem t1039_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,F,F,T,T] t1039 = true := rfl
private def t1036 : ShortTree := SN (some h1037) t1038 t1039
private theorem t1036_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,F,F,T] t1036 = true := checkShortTree_node_of h1037_ok t1038_ok t1039_ok
private def t1033 : ShortTree := SN (some h1034) t1035 t1036
private theorem t1033_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,F,F] t1033 = true := checkShortTree_node_of h1034_ok t1035_ok t1036_ok
private def t1040 : ShortTree := (PL 4 0)
private theorem t1040_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,F,T] t1040 = true := rfl
private def t1031 : ShortTree := SN (some h1032) t1033 t1040
private theorem t1031_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,F] t1031 = true := checkShortTree_node_of h1032_ok t1033_ok t1040_ok
private def t1041 : ShortTree := (PL 4 0)
private theorem t1041_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T,T] t1041 = true := rfl
private def t1029 : ShortTree := SN (some h1030) t1031 t1041
private theorem t1029_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F,T] t1029 = true := checkShortTree_node_of h1030_ok t1031_ok t1041_ok
private def t1026 : ShortTree := SN (some h1027) t1028 t1029
private theorem t1026_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,F] t1026 = true := checkShortTree_node_of h1027_ok t1028_ok t1029_ok
private def t1042 : ShortTree := (PL 4 0)
private theorem t1042_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F,T] t1042 = true := rfl
private def t1024 : ShortTree := SN (some h1025) t1026 t1042
private theorem t1024_ok : checkShortTree certSigmaS10Tbl st_469 1 T [F] t1024 = true := checkShortTree_node_of h1025_ok t1026_ok t1042_ok
private def t1043 : ShortTree := (PL 4 0)
private theorem t1043_ok : checkShortTree certSigmaS10Tbl st_469 1 T [T] t1043 = true := rfl
private def t1023 : ShortTree := SN none t1024 t1043
private theorem t1023_ok : checkShortTree certSigmaS10Tbl st_469 1 T [] t1023 = true := checkShortTree_node_of rfl t1024_ok t1043_ok
private theorem st_469_ok : ∃ st mv, certSigmaS10Tbl.get 469 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_469) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t1023) rfl (checkSigmaMove_freeze_of rfl rfl t1023_ok)

private def st_470 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F]] [] [])] 1)
private def h1046 : HereWit := (DF 4)
private theorem h1046_ok : checkHereWit certSigmaS10Tbl st_470 1 [F] h1046 = true := rfl
private def t1047 : ShortTree := (PL 4 0)
private theorem t1047_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,F] t1047 = true := rfl
private def h1049 : HereWit := (DF 4)
private theorem h1049_ok : checkHereWit certSigmaS10Tbl st_470 1 [F,T] h1049 = true := rfl
private def h1051 : HereWit := (DF 4)
private theorem h1051_ok : checkHereWit certSigmaS10Tbl st_470 1 [F,T,F] h1051 = true := rfl
private def h1053 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h1053_ok : checkHereWit certSigmaS10Tbl st_470 1 [F,T,F,F] h1053 = true := rfl
private def t1054 : ShortTree := PF
private theorem t1054_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,F,F,F] t1054 = true := rfl
private def h1056 : HereWit := (DF 4)
private theorem h1056_ok : checkHereWit certSigmaS10Tbl st_470 1 [F,T,F,F,T] h1056 = true := rfl
private def t1057 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t1057_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,F,F,T,F] t1057 = true := rfl
private def t1058 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t1058_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,F,F,T,T] t1058 = true := rfl
private def t1055 : ShortTree := SN (some h1056) t1057 t1058
private theorem t1055_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,F,F,T] t1055 = true := checkShortTree_node_of h1056_ok t1057_ok t1058_ok
private def t1052 : ShortTree := SN (some h1053) t1054 t1055
private theorem t1052_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,F,F] t1052 = true := checkShortTree_node_of h1053_ok t1054_ok t1055_ok
private def t1059 : ShortTree := (PL 4 0)
private theorem t1059_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,F,T] t1059 = true := rfl
private def t1050 : ShortTree := SN (some h1051) t1052 t1059
private theorem t1050_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,F] t1050 = true := checkShortTree_node_of h1051_ok t1052_ok t1059_ok
private def t1060 : ShortTree := (PL 4 0)
private theorem t1060_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T,T] t1060 = true := rfl
private def t1048 : ShortTree := SN (some h1049) t1050 t1060
private theorem t1048_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F,T] t1048 = true := checkShortTree_node_of h1049_ok t1050_ok t1060_ok
private def t1045 : ShortTree := SN (some h1046) t1047 t1048
private theorem t1045_ok : checkShortTree certSigmaS10Tbl st_470 1 T [F] t1045 = true := checkShortTree_node_of h1046_ok t1047_ok t1048_ok
private def t1061 : ShortTree := (PL 4 0)
private theorem t1061_ok : checkShortTree certSigmaS10Tbl st_470 1 T [T] t1061 = true := rfl
private def t1044 : ShortTree := SN none t1045 t1061
private theorem t1044_ok : checkShortTree certSigmaS10Tbl st_470 1 T [] t1044 = true := checkShortTree_node_of rfl t1045_ok t1061_ok
private theorem st_470_ok : ∃ st mv, certSigmaS10Tbl.get 470 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_470) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t1044) rfl (checkSigmaMove_freeze_of rfl rfl t1044_ok)

private def st_471 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F]] [] [])] 1)
private def t1063 : ShortTree := (PL 4 0)
private theorem t1063_ok : checkShortTree certSigmaS10Tbl st_471 1 T [F] t1063 = true := rfl
private def h1065 : HereWit := (DF 4)
private theorem h1065_ok : checkHereWit certSigmaS10Tbl st_471 1 [T] h1065 = true := rfl
private def h1067 : HereWit := (DF 4)
private theorem h1067_ok : checkHereWit certSigmaS10Tbl st_471 1 [T,F] h1067 = true := rfl
private def h1069 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1069_ok : checkHereWit certSigmaS10Tbl st_471 1 [T,F,F] h1069 = true := rfl
private def t1070 : ShortTree := PF
private theorem t1070_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,F,F,F] t1070 = true := rfl
private def h1072 : HereWit := (DF 4)
private theorem h1072_ok : checkHereWit certSigmaS10Tbl st_471 1 [T,F,F,T] h1072 = true := rfl
private def t1073 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t1073_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,F,F,T,F] t1073 = true := rfl
private def t1074 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t1074_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,F,F,T,T] t1074 = true := rfl
private def t1071 : ShortTree := SN (some h1072) t1073 t1074
private theorem t1071_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,F,F,T] t1071 = true := checkShortTree_node_of h1072_ok t1073_ok t1074_ok
private def t1068 : ShortTree := SN (some h1069) t1070 t1071
private theorem t1068_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,F,F] t1068 = true := checkShortTree_node_of h1069_ok t1070_ok t1071_ok
private def t1075 : ShortTree := (PL 4 0)
private theorem t1075_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,F,T] t1075 = true := rfl
private def t1066 : ShortTree := SN (some h1067) t1068 t1075
private theorem t1066_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,F] t1066 = true := checkShortTree_node_of h1067_ok t1068_ok t1075_ok
private def t1076 : ShortTree := (PL 4 0)
private theorem t1076_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T,T] t1076 = true := rfl
private def t1064 : ShortTree := SN (some h1065) t1066 t1076
private theorem t1064_ok : checkShortTree certSigmaS10Tbl st_471 1 T [T] t1064 = true := checkShortTree_node_of h1065_ok t1066_ok t1076_ok
private def t1062 : ShortTree := SN none t1063 t1064
private theorem t1062_ok : checkShortTree certSigmaS10Tbl st_471 1 T [] t1062 = true := checkShortTree_node_of rfl t1063_ok t1064_ok
private theorem st_471_ok : ∃ st mv, certSigmaS10Tbl.get 471 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_471) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t1062) rfl (checkSigmaMove_freeze_of rfl rfl t1062_ok)

private def st_472 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [] [])] 1)
private def h1079 : HereWit := (DF 4)
private theorem h1079_ok : checkHereWit certSigmaS10Tbl st_472 1 [F] h1079 = true := rfl
private def h1081 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h1081_ok : checkHereWit certSigmaS10Tbl st_472 1 [F,F] h1081 = true := rfl
private def t1082 : ShortTree := PF
private theorem t1082_ok : checkShortTree certSigmaS10Tbl st_472 1 F [F,F,F] t1082 = true := rfl
private def h1084 : HereWit := (DF 4)
private theorem h1084_ok : checkHereWit certSigmaS10Tbl st_472 1 [T,F,F] h1084 = true := rfl
private def t1085 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t1085_ok : checkShortTree certSigmaS10Tbl st_472 1 F [F,T,F,F] t1085 = true := rfl
private def t1086 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t1086_ok : checkShortTree certSigmaS10Tbl st_472 1 F [T,T,F,F] t1086 = true := rfl
private def t1083 : ShortTree := SN (some h1084) t1085 t1086
private theorem t1083_ok : checkShortTree certSigmaS10Tbl st_472 1 F [T,F,F] t1083 = true := checkShortTree_node_of h1084_ok t1085_ok t1086_ok
private def t1080 : ShortTree := SN (some h1081) t1082 t1083
private theorem t1080_ok : checkShortTree certSigmaS10Tbl st_472 1 F [F,F] t1080 = true := checkShortTree_node_of h1081_ok t1082_ok t1083_ok
private def t1087 : ShortTree := (PR 4 0)
private theorem t1087_ok : checkShortTree certSigmaS10Tbl st_472 1 F [T,F] t1087 = true := rfl
private def t1078 : ShortTree := SN (some h1079) t1080 t1087
private theorem t1078_ok : checkShortTree certSigmaS10Tbl st_472 1 F [F] t1078 = true := checkShortTree_node_of h1079_ok t1080_ok t1087_ok
private def t1088 : ShortTree := (PR 4 0)
private theorem t1088_ok : checkShortTree certSigmaS10Tbl st_472 1 F [T] t1088 = true := rfl
private def t1077 : ShortTree := SN none t1078 t1088
private theorem t1077_ok : checkShortTree certSigmaS10Tbl st_472 1 F [] t1077 = true := checkShortTree_node_of rfl t1078_ok t1088_ok
private theorem st_472_ok : ∃ st mv, certSigmaS10Tbl.get 472 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_472) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t1077) rfl (checkSigmaMove_freeze_of rfl rfl t1077_ok)

private def st_473 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [])] 1)
private def h1091 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1091_ok : checkHereWit certSigmaS10Tbl st_473 1 [F] h1091 = true := rfl
private def h1093 : HereWit := (DF 4)
private theorem h1093_ok : checkHereWit certSigmaS10Tbl st_473 1 [F,F] h1093 = true := rfl
private def t1094 : ShortTree := PF
private theorem t1094_ok : checkShortTree certSigmaS10Tbl st_473 1 F [F,F,F] t1094 = true := rfl
private def h1096 : HereWit := (DF 4)
private theorem h1096_ok : checkHereWit certSigmaS10Tbl st_473 1 [T,F,F] h1096 = true := rfl
private def t1097 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t1097_ok : checkShortTree certSigmaS10Tbl st_473 1 F [F,T,F,F] t1097 = true := rfl
private def t1098 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t1098_ok : checkShortTree certSigmaS10Tbl st_473 1 F [T,T,F,F] t1098 = true := rfl
private def t1095 : ShortTree := SN (some h1096) t1097 t1098
private theorem t1095_ok : checkShortTree certSigmaS10Tbl st_473 1 F [T,F,F] t1095 = true := checkShortTree_node_of h1096_ok t1097_ok t1098_ok
private def t1092 : ShortTree := SN (some h1093) t1094 t1095
private theorem t1092_ok : checkShortTree certSigmaS10Tbl st_473 1 F [F,F] t1092 = true := checkShortTree_node_of h1093_ok t1094_ok t1095_ok
private def t1099 : ShortTree := (PR 4 0)
private theorem t1099_ok : checkShortTree certSigmaS10Tbl st_473 1 F [T,F] t1099 = true := rfl
private def t1090 : ShortTree := SN (some h1091) t1092 t1099
private theorem t1090_ok : checkShortTree certSigmaS10Tbl st_473 1 F [F] t1090 = true := checkShortTree_node_of h1091_ok t1092_ok t1099_ok
private def t1100 : ShortTree := (PR 4 0)
private theorem t1100_ok : checkShortTree certSigmaS10Tbl st_473 1 F [T] t1100 = true := rfl
private def t1089 : ShortTree := SN none t1090 t1100
private theorem t1089_ok : checkShortTree certSigmaS10Tbl st_473 1 F [] t1089 = true := checkShortTree_node_of rfl t1090_ok t1100_ok
private theorem st_473_ok : ∃ st mv, certSigmaS10Tbl.get 473 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_473) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t1089) rfl (checkSigmaMove_freeze_of rfl rfl t1089_ok)

private def st_474 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T] [T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T] [T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T]] [] [])] 1)
private def lst_474 : SState := ⟨st_474.frags, setBit4 st_474.lmask 2⟩
private def d1101_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1101_tl_ok : checkDesubChildren certSigmaS10Tbl lst_474 A0 0 T 1 d1101_tl = true := rfl
private def d1102 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])
private theorem d1102_ok : checkDesubTree certSigmaS10Tbl lst_474 (A0.setS 0 0) d1102 = true := rfl
private def d1101_l0 : List DesubTree := d1102 :: d1101_tl
private theorem d1101_l0_ok : checkDesubChildren certSigmaS10Tbl lst_474 A0 0 T 0 d1101_l0 = true := checkDesubChildren_cons_of d1102_ok d1101_tl_ok
private def d1101 : DesubTree := BS 0 d1101_l0
private theorem d1101_ok : checkDesubTree certSigmaS10Tbl lst_474 A0 d1101 = true := checkDesubTree_branchS_of rfl d1101_l0_ok
private def h1105 : HereWit := (DF 7)
private theorem h1105_ok : checkHereWit certSigmaS10Tbl st_474 2 [F] h1105 = true := rfl
private def h1107 : HereWit := (HS (SW 1289 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h1107_ok : checkHereWit certSigmaS10Tbl st_474 2 [F,F] h1107 = true := rfl
private def t1108 : ShortTree := PF
private theorem t1108_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,F] t1108 = true := rfl
private def h1110 : HereWit := (DF 7)
private theorem h1110_ok : checkHereWit certSigmaS10Tbl st_474 2 [F,F,T] h1110 = true := rfl
private def h1112 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h1112_ok : checkHereWit certSigmaS10Tbl st_474 2 [F,F,T,F] h1112 = true := rfl
private def h1114 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h1114_ok : checkHereWit certSigmaS10Tbl st_474 2 [F,F,T,F,F] h1114 = true := rfl
private def t1115 : ShortTree := PF
private theorem t1115_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,T,F,F,F] t1115 = true := rfl
private def t1116 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF) PF))
private theorem t1116_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,T,F,F,T] t1116 = true := rfl
private def t1113 : ShortTree := SN (some h1114) t1115 t1116
private theorem t1113_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,T,F,F] t1113 = true := checkShortTree_node_of h1114_ok t1115_ok t1116_ok
private def t1117 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF))
private theorem t1117_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,T,F,T] t1117 = true := rfl
private def t1111 : ShortTree := SN (some h1112) t1113 t1117
private theorem t1111_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,T,F] t1111 = true := checkShortTree_node_of h1112_ok t1113_ok t1117_ok
private def t1118 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)) PF) PF)
private theorem t1118_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,T,T] t1118 = true := rfl
private def t1109 : ShortTree := SN (some h1110) t1111 t1118
private theorem t1109_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F,T] t1109 = true := checkShortTree_node_of h1110_ok t1111_ok t1118_ok
private def t1106 : ShortTree := SN (some h1107) t1108 t1109
private theorem t1106_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,F] t1106 = true := checkShortTree_node_of h1107_ok t1108_ok t1109_ok
private def t1119 : ShortTree := (PL 7 0)
private theorem t1119_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F,T] t1119 = true := rfl
private def t1104 : ShortTree := SN (some h1105) t1106 t1119
private theorem t1104_ok : checkShortTree certSigmaS10Tbl st_474 2 T [F] t1104 = true := checkShortTree_node_of h1105_ok t1106_ok t1119_ok
private def t1120 : ShortTree := (PL 7 0)
private theorem t1120_ok : checkShortTree certSigmaS10Tbl st_474 2 T [T] t1120 = true := rfl
private def t1103 : ShortTree := SN none t1104 t1120
private theorem t1103_ok : checkShortTree certSigmaS10Tbl st_474 2 T [] t1103 = true := checkShortTree_node_of rfl t1104_ok t1120_ok
private theorem st_474_ok : ∃ st mv, certSigmaS10Tbl.get 474 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_474) (mv := MF 2 T (LD d1101) t1103) rfl (checkSigmaMove_freeze_of rfl d1101_ok t1103_ok)

private def st_475 : SState := (SS [(SF [0] [] [T,T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F] [T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F] [T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F]] [] [])] 1)
private def lst_475 : SState := ⟨st_475.frags, setBit4 st_475.lmask 2⟩
private def d1121_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1121_tl_ok : checkDesubChildren certSigmaS10Tbl lst_475 A0 0 F 3 d1121_tl = true := rfl
private def d1122 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d1122_ok : checkDesubTree certSigmaS10Tbl lst_475 (A0.setP 0 2) d1122 = true := rfl
private def d1121_l2 : List DesubTree := d1122 :: d1121_tl
private theorem d1121_l2_ok : checkDesubChildren certSigmaS10Tbl lst_475 A0 0 F 2 d1121_l2 = true := checkDesubChildren_cons_of d1122_ok d1121_tl_ok
private def d1123 : DesubTree := (DR 0)
private theorem d1123_ok : checkDesubTree certSigmaS10Tbl lst_475 (A0.setP 0 1) d1123 = true := rfl
private def d1121_l1 : List DesubTree := d1123 :: d1121_l2
private theorem d1121_l1_ok : checkDesubChildren certSigmaS10Tbl lst_475 A0 0 F 1 d1121_l1 = true := checkDesubChildren_cons_of d1123_ok d1121_l2_ok
private def d1124 : DesubTree := (DR 0)
private theorem d1124_ok : checkDesubTree certSigmaS10Tbl lst_475 (A0.setP 0 0) d1124 = true := rfl
private def d1121_l0 : List DesubTree := d1124 :: d1121_l1
private theorem d1121_l0_ok : checkDesubChildren certSigmaS10Tbl lst_475 A0 0 F 0 d1121_l0 = true := checkDesubChildren_cons_of d1124_ok d1121_l1_ok
private def d1121 : DesubTree := BP 0 d1121_l0
private theorem d1121_ok : checkDesubTree certSigmaS10Tbl lst_475 A0 d1121 = true := checkDesubTree_branchP_of rfl d1121_l0_ok
private def h1127 : HereWit := (HS (SW 1275 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h1127_ok : checkHereWit certSigmaS10Tbl st_475 2 [F] h1127 = true := rfl
private def t1128 : ShortTree := (PL 7 0)
private theorem t1128_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,F] t1128 = true := rfl
private def h1130 : HereWit := (DF 7)
private theorem h1130_ok : checkHereWit certSigmaS10Tbl st_475 2 [F,T] h1130 = true := rfl
private def h1132 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1132_ok : checkHereWit certSigmaS10Tbl st_475 2 [F,T,F] h1132 = true := rfl
private def h1134 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1134_ok : checkHereWit certSigmaS10Tbl st_475 2 [F,T,F,F] h1134 = true := rfl
private def t1135 : ShortTree := PF
private theorem t1135_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,T,F,F,F] t1135 = true := rfl
private def t1136 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 9)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t1136_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,T,F,F,T] t1136 = true := rfl
private def t1133 : ShortTree := SN (some h1134) t1135 t1136
private theorem t1133_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,T,F,F] t1133 = true := checkShortTree_node_of h1134_ok t1135_ok t1136_ok
private def t1137 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) PF))
private theorem t1137_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,T,F,T] t1137 = true := rfl
private def t1131 : ShortTree := SN (some h1132) t1133 t1137
private theorem t1131_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,T,F] t1131 = true := checkShortTree_node_of h1132_ok t1133_ok t1137_ok
private def t1138 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t1138_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,T,T] t1138 = true := rfl
private def t1129 : ShortTree := SN (some h1130) t1131 t1138
private theorem t1129_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F,T] t1129 = true := checkShortTree_node_of h1130_ok t1131_ok t1138_ok
private def t1126 : ShortTree := SN (some h1127) t1128 t1129
private theorem t1126_ok : checkShortTree certSigmaS10Tbl st_475 2 T [F] t1126 = true := checkShortTree_node_of h1127_ok t1128_ok t1129_ok
private def t1139 : ShortTree := (PL 7 0)
private theorem t1139_ok : checkShortTree certSigmaS10Tbl st_475 2 T [T] t1139 = true := rfl
private def t1125 : ShortTree := SN none t1126 t1139
private theorem t1125_ok : checkShortTree certSigmaS10Tbl st_475 2 T [] t1125 = true := checkShortTree_node_of rfl t1126_ok t1139_ok
private theorem st_475_ok : ∃ st mv, certSigmaS10Tbl.get 475 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_475) (mv := MF 2 T (LD d1121) t1125) rfl (checkSigmaMove_freeze_of rfl d1121_ok t1125_ok)

private def st_476 : SState := (SS [(SF [0] [] [T,T,F,F] [T,T,F,F]),(SF [0,0] [[T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F] [T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F] [T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F]] [] [])] 1)
private def lst_476 : SState := ⟨st_476.frags, setBit4 st_476.lmask 2⟩
private def d1140_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1140_tl_ok : checkDesubChildren certSigmaS10Tbl lst_476 A0 0 F 5 d1140_tl = true := rfl
private def d1141_tl : List DesubTree := [(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d1141_tl_ok : checkDesubChildren certSigmaS10Tbl lst_476 (A0.setP 0 4) 0 T 6 d1141_tl = true := rfl
private def d1142 : DesubTree := (DL 0)
private theorem d1142_ok : checkDesubTree certSigmaS10Tbl lst_476 ((A0.setP 0 4).setS 0 5) d1142 = true := rfl
private def d1141_l5 : List DesubTree := d1142 :: d1141_tl
private theorem d1141_l5_ok : checkDesubChildren certSigmaS10Tbl lst_476 (A0.setP 0 4) 0 T 5 d1141_l5 = true := checkDesubChildren_cons_of d1142_ok d1141_tl_ok
private def d1143 : DesubTree := (DL 0)
private theorem d1143_ok : checkDesubTree certSigmaS10Tbl lst_476 ((A0.setP 0 4).setS 0 4) d1143 = true := rfl
private def d1141_l4 : List DesubTree := d1143 :: d1141_l5
private theorem d1141_l4_ok : checkDesubChildren certSigmaS10Tbl lst_476 (A0.setP 0 4) 0 T 4 d1141_l4 = true := checkDesubChildren_cons_of d1143_ok d1141_l5_ok
private def d1144 : DesubTree := (DL 0)
private theorem d1144_ok : checkDesubTree certSigmaS10Tbl lst_476 ((A0.setP 0 4).setS 0 3) d1144 = true := rfl
private def d1141_l3 : List DesubTree := d1144 :: d1141_l4
private theorem d1141_l3_ok : checkDesubChildren certSigmaS10Tbl lst_476 (A0.setP 0 4) 0 T 3 d1141_l3 = true := checkDesubChildren_cons_of d1144_ok d1141_l4_ok
private def d1145 : DesubTree := (DL 0)
private theorem d1145_ok : checkDesubTree certSigmaS10Tbl lst_476 ((A0.setP 0 4).setS 0 2) d1145 = true := rfl
private def d1141_l2 : List DesubTree := d1145 :: d1141_l3
private theorem d1141_l2_ok : checkDesubChildren certSigmaS10Tbl lst_476 (A0.setP 0 4) 0 T 2 d1141_l2 = true := checkDesubChildren_cons_of d1145_ok d1141_l3_ok
private def d1146 : DesubTree := (DL 0)
private theorem d1146_ok : checkDesubTree certSigmaS10Tbl lst_476 ((A0.setP 0 4).setS 0 1) d1146 = true := rfl
private def d1141_l1 : List DesubTree := d1146 :: d1141_l2
private theorem d1141_l1_ok : checkDesubChildren certSigmaS10Tbl lst_476 (A0.setP 0 4) 0 T 1 d1141_l1 = true := checkDesubChildren_cons_of d1146_ok d1141_l2_ok
private def d1147 : DesubTree := (DL 0)
private theorem d1147_ok : checkDesubTree certSigmaS10Tbl lst_476 ((A0.setP 0 4).setS 0 0) d1147 = true := rfl
private def d1141_l0 : List DesubTree := d1147 :: d1141_l1
private theorem d1141_l0_ok : checkDesubChildren certSigmaS10Tbl lst_476 (A0.setP 0 4) 0 T 0 d1141_l0 = true := checkDesubChildren_cons_of d1147_ok d1141_l1_ok
private def d1141 : DesubTree := BS 0 d1141_l0
private theorem d1141_ok : checkDesubTree certSigmaS10Tbl lst_476 (A0.setP 0 4) d1141 = true := checkDesubTree_branchS_of rfl d1141_l0_ok
private def d1140_l4 : List DesubTree := d1141 :: d1140_tl
private theorem d1140_l4_ok : checkDesubChildren certSigmaS10Tbl lst_476 A0 0 F 4 d1140_l4 = true := checkDesubChildren_cons_of d1141_ok d1140_tl_ok
private def d1148 : DesubTree := (DR 0)
private theorem d1148_ok : checkDesubTree certSigmaS10Tbl lst_476 (A0.setP 0 3) d1148 = true := rfl
private def d1140_l3 : List DesubTree := d1148 :: d1140_l4
private theorem d1140_l3_ok : checkDesubChildren certSigmaS10Tbl lst_476 A0 0 F 3 d1140_l3 = true := checkDesubChildren_cons_of d1148_ok d1140_l4_ok
private def d1149 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)])
private theorem d1149_ok : checkDesubTree certSigmaS10Tbl lst_476 (A0.setP 0 2) d1149 = true := rfl
private def d1140_l2 : List DesubTree := d1149 :: d1140_l3
private theorem d1140_l2_ok : checkDesubChildren certSigmaS10Tbl lst_476 A0 0 F 2 d1140_l2 = true := checkDesubChildren_cons_of d1149_ok d1140_l3_ok
private def d1150 : DesubTree := (DR 0)
private theorem d1150_ok : checkDesubTree certSigmaS10Tbl lst_476 (A0.setP 0 1) d1150 = true := rfl
private def d1140_l1 : List DesubTree := d1150 :: d1140_l2
private theorem d1140_l1_ok : checkDesubChildren certSigmaS10Tbl lst_476 A0 0 F 1 d1140_l1 = true := checkDesubChildren_cons_of d1150_ok d1140_l2_ok
private def d1151 : DesubTree := (DR 0)
private theorem d1151_ok : checkDesubTree certSigmaS10Tbl lst_476 (A0.setP 0 0) d1151 = true := rfl
private def d1140_l0 : List DesubTree := d1151 :: d1140_l1
private theorem d1140_l0_ok : checkDesubChildren certSigmaS10Tbl lst_476 A0 0 F 0 d1140_l0 = true := checkDesubChildren_cons_of d1151_ok d1140_l1_ok
private def d1140 : DesubTree := BP 0 d1140_l0
private theorem d1140_ok : checkDesubTree certSigmaS10Tbl lst_476 A0 d1140 = true := checkDesubTree_branchP_of rfl d1140_l0_ok
private def h1154 : HereWit := (DF 7)
private theorem h1154_ok : checkHereWit certSigmaS10Tbl st_476 2 [F] h1154 = true := rfl
private def h1156 : HereWit := (DF 7)
private theorem h1156_ok : checkHereWit certSigmaS10Tbl st_476 2 [F,F] h1156 = true := rfl
private def t1157 : ShortTree := PF
private theorem t1157_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,F,F] t1157 = true := rfl
private def h1159 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1159_ok : checkHereWit certSigmaS10Tbl st_476 2 [T,F,F] h1159 = true := rfl
private def t1160 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t1160_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,T,F,F] t1160 = true := rfl
private def h1162 : HereWit := (DF 7)
private theorem h1162_ok : checkHereWit certSigmaS10Tbl st_476 2 [T,T,F,F] h1162 = true := rfl
private def h1164 : HereWit := (DF 7)
private theorem h1164_ok : checkHereWit certSigmaS10Tbl st_476 2 [F,T,T,F,F] h1164 = true := rfl
private def t1165 : ShortTree := (PR 7 0)
private theorem t1165_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,F,T,T,F,F] t1165 = true := rfl
private def h1167 : HereWit := (DF 9)
private theorem h1167_ok : checkHereWit certSigmaS10Tbl st_476 2 [T,F,T,T,F,F] h1167 = true := rfl
private def h1169 : HereWit := (DF 7)
private theorem h1169_ok : checkHereWit certSigmaS10Tbl st_476 2 [F,T,F,T,T,F,F] h1169 = true := rfl
private def h1171 : HereWit := (DF 7)
private theorem h1171_ok : checkHereWit certSigmaS10Tbl st_476 2 [F,F,T,F,T,T,F,F] h1171 = true := rfl
private def t1172 : ShortTree := PF
private theorem t1172_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,F,F,T,F,T,T,F,F] t1172 = true := rfl
private def h1174 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1174_ok : checkHereWit certSigmaS10Tbl st_476 2 [T,F,F,T,F,T,T,F,F] h1174 = true := rfl
private def t1175 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF)
private theorem t1175_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,T,F,F,T,F,T,T,F,F] t1175 = true := rfl
private def t1176 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF)
private theorem t1176_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,T,F,F,T,F,T,T,F,F] t1176 = true := rfl
private def t1173 : ShortTree := SN (some h1174) t1175 t1176
private theorem t1173_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,F,F,T,F,T,T,F,F] t1173 = true := checkShortTree_node_of h1174_ok t1175_ok t1176_ok
private def t1170 : ShortTree := SN (some h1171) t1172 t1173
private theorem t1170_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,F,T,F,T,T,F,F] t1170 = true := checkShortTree_node_of h1171_ok t1172_ok t1173_ok
private def t1177 : ShortTree := PF
private theorem t1177_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,F,T,F,T,T,F,F] t1177 = true := rfl
private def t1168 : ShortTree := SN (some h1169) t1170 t1177
private theorem t1168_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,T,F,T,T,F,F] t1168 = true := checkShortTree_node_of h1169_ok t1170_ok t1177_ok
private def t1178 : ShortTree := PF
private theorem t1178_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,T,F,T,T,F,F] t1178 = true := rfl
private def t1166 : ShortTree := SN (some h1167) t1168 t1178
private theorem t1166_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,F,T,T,F,F] t1166 = true := checkShortTree_node_of h1167_ok t1168_ok t1178_ok
private def t1163 : ShortTree := SN (some h1164) t1165 t1166
private theorem t1163_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,T,T,F,F] t1163 = true := checkShortTree_node_of h1164_ok t1165_ok t1166_ok
private def t1179 : ShortTree := PF
private theorem t1179_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,T,T,F,F] t1179 = true := rfl
private def t1161 : ShortTree := SN (some h1162) t1163 t1179
private theorem t1161_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,T,F,F] t1161 = true := checkShortTree_node_of h1162_ok t1163_ok t1179_ok
private def t1158 : ShortTree := SN (some h1159) t1160 t1161
private theorem t1158_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,F,F] t1158 = true := checkShortTree_node_of h1159_ok t1160_ok t1161_ok
private def t1155 : ShortTree := SN (some h1156) t1157 t1158
private theorem t1155_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,F] t1155 = true := checkShortTree_node_of h1156_ok t1157_ok t1158_ok
private def h1181 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1181_ok : checkHereWit certSigmaS10Tbl st_476 2 [T,F] h1181 = true := rfl
private def h1183 : HereWit := (DF 7)
private theorem h1183_ok : checkHereWit certSigmaS10Tbl st_476 2 [F,T,F] h1183 = true := rfl
private def t1184 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF))) PF) (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 7)) PF)) PF) PF)) PF)))
private theorem t1184_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,F,T,F] t1184 = true := rfl
private def t1185 : ShortTree := PF
private theorem t1185_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,F,T,F] t1185 = true := rfl
private def t1182 : ShortTree := SN (some h1183) t1184 t1185
private theorem t1182_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F,T,F] t1182 = true := checkShortTree_node_of h1183_ok t1184_ok t1185_ok
private def t1186 : ShortTree := (PR 7 0)
private theorem t1186_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,T,F] t1186 = true := rfl
private def t1180 : ShortTree := SN (some h1181) t1182 t1186
private theorem t1180_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T,F] t1180 = true := checkShortTree_node_of h1181_ok t1182_ok t1186_ok
private def t1153 : ShortTree := SN (some h1154) t1155 t1180
private theorem t1153_ok : checkShortTree certSigmaS10Tbl st_476 2 F [F] t1153 = true := checkShortTree_node_of h1154_ok t1155_ok t1180_ok
private def t1187 : ShortTree := (PR 7 0)
private theorem t1187_ok : checkShortTree certSigmaS10Tbl st_476 2 F [T] t1187 = true := rfl
private def t1152 : ShortTree := SN none t1153 t1187
private theorem t1152_ok : checkShortTree certSigmaS10Tbl st_476 2 F [] t1152 = true := checkShortTree_node_of rfl t1153_ok t1187_ok
private theorem st_476_ok : ∃ st mv, certSigmaS10Tbl.get 476 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_476) (mv := MF 2 F (LD d1140) t1152) rfl (checkSigmaMove_freeze_of rfl d1140_ok t1152_ok)

private def st_477 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T]] [] [])] 1)
private def lst_477 : SState := ⟨st_477.frags, setBit4 st_477.lmask 2⟩
private def d1188_tl : List DesubTree := [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1188_tl_ok : checkDesubChildren certSigmaS10Tbl lst_477 A0 0 F 3 d1188_tl = true := rfl
private def d1189 : DesubTree := (BS 0 [(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d1189_ok : checkDesubTree certSigmaS10Tbl lst_477 (A0.setP 0 2) d1189 = true := rfl
private def d1188_l2 : List DesubTree := d1189 :: d1188_tl
private theorem d1188_l2_ok : checkDesubChildren certSigmaS10Tbl lst_477 A0 0 F 2 d1188_l2 = true := checkDesubChildren_cons_of d1189_ok d1188_tl_ok
private def d1190 : DesubTree := (DR 0)
private theorem d1190_ok : checkDesubTree certSigmaS10Tbl lst_477 (A0.setP 0 1) d1190 = true := rfl
private def d1188_l1 : List DesubTree := d1190 :: d1188_l2
private theorem d1188_l1_ok : checkDesubChildren certSigmaS10Tbl lst_477 A0 0 F 1 d1188_l1 = true := checkDesubChildren_cons_of d1190_ok d1188_l2_ok
private def d1191 : DesubTree := (DR 0)
private theorem d1191_ok : checkDesubTree certSigmaS10Tbl lst_477 (A0.setP 0 0) d1191 = true := rfl
private def d1188_l0 : List DesubTree := d1191 :: d1188_l1
private theorem d1188_l0_ok : checkDesubChildren certSigmaS10Tbl lst_477 A0 0 F 0 d1188_l0 = true := checkDesubChildren_cons_of d1191_ok d1188_l1_ok
private def d1188 : DesubTree := BP 0 d1188_l0
private theorem d1188_ok : checkDesubTree certSigmaS10Tbl lst_477 A0 d1188 = true := checkDesubTree_branchP_of rfl d1188_l0_ok
private def h1194 : HereWit := (HS (SW 1281 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h1194_ok : checkHereWit certSigmaS10Tbl st_477 2 [F] h1194 = true := rfl
private def h1196 : HereWit := (HS (SW 1287 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h1196_ok : checkHereWit certSigmaS10Tbl st_477 2 [F,F] h1196 = true := rfl
private def t1197 : ShortTree := PF
private theorem t1197_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,F,F] t1197 = true := rfl
private def h1199 : HereWit := (DF 7)
private theorem h1199_ok : checkHereWit certSigmaS10Tbl st_477 2 [T,F,F] h1199 = true := rfl
private def t1200 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t1200_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,T,F,F] t1200 = true := rfl
private def h1202 : HereWit := (DF 7)
private theorem h1202_ok : checkHereWit certSigmaS10Tbl st_477 2 [T,T,F,F] h1202 = true := rfl
private def h1204 : HereWit := (DF 9)
private theorem h1204_ok : checkHereWit certSigmaS10Tbl st_477 2 [F,T,T,F,F] h1204 = true := rfl
private def t1205 : ShortTree := (PR 7 0)
private theorem t1205_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,F,T,T,F,F] t1205 = true := rfl
private def h1207 : HereWit := (DF 7)
private theorem h1207_ok : checkHereWit certSigmaS10Tbl st_477 2 [T,F,T,T,F,F] h1207 = true := rfl
private def h1209 : HereWit := (DF 7)
private theorem h1209_ok : checkHereWit certSigmaS10Tbl st_477 2 [F,T,F,T,T,F,F] h1209 = true := rfl
private def h1211 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1211_ok : checkHereWit certSigmaS10Tbl st_477 2 [F,F,T,F,T,T,F,F] h1211 = true := rfl
private def t1212 : ShortTree := PF
private theorem t1212_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,F,F,T,F,T,T,F,F] t1212 = true := rfl
private def t1213 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF))
private theorem t1213_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,F,F,T,F,T,T,F,F] t1213 = true := rfl
private def t1210 : ShortTree := SN (some h1211) t1212 t1213
private theorem t1210_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,F,T,F,T,T,F,F] t1210 = true := checkShortTree_node_of h1211_ok t1212_ok t1213_ok
private def t1214 : ShortTree := PF
private theorem t1214_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,F,T,F,T,T,F,F] t1214 = true := rfl
private def t1208 : ShortTree := SN (some h1209) t1210 t1214
private theorem t1208_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,T,F,T,T,F,F] t1208 = true := checkShortTree_node_of h1209_ok t1210_ok t1214_ok
private def t1215 : ShortTree := PF
private theorem t1215_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,T,F,T,T,F,F] t1215 = true := rfl
private def t1206 : ShortTree := SN (some h1207) t1208 t1215
private theorem t1206_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,F,T,T,F,F] t1206 = true := checkShortTree_node_of h1207_ok t1208_ok t1215_ok
private def t1203 : ShortTree := SN (some h1204) t1205 t1206
private theorem t1203_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,T,T,F,F] t1203 = true := checkShortTree_node_of h1204_ok t1205_ok t1206_ok
private def t1216 : ShortTree := PF
private theorem t1216_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,T,T,F,F] t1216 = true := rfl
private def t1201 : ShortTree := SN (some h1202) t1203 t1216
private theorem t1201_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,T,F,F] t1201 = true := checkShortTree_node_of h1202_ok t1203_ok t1216_ok
private def t1198 : ShortTree := SN (some h1199) t1200 t1201
private theorem t1198_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,F,F] t1198 = true := checkShortTree_node_of h1199_ok t1200_ok t1201_ok
private def t1195 : ShortTree := SN (some h1196) t1197 t1198
private theorem t1195_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,F] t1195 = true := checkShortTree_node_of h1196_ok t1197_ok t1198_ok
private def h1218 : HereWit := (DF 7)
private theorem h1218_ok : checkHereWit certSigmaS10Tbl st_477 2 [T,F] h1218 = true := rfl
private def h1220 : HereWit := (DF 7)
private theorem h1220_ok : checkHereWit certSigmaS10Tbl st_477 2 [F,T,F] h1220 = true := rfl
private def t1221 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) PF) (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF) PF)) PF)))
private theorem t1221_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,F,T,F] t1221 = true := rfl
private def t1222 : ShortTree := PF
private theorem t1222_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,F,T,F] t1222 = true := rfl
private def t1219 : ShortTree := SN (some h1220) t1221 t1222
private theorem t1219_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F,T,F] t1219 = true := checkShortTree_node_of h1220_ok t1221_ok t1222_ok
private def t1223 : ShortTree := (PR 7 0)
private theorem t1223_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,T,F] t1223 = true := rfl
private def t1217 : ShortTree := SN (some h1218) t1219 t1223
private theorem t1217_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T,F] t1217 = true := checkShortTree_node_of h1218_ok t1219_ok t1223_ok
private def t1193 : ShortTree := SN (some h1194) t1195 t1217
private theorem t1193_ok : checkShortTree certSigmaS10Tbl st_477 2 F [F] t1193 = true := checkShortTree_node_of h1194_ok t1195_ok t1217_ok
private def t1224 : ShortTree := (PR 7 0)
private theorem t1224_ok : checkShortTree certSigmaS10Tbl st_477 2 F [T] t1224 = true := rfl
private def t1192 : ShortTree := SN none t1193 t1224
private theorem t1192_ok : checkShortTree certSigmaS10Tbl st_477 2 F [] t1192 = true := checkShortTree_node_of rfl t1193_ok t1224_ok
private theorem st_477_ok : ∃ st mv, certSigmaS10Tbl.get 477 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_477) (mv := MF 2 F (LD d1188) t1192) rfl (checkSigmaMove_freeze_of rfl d1188_ok t1192_ok)

private def st_478 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F]] [] [])] 1)
private def h1227 : HereWit := (HS (SW 1273 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h1227_ok : checkHereWit certSigmaS10Tbl st_478 2 [F] h1227 = true := rfl
private def h1229 : HereWit := (DF 7)
private theorem h1229_ok : checkHereWit certSigmaS10Tbl st_478 2 [F,F] h1229 = true := rfl
private def t1230 : ShortTree := PF
private theorem t1230_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F,F,F] t1230 = true := rfl
private def h1232 : HereWit := (DF 7)
private theorem h1232_ok : checkHereWit certSigmaS10Tbl st_478 2 [T,F,F] h1232 = true := rfl
private def t1233 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 9)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t1233_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F,T,F,F] t1233 = true := rfl
private def h1235 : HereWit := (DF 9)
private theorem h1235_ok : checkHereWit certSigmaS10Tbl st_478 2 [T,T,F,F] h1235 = true := rfl
private def h1237 : HereWit := (DF 7)
private theorem h1237_ok : checkHereWit certSigmaS10Tbl st_478 2 [F,T,T,F,F] h1237 = true := rfl
private def t1238 : ShortTree := (PR 7 0)
private theorem t1238_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F,F,T,T,F,F] t1238 = true := rfl
private def h1240 : HereWit := (DF 7)
private theorem h1240_ok : checkHereWit certSigmaS10Tbl st_478 2 [T,F,T,T,F,F] h1240 = true := rfl
private def h1242 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1242_ok : checkHereWit certSigmaS10Tbl st_478 2 [F,T,F,T,T,F,F] h1242 = true := rfl
private def t1243 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF)))
private theorem t1243_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F,F,T,F,T,T,F,F] t1243 = true := rfl
private def t1244 : ShortTree := PF
private theorem t1244_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T,F,T,F,T,T,F,F] t1244 = true := rfl
private def t1241 : ShortTree := SN (some h1242) t1243 t1244
private theorem t1241_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F,T,F,T,T,F,F] t1241 = true := checkShortTree_node_of h1242_ok t1243_ok t1244_ok
private def t1245 : ShortTree := PF
private theorem t1245_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T,T,F,T,T,F,F] t1245 = true := rfl
private def t1239 : ShortTree := SN (some h1240) t1241 t1245
private theorem t1239_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T,F,T,T,F,F] t1239 = true := checkShortTree_node_of h1240_ok t1241_ok t1245_ok
private def t1236 : ShortTree := SN (some h1237) t1238 t1239
private theorem t1236_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F,T,T,F,F] t1236 = true := checkShortTree_node_of h1237_ok t1238_ok t1239_ok
private def t1246 : ShortTree := PF
private theorem t1246_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T,T,T,F,F] t1246 = true := rfl
private def t1234 : ShortTree := SN (some h1235) t1236 t1246
private theorem t1234_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T,T,F,F] t1234 = true := checkShortTree_node_of h1235_ok t1236_ok t1246_ok
private def t1231 : ShortTree := SN (some h1232) t1233 t1234
private theorem t1231_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T,F,F] t1231 = true := checkShortTree_node_of h1232_ok t1233_ok t1234_ok
private def t1228 : ShortTree := SN (some h1229) t1230 t1231
private theorem t1228_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F,F] t1228 = true := checkShortTree_node_of h1229_ok t1230_ok t1231_ok
private def t1247 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) (PR 7 0))) PF) (PR 7 0))
private theorem t1247_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T,F] t1247 = true := rfl
private def t1226 : ShortTree := SN (some h1227) t1228 t1247
private theorem t1226_ok : checkShortTree certSigmaS10Tbl st_478 2 F [F] t1226 = true := checkShortTree_node_of h1227_ok t1228_ok t1247_ok
private def t1248 : ShortTree := (PR 7 0)
private theorem t1248_ok : checkShortTree certSigmaS10Tbl st_478 2 F [T] t1248 = true := rfl
private def t1225 : ShortTree := SN none t1226 t1248
private theorem t1225_ok : checkShortTree certSigmaS10Tbl st_478 2 F [] t1225 = true := checkShortTree_node_of rfl t1226_ok t1248_ok
private theorem st_478_ok : ∃ st mv, certSigmaS10Tbl.get 478 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_478) (mv := MF 2 F (LS (SW 571 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t1225) rfl (checkSigmaMove_freeze_of rfl rfl t1225_ok)

private def st_479 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F]] [] [])] 1)
private def h1251 : HereWit := (DF 4)
private theorem h1251_ok : checkHereWit certSigmaS10Tbl st_479 1 [F] h1251 = true := rfl
private def h1253 : HereWit := (DF 4)
private theorem h1253_ok : checkHereWit certSigmaS10Tbl st_479 1 [F,F] h1253 = true := rfl
private def t1254 : ShortTree := PF
private theorem t1254_ok : checkShortTree certSigmaS10Tbl st_479 1 F [F,F,F] t1254 = true := rfl
private def h1256 : HereWit := (DF 4)
private theorem h1256_ok : checkHereWit certSigmaS10Tbl st_479 1 [T,F,F] h1256 = true := rfl
private def t1257 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t1257_ok : checkShortTree certSigmaS10Tbl st_479 1 F [F,T,F,F] t1257 = true := rfl
private def t1258 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 566 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 569 0 2 0 0 [4,0,2,1,3,5,6,7,8])))) PF))) PF) PF)) PF)
private theorem t1258_ok : checkShortTree certSigmaS10Tbl st_479 1 F [T,T,F,F] t1258 = true := rfl
private def t1255 : ShortTree := SN (some h1256) t1257 t1258
private theorem t1255_ok : checkShortTree certSigmaS10Tbl st_479 1 F [T,F,F] t1255 = true := checkShortTree_node_of h1256_ok t1257_ok t1258_ok
private def t1252 : ShortTree := SN (some h1253) t1254 t1255
private theorem t1252_ok : checkShortTree certSigmaS10Tbl st_479 1 F [F,F] t1252 = true := checkShortTree_node_of h1253_ok t1254_ok t1255_ok
private def t1259 : ShortTree := (PR 4 0)
private theorem t1259_ok : checkShortTree certSigmaS10Tbl st_479 1 F [T,F] t1259 = true := rfl
private def t1250 : ShortTree := SN (some h1251) t1252 t1259
private theorem t1250_ok : checkShortTree certSigmaS10Tbl st_479 1 F [F] t1250 = true := checkShortTree_node_of h1251_ok t1252_ok t1259_ok
private def t1260 : ShortTree := (PR 4 0)
private theorem t1260_ok : checkShortTree certSigmaS10Tbl st_479 1 F [T] t1260 = true := rfl
private def t1249 : ShortTree := SN none t1250 t1260
private theorem t1249_ok : checkShortTree certSigmaS10Tbl st_479 1 F [] t1249 = true := checkShortTree_node_of rfl t1250_ok t1260_ok
private theorem st_479_ok : ∃ st mv, certSigmaS10Tbl.get 479 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_479) (mv := MF 1 F (LS (SW 572 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t1249) rfl (checkSigmaMove_freeze_of rfl rfl t1249_ok)

theorem sigmaS10P5_ok :
    ∀ i, 401 ≤ i → i < 480 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 442
  · 
    by_cases h1 : i < 422
    · 
      by_cases h2 : i < 413
      · 
        by_cases h3 : i < 407
        · 
          by_cases h4 : i < 404
          · 
            by_cases h5 : i < 402
            · exact (by omega : 401 = i) ▸ st_401_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 404; omega)
          · 
            by_cases h6 : i < 405
            · exact (by omega : 404 = i) ▸ st_404_ok
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 407; omega)
        · 
          by_cases h7 : i < 410
          · 
            by_cases h8 : i < 409
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 409; omega)
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 410; omega)
          · 
            by_cases h9 : i < 411
            · exact (by omega : 410 = i) ▸ st_410_ok
            · 
              by_cases h10 : i < 412
              · exact (by omega : 411 = i) ▸ st_411_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 413; omega)
      · 
        by_cases h11 : i < 417
        · 
          by_cases h12 : i < 415
          · 
            by_cases h13 : i < 414
            · exact (by omega : 413 = i) ▸ st_413_ok
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 415; omega)
          · 
            by_cases h14 : i < 416
            · exact (by omega : 415 = i) ▸ st_415_ok
            · exact (by omega : 416 = i) ▸ st_416_ok
        · 
          by_cases h15 : i < 419
          · 
            by_cases h16 : i < 418
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 418; omega)
            · exact (by omega : 418 = i) ▸ st_418_ok
          · 
            by_cases h17 : i < 420
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 420; omega)
            · 
              by_cases h18 : i < 421
              · exact (by omega : 420 = i) ▸ st_420_ok
              · exact (by omega : 421 = i) ▸ st_421_ok
    · 
      by_cases h19 : i < 431
      · 
        by_cases h20 : i < 426
        · 
          by_cases h21 : i < 424
          · 
            by_cases h22 : i < 423
            · exact (by omega : 422 = i) ▸ st_422_ok
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 424; omega)
          · 
            by_cases h23 : i < 425
            · exact (by omega : 424 = i) ▸ st_424_ok
            · exact (by omega : 425 = i) ▸ st_425_ok
        · 
          by_cases h24 : i < 428
          · 
            by_cases h25 : i < 427
            · exact (by omega : 426 = i) ▸ st_426_ok
            · exact (by omega : 427 = i) ▸ st_427_ok
          · 
            by_cases h26 : i < 429
            · exact (by omega : 428 = i) ▸ st_428_ok
            · 
              by_cases h27 : i < 430
              · exact (by omega : 429 = i) ▸ st_429_ok
              · exact (by omega : 430 = i) ▸ st_430_ok
      · 
        by_cases h28 : i < 437
        · 
          by_cases h29 : i < 433
          · 
            by_cases h30 : i < 432
            · exact (by omega : 431 = i) ▸ st_431_ok
            · exact (by omega : 432 = i) ▸ st_432_ok
          · 
            by_cases h31 : i < 434
            · exact (by omega : 433 = i) ▸ st_433_ok
            · 
              by_cases h32 : i < 436
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 436; omega)
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 437; omega)
        · 
          by_cases h33 : i < 439
          · 
            by_cases h34 : i < 438
            · exact (by omega : 437 = i) ▸ st_437_ok
            · exact (by omega : 438 = i) ▸ st_438_ok
          · 
            by_cases h35 : i < 440
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 440; omega)
            · 
              by_cases h36 : i < 441
              · exact (by omega : 440 = i) ▸ st_440_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 442; omega)
  · 
    by_cases h37 : i < 461
    · 
      by_cases h38 : i < 452
      · 
        by_cases h39 : i < 446
        · 
          by_cases h40 : i < 444
          · 
            by_cases h41 : i < 443
            · exact (by omega : 442 = i) ▸ st_442_ok
            · exact (by omega : 443 = i) ▸ st_443_ok
          · 
            by_cases h42 : i < 445
            · exact (by omega : 444 = i) ▸ st_444_ok
            · exact (by omega : 445 = i) ▸ st_445_ok
        · 
          by_cases h43 : i < 448
          · 
            by_cases h44 : i < 447
            · exact (by omega : 446 = i) ▸ st_446_ok
            · exact (by omega : 447 = i) ▸ st_447_ok
          · 
            by_cases h45 : i < 449
            · exact (by omega : 448 = i) ▸ st_448_ok
            · 
              by_cases h46 : i < 450
              · exact (by omega : 449 = i) ▸ st_449_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 452; omega)
      · 
        by_cases h47 : i < 456
        · 
          by_cases h48 : i < 454
          · 
            by_cases h49 : i < 453
            · exact (by omega : 452 = i) ▸ st_452_ok
            · exact (by omega : 453 = i) ▸ st_453_ok
          · 
            by_cases h50 : i < 455
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 455; omega)
            · exact (by omega : 455 = i) ▸ st_455_ok
        · 
          by_cases h51 : i < 458
          · 
            by_cases h52 : i < 457
            · exact (by omega : 456 = i) ▸ st_456_ok
            · exact (by omega : 457 = i) ▸ st_457_ok
          · 
            by_cases h53 : i < 459
            · exact (by omega : 458 = i) ▸ st_458_ok
            · 
              by_cases h54 : i < 460
              · exact (by omega : 459 = i) ▸ st_459_ok
              · exact (by omega : 460 = i) ▸ st_460_ok
    · 
      by_cases h55 : i < 470
      · 
        by_cases h56 : i < 465
        · 
          by_cases h57 : i < 463
          · 
            by_cases h58 : i < 462
            · exact (by omega : 461 = i) ▸ st_461_ok
            · exact (by omega : 462 = i) ▸ st_462_ok
          · 
            by_cases h59 : i < 464
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 464; omega)
            · exact (by omega : 464 = i) ▸ st_464_ok
        · 
          by_cases h60 : i < 467
          · 
            by_cases h61 : i < 466
            · exact (by omega : 465 = i) ▸ st_465_ok
            · exact (by omega : 466 = i) ▸ st_466_ok
          · 
            by_cases h62 : i < 468
            · exact (by omega : 467 = i) ▸ st_467_ok
            · 
              by_cases h63 : i < 469
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 469; omega)
              · exact (by omega : 469 = i) ▸ st_469_ok
      · 
        by_cases h64 : i < 475
        · 
          by_cases h65 : i < 472
          · 
            by_cases h66 : i < 471
            · exact (by omega : 470 = i) ▸ st_470_ok
            · exact (by omega : 471 = i) ▸ st_471_ok
          · 
            by_cases h67 : i < 473
            · exact (by omega : 472 = i) ▸ st_472_ok
            · 
              by_cases h68 : i < 474
              · exact (by omega : 473 = i) ▸ st_473_ok
              · exact (by omega : 474 = i) ▸ st_474_ok
        · 
          by_cases h69 : i < 477
          · 
            by_cases h70 : i < 476
            · exact (by omega : 475 = i) ▸ st_475_ok
            · exact (by omega : 476 = i) ▸ st_476_ok
          · 
            by_cases h71 : i < 478
            · exact (by omega : 477 = i) ▸ st_477_ok
            · 
              by_cases h72 : i < 479
              · exact (by omega : 478 = i) ▸ st_478_ok
              · exact (by omega : 479 = i) ▸ st_479_ok

end SigmaS10P5

end XYXAvoid
