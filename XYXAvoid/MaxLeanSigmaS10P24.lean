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
# Pure-Kernel `W_sigma` Verification Part 24 for `S10` (states 2260..2358)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P24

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

private def st_2260 : SState := (SS [(SF [0] [] [F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T] [T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T]] [] [T])] 1)
private def lst_2260 : SState := ⟨st_2260.frags, setBit4 st_2260.lmask 2⟩
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 8 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 7) 0 F 4 d1_tl = true := rfl
private def d2 : DesubTree := (DG 1 0)
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 7).setP 0 3) d2 = true := rfl
private def d1_l3 : List DesubTree := d2 :: d1_tl
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 7) 0 F 3 d1_l3 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DR 0)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 7).setP 0 2) d3 = true := rfl
private def d1_l2 : List DesubTree := d3 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 7) 0 F 2 d1_l2 = true := checkDesubChildren_cons_of d3_ok d1_l3_ok
private def d4 : DesubTree := (DR 0)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 7).setP 0 1) d4 = true := rfl
private def d1_l1 : List DesubTree := d4 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 7) 0 F 1 d1_l1 = true := checkDesubChildren_cons_of d4_ok d1_l2_ok
private def d5 : DesubTree := (DR 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 7).setP 0 0) d5 = true := rfl
private def d1_l0 : List DesubTree := d5 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 7) 0 F 0 d1_l0 = true := checkDesubChildren_cons_of d5_ok d1_l1_ok
private def d1 : DesubTree := BP 0 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 7) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l7 : List DesubTree := d1 :: d0_tl
private theorem d0_l7_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 7 d0_l7 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d6 : DesubTree := (DL 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 6) d6 = true := rfl
private def d0_l6 : List DesubTree := d6 :: d0_l7
private theorem d0_l6_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 6 d0_l6 = true := checkDesubChildren_cons_of d6_ok d0_l7_ok
private def d7 : DesubTree := (DL 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 5) d7 = true := rfl
private def d0_l5 : List DesubTree := d7 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d7_ok d0_l6_ok
private def d8_tl : List DesubTree := [(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d8_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 4) 0 F 4 d8_tl = true := rfl
private def d9 : DesubTree := (DG 1 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 4).setP 0 3) d9 = true := rfl
private def d8_l3 : List DesubTree := d9 :: d8_tl
private theorem d8_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 4) 0 F 3 d8_l3 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d10 : DesubTree := (DR 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 4).setP 0 2) d10 = true := rfl
private def d8_l2 : List DesubTree := d10 :: d8_l3
private theorem d8_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 4) 0 F 2 d8_l2 = true := checkDesubChildren_cons_of d10_ok d8_l3_ok
private def d11 : DesubTree := (DR 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 4).setP 0 1) d11 = true := rfl
private def d8_l1 : List DesubTree := d11 :: d8_l2
private theorem d8_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 4) 0 F 1 d8_l1 = true := checkDesubChildren_cons_of d11_ok d8_l2_ok
private def d12 : DesubTree := (DR 0)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl lst_2260 ((A0.setS 0 4).setP 0 0) d12 = true := rfl
private def d8_l0 : List DesubTree := d12 :: d8_l1
private theorem d8_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2260 (A0.setS 0 4) 0 F 0 d8_l0 = true := checkDesubChildren_cons_of d12_ok d8_l1_ok
private def d8 : DesubTree := BP 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 4) d8 = true := checkDesubTree_branchP_of rfl d8_l0_ok
private def d0_l4 : List DesubTree := d8 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d8_ok d0_l5_ok
private def d13 : DesubTree := (DL 0)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 3) d13 = true := rfl
private def d0_l3 : List DesubTree := d13 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d13_ok d0_l4_ok
private def d14 : DesubTree := (DL 0)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 2) d14 = true := rfl
private def d0_l2 : List DesubTree := d14 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d14_ok d0_l3_ok
private def d15 : DesubTree := (DL 0)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 1) d15 = true := rfl
private def d0_l1 : List DesubTree := d15 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d15_ok d0_l2_ok
private def d16 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d16_ok : checkDesubTree certSigmaS10Tbl lst_2260 (A0.setS 0 0) d16 = true := rfl
private def d0_l0 : List DesubTree := d16 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2260 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d16_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_2260 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private def h19 : HereWit := (DF 7)
private theorem h19_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F] h19 = true := rfl
private def h21 : HereWit := (DF 7)
private theorem h21_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,F] h21 = true := rfl
private def t22 : ShortTree := PF
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,F] t22 = true := rfl
private def h24 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T,F,F] h24 = true := rfl
private def t25 : ShortTree := (PR 7 0)
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T,F,F] t25 = true := rfl
private def h27 : HereWit := (DF 3)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T,T,F,F] h27 = true := rfl
private def h29 : HereWit := (DF 7)
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,T,T,F,F] h29 = true := rfl
private def h31 : HereWit := (DF 9)
private theorem h31_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,F,T,T,F,F] h31 = true := rfl
private def t32 : ShortTree := PF
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,F,T,T,F,F] t32 = true := rfl
private def h34 : HereWit := (DF 7)
private theorem h34_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T,F,F,T,T,F,F] h34 = true := rfl
private def t35 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SL (DF 3)) PF))) PF)
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T,F,F,T,T,F,F] t35 = true := rfl
private def h37 : HereWit := (DF 3)
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T,T,F,F,T,T,F,F] h37 = true := rfl
private def h39 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,T,T,F,F,T,T,F,F] h39 = true := rfl
private def t40 : ShortTree := PF
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,T,T,F,F,T,T,F,F] t40 = true := rfl
private def t41 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF)
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,T,T,F,F,T,T,F,F] t41 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T,T,F,F,T,T,F,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t42 : ShortTree := PF
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T,T,F,F,T,T,F,F] t42 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t42
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T,F,F,T,T,F,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t42_ok
private def t33 : ShortTree := SN (some h34) t35 t36
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,F,T,T,F,F] t33 = true := checkShortTree_node_of h34_ok t35_ok t36_ok
private def t30 : ShortTree := SN (some h31) t32 t33
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,T,T,F,F] t30 = true := checkShortTree_node_of h31_ok t32_ok t33_ok
private def t43 : ShortTree := (PR 7 0)
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,T,T,F,F] t43 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t43
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T,T,F,F] t28 = true := checkShortTree_node_of h29_ok t30_ok t43_ok
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T,T,F,F] t44 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t44
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T,F,F] t26 = true := checkShortTree_node_of h27_ok t28_ok t44_ok
private def t23 : ShortTree := SN (some h24) t25 t26
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t26_ok
private def t20 : ShortTree := SN (some h21) t22 t23
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F] t20 = true := checkShortTree_node_of h21_ok t22_ok t23_ok
private def t45 : ShortTree := (PR 7 0)
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F] t45 = true := rfl
private def t18 : ShortTree := SN (some h19) t20 t45
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F] t18 = true := checkShortTree_node_of h19_ok t20_ok t45_ok
private def h47 : HereWit := (DF 3)
private theorem h47_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T] h47 = true := rfl
private def h49 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,T] h49 = true := rfl
private def h51 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h51_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,F,T] h51 = true := rfl
private def t52 : ShortTree := PF
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,F,T] t52 = true := rfl
private def h54 : HereWit := (DF 7)
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T,F,F,T] h54 = true := rfl
private def t55 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T,F,F,T] t55 = true := rfl
private def h57 : HereWit := (DF 3)
private theorem h57_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T,T,F,F,T] h57 = true := rfl
private def h59 : HereWit := (DF 9)
private theorem h59_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,T,T,F,F,T] h59 = true := rfl
private def t60 : ShortTree := (PR 3 2)
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,T,T,F,F,T] t60 = true := rfl
private def h62 : HereWit := (DF 3)
private theorem h62_ok : checkHereWit certSigmaS10Tbl st_2260 2 [T,F,T,T,F,F,T] h62 = true := rfl
private def h64 : HereWit := (DF 3)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,T,F,T,T,F,F,T] h64 = true := rfl
private def h66 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h66_ok : checkHereWit certSigmaS10Tbl st_2260 2 [F,F,T,F,T,T,F,F,T] h66 = true := rfl
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,F,T,F,T,T,F,F,T] t67 = true := rfl
private def t68 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (DF 9)) PF))
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,F,T,F,T,T,F,F,T] t68 = true := rfl
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,T,F,T,T,F,F,T] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t69 : ShortTree := PF
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,T,F,T,T,F,F,T] t69 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t69
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T,F,T,T,F,F,T] t63 = true := checkShortTree_node_of h64_ok t65_ok t69_ok
private def t70 : ShortTree := PF
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T,F,T,T,F,F,T] t70 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t70
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,T,T,F,F,T] t61 = true := checkShortTree_node_of h62_ok t63_ok t70_ok
private def t58 : ShortTree := SN (some h59) t60 t61
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T,T,F,F,T] t58 = true := checkShortTree_node_of h59_ok t60_ok t61_ok
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T,T,F,F,T] t71 = true := rfl
private def t56 : ShortTree := SN (some h57) t58 t71
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T,F,F,T] t56 = true := checkShortTree_node_of h57_ok t58_ok t71_ok
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,F,T] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def t50 : ShortTree := SN (some h51) t52 t53
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,F,T] t50 = true := checkShortTree_node_of h51_ok t52_ok t53_ok
private def t72 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 3))) PF) PF)) PF))) PF) PF)
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,F,T] t72 = true := rfl
private def t48 : ShortTree := SN (some h49) t50 t72
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [F,T] t48 = true := checkShortTree_node_of h49_ok t50_ok t72_ok
private def t73 : ShortTree := (PR 3 2)
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T,T] t73 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t73
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [T] t46 = true := checkShortTree_node_of h47_ok t48_ok t73_ok
private def t17 : ShortTree := SN none t18 t46
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_2260 2 F [] t17 = true := checkShortTree_node_of rfl t18_ok t46_ok
private theorem st_2260_ok : ∃ st mv, certSigmaS10Tbl.get 2260 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2260) (mv := MF 2 F (LD d0) t17) rfl (checkSigmaMove_freeze_of rfl d0_ok t17_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2261 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2263 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2265 sl2 = true := rfl

private def st_2266 : SState := (SS [(SF [0] [] [F,F,T,T] [T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T] [T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T] [T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T]] [] [T])] 1)
private def h76 : HereWit := (DF 7)
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_2266 2 [F] h76 = true := rfl
private def h78 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_2266 2 [F,F] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_2266 2 T [F,F,F] t79 = true := rfl
private def t80 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2266 2 T [F,F,T] t80 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_2266 2 T [F,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t81 : ShortTree := (PL 7 0)
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_2266 2 T [F,T] t81 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t81
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_2266 2 T [F] t75 = true := checkShortTree_node_of h76_ok t77_ok t81_ok
private def t82 : ShortTree := (PL 7 0)
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2266 2 T [T] t82 = true := rfl
private def t74 : ShortTree := SN none t75 t82
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_2266 2 T [] t74 = true := checkShortTree_node_of rfl t75_ok t82_ok
private theorem st_2266_ok : ∃ st mv, certSigmaS10Tbl.get 2266 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2266) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t74) rfl (checkSigmaMove_freeze_of rfl rfl t74_ok)

private def st_2267 : SState := (SS [(SF [0] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T]] [] [T])] 1)
private def t84 : ShortTree := (PL 4 0)
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [F] t84 = true := rfl
private def h86 : HereWit := (DF 2)
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_2267 1 [T] h86 = true := rfl
private def h88 : HereWit := (DF 2)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_2267 1 [T,F] h88 = true := rfl
private def h90 : HereWit := (DF 4)
private theorem h90_ok : checkHereWit certSigmaS10Tbl st_2267 1 [T,F,F] h90 = true := rfl
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,F,F,F] t91 = true := rfl
private def h93 : HereWit := (DF 4)
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_2267 1 [T,F,F,T] h93 = true := rfl
private def t94 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,F,F,T,F] t94 = true := rfl
private def t95 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,F,F,T,T] t95 = true := rfl
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,F,F,T] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,F,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t96 : ShortTree := (PL 2 1)
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,F,T] t96 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t96
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t96_ok
private def t97 : ShortTree := (PL 2 1)
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T,T] t97 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t97
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [T] t85 = true := checkShortTree_node_of h86_ok t87_ok t97_ok
private def t83 : ShortTree := SN none t84 t85
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_2267 1 T [] t83 = true := checkShortTree_node_of rfl t84_ok t85_ok
private theorem st_2267_ok : ∃ st mv, certSigmaS10Tbl.get 2267 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2267) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t83) rfl (checkSigmaMove_freeze_of rfl rfl t83_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2268 sl3 = true := rfl

private def st_2269 : SState := (SS [(SF [0] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T]] [] [T])] 1)
private def t99 : ShortTree := (PR 4 0)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [F] t99 = true := rfl
private def h101 : HereWit := (DF 2)
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_2269 1 [T] h101 = true := rfl
private def h103 : HereWit := (DF 4)
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_2269 1 [F,T] h103 = true := rfl
private def h105 : HereWit := (DF 4)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_2269 1 [F,F,T] h105 = true := rfl
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [F,F,F,T] t106 = true := rfl
private def h108 : HereWit := (DF 4)
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_2269 1 [T,F,F,T] h108 = true := rfl
private def t109 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [F,T,F,F,T] t109 = true := rfl
private def h111 : HereWit := (DF 2)
private theorem h111_ok : checkHereWit certSigmaS10Tbl st_2269 1 [T,T,F,F,T] h111 = true := rfl
private def h113 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h113_ok : checkHereWit certSigmaS10Tbl st_2269 1 [F,T,T,F,F,T] h113 = true := rfl
private def t114 : ShortTree := (PR 2 2)
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [F,F,T,T,F,F,T] t114 = true := rfl
private def t115 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF))) PF) PF)
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [T,F,T,T,F,F,T] t115 = true := rfl
private def t112 : ShortTree := SN (some h113) t114 t115
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [F,T,T,F,F,T] t112 = true := checkShortTree_node_of h113_ok t114_ok t115_ok
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [T,T,T,F,F,T] t116 = true := rfl
private def t110 : ShortTree := SN (some h111) t112 t116
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [T,T,F,F,T] t110 = true := checkShortTree_node_of h111_ok t112_ok t116_ok
private def t107 : ShortTree := SN (some h108) t109 t110
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [T,F,F,T] t107 = true := checkShortTree_node_of h108_ok t109_ok t110_ok
private def t104 : ShortTree := SN (some h105) t106 t107
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [F,F,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t107_ok
private def t117 : ShortTree := (PR 4 0)
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [T,F,T] t117 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t117
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [F,T] t102 = true := checkShortTree_node_of h103_ok t104_ok t117_ok
private def t118 : ShortTree := (PR 2 2)
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [T,T] t118 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t118
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [T] t100 = true := checkShortTree_node_of h101_ok t102_ok t118_ok
private def t98 : ShortTree := SN none t99 t100
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_2269 1 F [] t98 = true := checkShortTree_node_of rfl t99_ok t100_ok
private theorem st_2269_ok : ∃ st mv, certSigmaS10Tbl.get 2269 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2269) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t98) rfl (checkSigmaMove_freeze_of rfl rfl t98_ok)

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2270 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 2783 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2272 sl5 = true := rfl

private def st_2273 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t120 : ShortTree := (PL 7 0)
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [F] t120 = true := rfl
private def h122 : HereWit := (DF 3)
private theorem h122_ok : checkHereWit certSigmaS10Tbl st_2273 2 [T] h122 = true := rfl
private def h124 : HereWit := (DF 3)
private theorem h124_ok : checkHereWit certSigmaS10Tbl st_2273 2 [T,F] h124 = true := rfl
private def h126 : HereWit := (DF 7)
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_2273 2 [T,F,F] h126 = true := rfl
private def t127 : ShortTree := PF
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,F,F] t127 = true := rfl
private def h129 : HereWit := (DF 7)
private theorem h129_ok : checkHereWit certSigmaS10Tbl st_2273 2 [T,F,F,T] h129 = true := rfl
private def h131 : HereWit := (DF 7)
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_2273 2 [T,F,F,T,F] h131 = true := rfl
private def t132 : ShortTree := (PL 7 0)
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,F,T,F,F] t132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF))
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,F,T,F,T] t133 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,F,T,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t134 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PL 7 0) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,F,T,T] t134 = true := rfl
private def t128 : ShortTree := SN (some h129) t130 t134
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,F,T] t128 = true := checkShortTree_node_of h129_ok t130_ok t134_ok
private def t125 : ShortTree := SN (some h126) t127 t128
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,F] t125 = true := checkShortTree_node_of h126_ok t127_ok t128_ok
private def t135 : ShortTree := (PL 3 1)
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F,T] t135 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t135
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,F] t123 = true := checkShortTree_node_of h124_ok t125_ok t135_ok
private def t136 : ShortTree := (PL 3 1)
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T,T] t136 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t136
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [T] t121 = true := checkShortTree_node_of h122_ok t123_ok t136_ok
private def t119 : ShortTree := SN none t120 t121
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_2273 2 T [] t119 = true := checkShortTree_node_of rfl t120_ok t121_ok
private theorem st_2273_ok : ∃ st mv, certSigmaS10Tbl.get 2273 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2273) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t119) rfl (checkSigmaMove_freeze_of rfl rfl t119_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2274 sl6 = true := rfl

private def st_2275 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [] [T])] 1)
private def t138 : ShortTree := (PR 7 0)
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [F] t138 = true := rfl
private def h140 : HereWit := (DF 3)
private theorem h140_ok : checkHereWit certSigmaS10Tbl st_2275 2 [T] h140 = true := rfl
private def h142 : HereWit := (DF 7)
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_2275 2 [F,T] h142 = true := rfl
private def h144 : HereWit := (DF 7)
private theorem h144_ok : checkHereWit certSigmaS10Tbl st_2275 2 [F,F,T] h144 = true := rfl
private def t145 : ShortTree := PF
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [F,F,F,T] t145 = true := rfl
private def h147 : HereWit := (DF 7)
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_2275 2 [T,F,F,T] h147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [F,T,F,F,T] t148 = true := rfl
private def h150 : HereWit := (DF 3)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_2275 2 [T,T,F,F,T] h150 = true := rfl
private def t151 : ShortTree := (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [F,T,T,F,F,T] t151 = true := rfl
private def t152 : ShortTree := PF
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [T,T,T,F,F,T] t152 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [T,T,F,F,T] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [T,F,F,T] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [F,F,T] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def t153 : ShortTree := (PR 7 0)
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [T,F,T] t153 = true := rfl
private def t141 : ShortTree := SN (some h142) t143 t153
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [F,T] t141 = true := checkShortTree_node_of h142_ok t143_ok t153_ok
private def t154 : ShortTree := (PR 3 2)
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [T,T] t154 = true := rfl
private def t139 : ShortTree := SN (some h140) t141 t154
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [T] t139 = true := checkShortTree_node_of h140_ok t141_ok t154_ok
private def t137 : ShortTree := SN none t138 t139
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2275 2 F [] t137 = true := checkShortTree_node_of rfl t138_ok t139_ok
private theorem st_2275_ok : ∃ st mv, certSigmaS10Tbl.get 2275 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2275) (mv := MF 2 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t137) rfl (checkSigmaMove_freeze_of rfl rfl t137_ok)

private def sl7 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2276 sl7 = true := rfl

private def st_2277 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def t156 : ShortTree := (PR 7 0)
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [F] t156 = true := rfl
private def h158 : HereWit := (DF 3)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_2277 2 [T] h158 = true := rfl
private def h160 : HereWit := (DF 7)
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_2277 2 [F,T] h160 = true := rfl
private def h162 : HereWit := (DF 7)
private theorem h162_ok : checkHereWit certSigmaS10Tbl st_2277 2 [F,F,T] h162 = true := rfl
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [F,F,F,T] t163 = true := rfl
private def h165 : HereWit := (DF 7)
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_2277 2 [T,F,F,T] h165 = true := rfl
private def t166 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [F,T,F,F,T] t166 = true := rfl
private def h168 : HereWit := (DF 3)
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_2277 2 [T,T,F,F,T] h168 = true := rfl
private def t169 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [F,T,T,F,F,T] t169 = true := rfl
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [T,T,T,F,F,T] t170 = true := rfl
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [T,T,F,F,T] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [T,F,F,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [F,F,T] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t171 : ShortTree := (PR 7 0)
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [T,F,T] t171 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t171
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t171_ok
private def t172 : ShortTree := (PR 3 2)
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [T,T] t172 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t172
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [T] t157 = true := checkShortTree_node_of h158_ok t159_ok t172_ok
private def t155 : ShortTree := SN none t156 t157
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2277 2 F [] t155 = true := checkShortTree_node_of rfl t156_ok t157_ok
private theorem st_2277_ok : ∃ st mv, certSigmaS10Tbl.get 2277 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2277) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t155) rfl (checkSigmaMove_freeze_of rfl rfl t155_ok)

private def sl8 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LS (SW 2784 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2278 sl8 = true := rfl

private def st_2280 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def t173 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2280 1 T [] t173 = true := rfl
private theorem st_2280_ok : ∃ st mv, certSigmaS10Tbl.get 2280 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2280) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t173) rfl (checkSigmaMove_freeze_of rfl rfl t173_ok)

private def st_2281 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h176 : HereWit := (DF 4)
private theorem h176_ok : checkHereWit certSigmaS10Tbl st_2281 1 [F] h176 = true := rfl
private def t177 : ShortTree := (PL 4 0)
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_2281 1 T [F,F] t177 = true := rfl
private def h179 : HereWit := (DF 4)
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_2281 1 [F,T] h179 = true := rfl
private def t180 : ShortTree := (PL 2 1)
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_2281 1 T [F,T,F] t180 = true := rfl
private def t181 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF))) (PL 4 0))) PF) PF)
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_2281 1 T [F,T,T] t181 = true := rfl
private def t178 : ShortTree := SN (some h179) t180 t181
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2281 1 T [F,T] t178 = true := checkShortTree_node_of h179_ok t180_ok t181_ok
private def t175 : ShortTree := SN (some h176) t177 t178
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2281 1 T [F] t175 = true := checkShortTree_node_of h176_ok t177_ok t178_ok
private def t182 : ShortTree := (PL 4 0)
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_2281 1 T [T] t182 = true := rfl
private def t174 : ShortTree := SN none t175 t182
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_2281 1 T [] t174 = true := checkShortTree_node_of rfl t175_ok t182_ok
private theorem st_2281_ok : ∃ st mv, certSigmaS10Tbl.get 2281 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2281) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t174) rfl (checkSigmaMove_freeze_of rfl rfl t174_ok)

private def sl9 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2282 sl9 = true := rfl

private def st_2283 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T]] [] [T])] 1)
private def h185 : HereWit := (DF 4)
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_2283 1 [F] h185 = true := rfl
private def h187 : HereWit := (DF 4)
private theorem h187_ok : checkHereWit certSigmaS10Tbl st_2283 1 [F,F] h187 = true := rfl
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [F,F,F] t188 = true := rfl
private def h190 : HereWit := (DF 4)
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_2283 1 [F,F,T] h190 = true := rfl
private def t191 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2786 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF) PF))) PF) PF)))
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [F,F,T,F] t191 = true := rfl
private def t192 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2787 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 2788 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [F,F,T,T] t192 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [F,F,T] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [F,F] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def t193 : ShortTree := (PL 4 0)
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [F,T] t193 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t193
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [F] t184 = true := checkShortTree_node_of h185_ok t186_ok t193_ok
private def t194 : ShortTree := (PL 4 0)
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [T] t194 = true := rfl
private def t183 : ShortTree := SN none t184 t194
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2283 1 T [] t183 = true := checkShortTree_node_of rfl t184_ok t194_ok
private theorem st_2283_ok : ∃ st mv, certSigmaS10Tbl.get 2283 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2283) (mv := MF 1 T (LS (SW 2785 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t183) rfl (checkSigmaMove_freeze_of rfl rfl t183_ok)

private def st_2284 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 0)
private def h197 : HereWit := (DF 0)
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_2284 0 [F] h197 = true := rfl
private def h199 : HereWit := (DF 0)
private theorem h199_ok : checkHereWit certSigmaS10Tbl st_2284 0 [F,F] h199 = true := rfl
private def t200 : ShortTree := PF
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [F,F,F] t200 = true := rfl
private def h202 : HereWit := (DF 0)
private theorem h202_ok : checkHereWit certSigmaS10Tbl st_2284 0 [F,F,T] h202 = true := rfl
private def t203 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [F,F,T,F] t203 = true := rfl
private def t204 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2790 1 0 0 0 [1,2,0,4,3])))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [F,F,T,T] t204 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [F,F,T] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t198 : ShortTree := SN (some h199) t200 t201
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [F,F] t198 = true := checkShortTree_node_of h199_ok t200_ok t201_ok
private def t205 : ShortTree := (PL 0 0)
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [F,T] t205 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t205
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [F] t196 = true := checkShortTree_node_of h197_ok t198_ok t205_ok
private def t206 : ShortTree := (PL 0 0)
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [T] t206 = true := rfl
private def t195 : ShortTree := SN none t196 t206
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_2284 0 T [] t195 = true := checkShortTree_node_of rfl t196_ok t206_ok
private theorem st_2284_ok : ∃ st mv, certSigmaS10Tbl.get 2284 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2284) (mv := MF 0 T (LS (SW 2789 0 1 0 0 [0,1,2,3,4,5,6,7])) t195) rfl (checkSigmaMove_freeze_of rfl rfl t195_ok)

private def st_2285 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 0)
private def h209 : HereWit := (DF 4)
private theorem h209_ok : checkHereWit certSigmaS10Tbl st_2285 1 [F] h209 = true := rfl
private def h211 : HereWit := (DF 4)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_2285 1 [F,F] h211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [F,F,F] t212 = true := rfl
private def h214 : HereWit := (DF 4)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_2285 1 [F,F,T] h214 = true := rfl
private def t215 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [F,F,T,F] t215 = true := rfl
private def t216 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 5))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [F,F,T,T] t216 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [F,F,T] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [F,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t217 : ShortTree := (PL 4 0)
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [F,T] t217 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t217
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [F] t208 = true := checkShortTree_node_of h209_ok t210_ok t217_ok
private def t218 : ShortTree := (PL 4 0)
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [T] t218 = true := rfl
private def t207 : ShortTree := SN none t208 t218
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2285 1 T [] t207 = true := checkShortTree_node_of rfl t208_ok t218_ok
private theorem st_2285_ok : ∃ st mv, certSigmaS10Tbl.get 2285 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2285) (mv := MF 1 T (LS (SW 2791 1 0 0 0 [4,5,7,6,0,1,3,2])) t207) rfl (checkSigmaMove_freeze_of rfl rfl t207_ok)

private def st_2286 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 0)
private def t220 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 7)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2793 0 0 0 0 [0,4,1,2,3]))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_2286 1 F [F] t220 = true := rfl
private def t221 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_2286 1 F [T] t221 = true := rfl
private def t219 : ShortTree := SN none t220 t221
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_2286 1 F [] t219 = true := checkShortTree_node_of rfl t220_ok t221_ok
private theorem st_2286_ok : ∃ st mv, certSigmaS10Tbl.get 2286 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2286) (mv := MF 1 F (LS (SW 2792 1 0 0 0 [4,5,7,6,0,1,3,2])) t219) rfl (checkSigmaMove_freeze_of rfl rfl t219_ok)

private def st_2287 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def lst_2287 : SState := ⟨st_2287.frags, setBit4 st_2287.lmask 2⟩
private def d222_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0)]
private theorem d222_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2287 A0 0 T 5 d222_tl = true := rfl
private def d223 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d223_ok : checkDesubTree certSigmaS10Tbl lst_2287 (A0.setS 0 4) d223 = true := rfl
private def d222_l4 : List DesubTree := d223 :: d222_tl
private theorem d222_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2287 A0 0 T 4 d222_l4 = true := checkDesubChildren_cons_of d223_ok d222_tl_ok
private def d224 : DesubTree := (DL 0)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl lst_2287 (A0.setS 0 3) d224 = true := rfl
private def d222_l3 : List DesubTree := d224 :: d222_l4
private theorem d222_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2287 A0 0 T 3 d222_l3 = true := checkDesubChildren_cons_of d224_ok d222_l4_ok
private def d225 : DesubTree := (DL 0)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl lst_2287 (A0.setS 0 2) d225 = true := rfl
private def d222_l2 : List DesubTree := d225 :: d222_l3
private theorem d222_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2287 A0 0 T 2 d222_l2 = true := checkDesubChildren_cons_of d225_ok d222_l3_ok
private def d226 : DesubTree := (DL 0)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl lst_2287 (A0.setS 0 1) d226 = true := rfl
private def d222_l1 : List DesubTree := d226 :: d222_l2
private theorem d222_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2287 A0 0 T 1 d222_l1 = true := checkDesubChildren_cons_of d226_ok d222_l2_ok
private def d227 : DesubTree := (DL 0)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl lst_2287 (A0.setS 0 0) d227 = true := rfl
private def d222_l0 : List DesubTree := d227 :: d222_l1
private theorem d222_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2287 A0 0 T 0 d222_l0 = true := checkDesubChildren_cons_of d227_ok d222_l1_ok
private def d222 : DesubTree := BS 0 d222_l0
private theorem d222_ok : checkDesubTree certSigmaS10Tbl lst_2287 A0 d222 = true := checkDesubTree_branchS_of rfl d222_l0_ok
private def h230 : HereWit := (DF 7)
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F] h230 = true := rfl
private def t231 : ShortTree := (PL 7 0)
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,F] t231 = true := rfl
private def h233 : HereWit := (DF 7)
private theorem h233_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F,T] h233 = true := rfl
private def t234 : ShortTree := (PL 3 1)
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,F] t234 = true := rfl
private def h236 : HereWit := (DF 3)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F,T,T] h236 = true := rfl
private def h238 : HereWit := (DF 3)
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F,T,T,F] h238 = true := rfl
private def h240 : HereWit := (DF 7)
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F,T,T,F,F] h240 = true := rfl
private def t241 : ShortTree := PF
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,F] t241 = true := rfl
private def h243 : HereWit := (DF 7)
private theorem h243_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F,T,T,F,F,T] h243 = true := rfl
private def t244 : ShortTree := (PL 7 0)
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,T,F] t244 = true := rfl
private def h246 : HereWit := (DF 3)
private theorem h246_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F,T,T,F,F,T,T] h246 = true := rfl
private def h248 : HereWit := (DF 3)
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_2287 2 [F,T,T,F,F,T,T,F] h248 = true := rfl
private def t249 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,T,T,F,F] t249 = true := rfl
private def t250 : ShortTree := PF
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,T,T,F,T] t250 = true := rfl
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,T,T,F] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t251 : ShortTree := PF
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,T,T,T] t251 = true := rfl
private def t245 : ShortTree := SN (some h246) t247 t251
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,T,T] t245 = true := checkShortTree_node_of h246_ok t247_ok t251_ok
private def t242 : ShortTree := SN (some h243) t244 t245
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t245_ok
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,F] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t252 : ShortTree := PF
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F,T] t252 = true := rfl
private def t237 : ShortTree := SN (some h238) t239 t252
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,F] t237 = true := checkShortTree_node_of h238_ok t239_ok t252_ok
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T,T] t253 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t253
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T,T] t235 = true := checkShortTree_node_of h236_ok t237_ok t253_ok
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F,T] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [F] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def h255 : HereWit := (DF 3)
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T] h255 = true := rfl
private def h257 : HereWit := (DF 3)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T,F] h257 = true := rfl
private def h259 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T,F,F] h259 = true := rfl
private def t260 : ShortTree := PF
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,F] t260 = true := rfl
private def h262 : HereWit := (DF 7)
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T,F,F,T] h262 = true := rfl
private def h264 : HereWit := (DF 7)
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T,F,F,T,F] h264 = true := rfl
private def h266 : HereWit := (DF 7)
private theorem h266_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T,F,F,T,F,F] h266 = true := rfl
private def t267 : ShortTree := PF
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,F,F] t267 = true := rfl
private def h269 : HereWit := (DF 7)
private theorem h269_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T,F,F,T,F,F,T] h269 = true := rfl
private def h271 : HereWit := (DF 7)
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_2287 2 [T,F,F,T,F,F,T,F] h271 = true := rfl
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,F,T,F,F] t272 = true := rfl
private def t273 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,F,T,F,T] t273 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,F,T,F] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t274 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,F,T,T] t274 = true := rfl
private def t268 : ShortTree := SN (some h269) t270 t274
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,F,T] t268 = true := checkShortTree_node_of h269_ok t270_ok t274_ok
private def t265 : ShortTree := SN (some h266) t267 t268
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,F] t265 = true := checkShortTree_node_of h266_ok t267_ok t268_ok
private def t275 : ShortTree := (PL 7 0)
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F,T] t275 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t275
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,F] t263 = true := checkShortTree_node_of h264_ok t265_ok t275_ok
private def t276 : ShortTree := (PL 7 0)
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T,T] t276 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t276
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F,T] t261 = true := checkShortTree_node_of h262_ok t263_ok t276_ok
private def t258 : ShortTree := SN (some h259) t260 t261
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,F] t258 = true := checkShortTree_node_of h259_ok t260_ok t261_ok
private def t277 : ShortTree := (PL 3 1)
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F,T] t277 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t277
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t277_ok
private def t278 : ShortTree := (PL 3 1)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T,T] t278 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t278
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [T] t254 = true := checkShortTree_node_of h255_ok t256_ok t278_ok
private def t228 : ShortTree := SN none t229 t254
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_2287 2 T [] t228 = true := checkShortTree_node_of rfl t229_ok t254_ok
private theorem st_2287_ok : ∃ st mv, certSigmaS10Tbl.get 2287 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2287) (mv := MF 2 T (LD d222) t228) rfl (checkSigmaMove_freeze_of rfl d222_ok t228_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2288 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2290 sl11 = true := rfl

private def st_2291 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 1)
private def h281 : HereWit := (DF 4)
private theorem h281_ok : checkHereWit certSigmaS10Tbl st_2291 1 [F] h281 = true := rfl
private def h283 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_2291 1 [F,F] h283 = true := rfl
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,F] t284 = true := rfl
private def h286 : HereWit := (DF 4)
private theorem h286_ok : checkHereWit certSigmaS10Tbl st_2291 1 [F,F,T] h286 = true := rfl
private def h288 : HereWit := (DF 4)
private theorem h288_ok : checkHereWit certSigmaS10Tbl st_2291 1 [F,F,T,F] h288 = true := rfl
private def h290 : HereWit := (DF 4)
private theorem h290_ok : checkHereWit certSigmaS10Tbl st_2291 1 [F,F,T,F,F] h290 = true := rfl
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,F,F,F] t291 = true := rfl
private def h293 : HereWit := (DF 4)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_2291 1 [F,F,T,F,F,T] h293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)))
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,F,F,T,F] t294 = true := rfl
private def t295 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF)
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,F,F,T,T] t295 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,F,F,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,F,F] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def t296 : ShortTree := (PL 4 0)
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,F,T] t296 = true := rfl
private def t287 : ShortTree := SN (some h288) t289 t296
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,F] t287 = true := checkShortTree_node_of h288_ok t289_ok t296_ok
private def t297 : ShortTree := (PL 4 0)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T,T] t297 = true := rfl
private def t285 : ShortTree := SN (some h286) t287 t297
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F,T] t285 = true := checkShortTree_node_of h286_ok t287_ok t297_ok
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t298 : ShortTree := (PL 4 0)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F,T] t298 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t298
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [F] t280 = true := checkShortTree_node_of h281_ok t282_ok t298_ok
private def t299 : ShortTree := (PL 4 0)
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [T] t299 = true := rfl
private def t279 : ShortTree := SN none t280 t299
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_2291 1 T [] t279 = true := checkShortTree_node_of rfl t280_ok t299_ok
private theorem st_2291_ok : ∃ st mv, certSigmaS10Tbl.get 2291 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2291) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t279) rfl (checkSigmaMove_freeze_of rfl rfl t279_ok)

private def st_2292 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T])] 1)
private def t301 : ShortTree := (PL 4 0)
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_2292 1 T [F] t301 = true := rfl
private def h303 : HereWit := (DF 2)
private theorem h303_ok : checkHereWit certSigmaS10Tbl st_2292 1 [T] h303 = true := rfl
private def h305 : HereWit := (DF 2)
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_2292 1 [T,F] h305 = true := rfl
private def t306 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)))
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_2292 1 T [T,F,F] t306 = true := rfl
private def t307 : ShortTree := (PL 2 1)
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_2292 1 T [T,F,T] t307 = true := rfl
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_2292 1 T [T,F] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def t308 : ShortTree := (PL 2 1)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2292 1 T [T,T] t308 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t308
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_2292 1 T [T] t302 = true := checkShortTree_node_of h303_ok t304_ok t308_ok
private def t300 : ShortTree := SN none t301 t302
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2292 1 T [] t300 = true := checkShortTree_node_of rfl t301_ok t302_ok
private theorem st_2292_ok : ∃ st mv, certSigmaS10Tbl.get 2292 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2292) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t300) rfl (checkSigmaMove_freeze_of rfl rfl t300_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 2293 sl12 = true := rfl

private def st_2294 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T])] 1)
private def t309 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2795 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_2294 1 T [] t309 = true := rfl
private theorem st_2294_ok : ∃ st mv, certSigmaS10Tbl.get 2294 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2294) (mv := MF 1 T (LS (SW 2794 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t309) rfl (checkSigmaMove_freeze_of rfl rfl t309_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 2796 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 2295 sl13 = true := rfl

private def st_2296 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def h312 : HereWit := (DF 4)
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_2296 1 [F] h312 = true := rfl
private def h314 : HereWit := (DF 4)
private theorem h314_ok : checkHereWit certSigmaS10Tbl st_2296 1 [F,F] h314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [F,F,F] t315 = true := rfl
private def h317 : HereWit := (DF 4)
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_2296 1 [F,F,T] h317 = true := rfl
private def t318 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 2786 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [F,F,T,F] t318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 2798 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [F,F,T,T] t319 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [F,F,T] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [F,F] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t320 : ShortTree := (PL 4 0)
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [F,T] t320 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t320
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [F] t311 = true := checkShortTree_node_of h312_ok t313_ok t320_ok
private def t321 : ShortTree := (PL 4 0)
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [T] t321 = true := rfl
private def t310 : ShortTree := SN none t311 t321
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2296 1 T [] t310 = true := checkShortTree_node_of rfl t311_ok t321_ok
private theorem st_2296_ok : ∃ st mv, certSigmaS10Tbl.get 2296 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2296) (mv := MF 1 T (LS (SW 2797 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t310) rfl (checkSigmaMove_freeze_of rfl rfl t310_ok)

private def st_2297 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 0)
private def t323 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_2297 0 F [F] t323 = true := rfl
private def t324 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2800 1 0 0 0 [0,1,2,3,4]))) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2297 0 F [T] t324 = true := rfl
private def t322 : ShortTree := SN none t323 t324
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2297 0 F [] t322 = true := checkShortTree_node_of rfl t323_ok t324_ok
private theorem st_2297_ok : ∃ st mv, certSigmaS10Tbl.get 2297 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2297) (mv := MF 0 F (LS (SW 2799 0 1 0 0 [0,1,2,3,4,5,6,7])) t322) rfl (checkSigmaMove_freeze_of rfl rfl t322_ok)

private def st_2298 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [T])] 1)
private def h327 : HereWit := (DF 7)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_2298 2 [F] h327 = true := rfl
private def h329 : HereWit := (DF 7)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_2298 2 [F,F] h329 = true := rfl
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [F,F,F] t330 = true := rfl
private def h332 : HereWit := (DF 7)
private theorem h332_ok : checkHereWit certSigmaS10Tbl st_2298 2 [F,F,T] h332 = true := rfl
private def t333 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2802 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 2803 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) PF)))
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [F,F,T,F] t333 = true := rfl
private def t334 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [F,F,T,T] t334 = true := rfl
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [F,F,T] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [F,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t335 : ShortTree := (PL 7 0)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [F,T] t335 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t335
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [F] t326 = true := checkShortTree_node_of h327_ok t328_ok t335_ok
private def t336 : ShortTree := (PL 7 0)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [T] t336 = true := rfl
private def t325 : ShortTree := SN none t326 t336
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2298 2 T [] t325 = true := checkShortTree_node_of rfl t326_ok t336_ok
private theorem st_2298_ok : ∃ st mv, certSigmaS10Tbl.get 2298 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2298) (mv := MF 2 T (LS (SW 2801 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t325) rfl (checkSigmaMove_freeze_of rfl rfl t325_ok)

private def st_2299 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def lst_2299 : SState := ⟨st_2299.frags, setBit4 st_2299.lmask 2⟩
private def d337_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d337_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2299 A0 0 T 5 d337_tl = true := rfl
private def d338 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d338_ok : checkDesubTree certSigmaS10Tbl lst_2299 (A0.setS 0 4) d338 = true := rfl
private def d337_l4 : List DesubTree := d338 :: d337_tl
private theorem d337_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2299 A0 0 T 4 d337_l4 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d339 : DesubTree := (DL 0)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl lst_2299 (A0.setS 0 3) d339 = true := rfl
private def d337_l3 : List DesubTree := d339 :: d337_l4
private theorem d337_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2299 A0 0 T 3 d337_l3 = true := checkDesubChildren_cons_of d339_ok d337_l4_ok
private def d340 : DesubTree := (DL 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl lst_2299 (A0.setS 0 2) d340 = true := rfl
private def d337_l2 : List DesubTree := d340 :: d337_l3
private theorem d337_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2299 A0 0 T 2 d337_l2 = true := checkDesubChildren_cons_of d340_ok d337_l3_ok
private def d341 : DesubTree := (DL 0)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl lst_2299 (A0.setS 0 1) d341 = true := rfl
private def d337_l1 : List DesubTree := d341 :: d337_l2
private theorem d337_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2299 A0 0 T 1 d337_l1 = true := checkDesubChildren_cons_of d341_ok d337_l2_ok
private def d342 : DesubTree := (DL 0)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl lst_2299 (A0.setS 0 0) d342 = true := rfl
private def d337_l0 : List DesubTree := d342 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2299 A0 0 T 0 d337_l0 = true := checkDesubChildren_cons_of d342_ok d337_l1_ok
private def d337 : DesubTree := BS 0 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS10Tbl lst_2299 A0 d337 = true := checkDesubTree_branchS_of rfl d337_l0_ok
private def h345 : HereWit := (DF 7)
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F] h345 = true := rfl
private def t346 : ShortTree := (PL 7 0)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,F] t346 = true := rfl
private def h348 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h348_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F,T] h348 = true := rfl
private def t349 : ShortTree := (PL 3 1)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,F] t349 = true := rfl
private def h351 : HereWit := (DF 3)
private theorem h351_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F,T,T] h351 = true := rfl
private def h353 : HereWit := (DF 3)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F,T,T,F] h353 = true := rfl
private def h355 : HereWit := (DF 7)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F,T,T,F,F] h355 = true := rfl
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,F] t356 = true := rfl
private def h358 : HereWit := (DF 7)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F,T,T,F,F,T] h358 = true := rfl
private def h360 : HereWit := (DF 7)
private theorem h360_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F,T,T,F,F,T,F] h360 = true := rfl
private def t361 : ShortTree := (PL 3 1)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,T,F,F] t361 = true := rfl
private def h363 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_2299 2 [F,T,T,F,F,T,F,T] h363 = true := rfl
private def t364 : ShortTree := PF
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,T,F,T,F] t364 = true := rfl
private def t365 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,T,F,T,T] t365 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t365
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,T,F,T] t362 = true := checkShortTree_node_of h363_ok t364_ok t365_ok
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,T,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t366 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF)
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,T,T] t366 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t366
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F,T] t357 = true := checkShortTree_node_of h358_ok t359_ok t366_ok
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t367 : ShortTree := PF
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F,T] t367 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t367
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,F] t352 = true := checkShortTree_node_of h353_ok t354_ok t367_ok
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T,T] t368 = true := rfl
private def t350 : ShortTree := SN (some h351) t352 t368
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T,T] t350 = true := checkShortTree_node_of h351_ok t352_ok t368_ok
private def t347 : ShortTree := SN (some h348) t349 t350
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F,T] t347 = true := checkShortTree_node_of h348_ok t349_ok t350_ok
private def t344 : ShortTree := SN (some h345) t346 t347
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [F] t344 = true := checkShortTree_node_of h345_ok t346_ok t347_ok
private def t369 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 3 1)) (PL 3 1))
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [T] t369 = true := rfl
private def t343 : ShortTree := SN none t344 t369
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2299 2 T [] t343 = true := checkShortTree_node_of rfl t344_ok t369_ok
private theorem st_2299_ok : ∃ st mv, certSigmaS10Tbl.get 2299 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2299) (mv := MF 2 T (LD d337) t343) rfl (checkSigmaMove_freeze_of rfl d337_ok t343_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 2300 sl14 = true := rfl

private def st_2302 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [T])] 1)
private def t370 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2302 1 T [] t370 = true := rfl
private theorem st_2302_ok : ∃ st mv, certSigmaS10Tbl.get 2302 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2302) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t370) rfl (checkSigmaMove_freeze_of rfl rfl t370_ok)

private def st_2303 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t372 : ShortTree := (PL 7 0)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [F] t372 = true := rfl
private def h374 : HereWit := (DF 3)
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_2303 2 [T] h374 = true := rfl
private def h376 : HereWit := (DF 3)
private theorem h376_ok : checkHereWit certSigmaS10Tbl st_2303 2 [T,F] h376 = true := rfl
private def h378 : HereWit := (DF 7)
private theorem h378_ok : checkHereWit certSigmaS10Tbl st_2303 2 [T,F,F] h378 = true := rfl
private def t379 : ShortTree := PF
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,F,F] t379 = true := rfl
private def h381 : HereWit := (DF 7)
private theorem h381_ok : checkHereWit certSigmaS10Tbl st_2303 2 [T,F,F,T] h381 = true := rfl
private def h383 : HereWit := (DF 7)
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_2303 2 [T,F,F,T,F] h383 = true := rfl
private def t384 : ShortTree := (PL 7 0)
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,F,T,F,F] t384 = true := rfl
private def t385 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF))
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,F,T,F,T] t385 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,F,T,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t386 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,F,T,T] t386 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t386
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,F,T] t380 = true := checkShortTree_node_of h381_ok t382_ok t386_ok
private def t377 : ShortTree := SN (some h378) t379 t380
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,F] t377 = true := checkShortTree_node_of h378_ok t379_ok t380_ok
private def t387 : ShortTree := (PL 3 1)
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F,T] t387 = true := rfl
private def t375 : ShortTree := SN (some h376) t377 t387
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,F] t375 = true := checkShortTree_node_of h376_ok t377_ok t387_ok
private def t388 : ShortTree := (PL 3 1)
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T,T] t388 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t388
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [T] t373 = true := checkShortTree_node_of h374_ok t375_ok t388_ok
private def t371 : ShortTree := SN none t372 t373
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2303 2 T [] t371 = true := checkShortTree_node_of rfl t372_ok t373_ok
private theorem st_2303_ok : ∃ st mv, certSigmaS10Tbl.get 2303 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2303) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t371) rfl (checkSigmaMove_freeze_of rfl rfl t371_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 2304 sl15 = true := rfl

private def st_2305 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 1)
private def h391 : HereWit := (DF 7)
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_2305 2 [F] h391 = true := rfl
private def h393 : HereWit := (DF 7)
private theorem h393_ok : checkHereWit certSigmaS10Tbl st_2305 2 [F,F] h393 = true := rfl
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [F,F,F] t394 = true := rfl
private def h396 : HereWit := (DF 7)
private theorem h396_ok : checkHereWit certSigmaS10Tbl st_2305 2 [F,F,T] h396 = true := rfl
private def t397 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2805 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2806 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF) PF))) PF) PF)))
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [F,F,T,F] t397 = true := rfl
private def t398 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [F,F,T,T] t398 = true := rfl
private def t395 : ShortTree := SN (some h396) t397 t398
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [F,F,T] t395 = true := checkShortTree_node_of h396_ok t397_ok t398_ok
private def t392 : ShortTree := SN (some h393) t394 t395
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [F,F] t392 = true := checkShortTree_node_of h393_ok t394_ok t395_ok
private def t399 : ShortTree := (PL 7 0)
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [F,T] t399 = true := rfl
private def t390 : ShortTree := SN (some h391) t392 t399
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [F] t390 = true := checkShortTree_node_of h391_ok t392_ok t399_ok
private def t400 : ShortTree := (PL 7 0)
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [T] t400 = true := rfl
private def t389 : ShortTree := SN none t390 t400
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2305 2 T [] t389 = true := checkShortTree_node_of rfl t390_ok t400_ok
private theorem st_2305_ok : ∃ st mv, certSigmaS10Tbl.get 2305 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2305) (mv := MF 2 T (LS (SW 2804 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t389) rfl (checkSigmaMove_freeze_of rfl rfl t389_ok)

private def st_2306 : SState := (SS [(SF [0] [] [F,T,T] [T,F,T,T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T] [T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T] [T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T])] 1)
private def h403 : HereWit := (DF 7)
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_2306 2 [F] h403 = true := rfl
private def h405 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_2306 2 [F,F] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,F] t406 = true := rfl
private def h408 : HereWit := (DF 7)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_2306 2 [F,F,T] h408 = true := rfl
private def t409 : ShortTree := (SN (some (DF 7)) (PL 9 1) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,F] t409 = true := rfl
private def h411 : HereWit := (DF 3)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_2306 2 [F,F,T,T] h411 = true := rfl
private def h413 : HereWit := (DF 3)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_2306 2 [F,F,T,T,F] h413 = true := rfl
private def h415 : HereWit := (DF 7)
private theorem h415_ok : checkHereWit certSigmaS10Tbl st_2306 2 [F,F,T,T,F,F] h415 = true := rfl
private def t416 : ShortTree := PF
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,T,F,F,F] t416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,T,F,F,T] t417 = true := rfl
private def t414 : ShortTree := SN (some h415) t416 t417
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,T,F,F] t414 = true := checkShortTree_node_of h415_ok t416_ok t417_ok
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,T,F,T] t418 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t418
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,T,F] t412 = true := checkShortTree_node_of h413_ok t414_ok t418_ok
private def t419 : ShortTree := PF
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,T,T] t419 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t419
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T,T] t410 = true := checkShortTree_node_of h411_ok t412_ok t419_ok
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t420 : ShortTree := (PL 7 0)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F,T] t420 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t420
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [F] t402 = true := checkShortTree_node_of h403_ok t404_ok t420_ok
private def t421 : ShortTree := (PL 7 0)
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [T] t421 = true := rfl
private def t401 : ShortTree := SN none t402 t421
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2306 2 T [] t401 = true := checkShortTree_node_of rfl t402_ok t421_ok
private theorem st_2306_ok : ∃ st mv, certSigmaS10Tbl.get 2306 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2306) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t401) rfl (checkSigmaMove_freeze_of rfl rfl t401_ok)

private def st_2307 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def h424 : HereWit := (DF 7)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_2307 2 [F] h424 = true := rfl
private def h426 : HereWit := (DF 9)
private theorem h426_ok : checkHereWit certSigmaS10Tbl st_2307 2 [F,F] h426 = true := rfl
private def t427 : ShortTree := PF
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [F,F,F] t427 = true := rfl
private def h429 : HereWit := (DF 7)
private theorem h429_ok : checkHereWit certSigmaS10Tbl st_2307 2 [T,F,F] h429 = true := rfl
private def t430 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 2808 0 1 0 0 [0,1,3,2,4,7,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (HS (SW 2809 0 1 0 0 [0,1,3,2,4,7,5,6]))) PF))) PF) PF))) PF)
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [F,T,F,F] t430 = true := rfl
private def t431 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 2810 0 1 0 0 [0,1,3,2,4,7,5,6])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [T,T,F,F] t431 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [T,F,F] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t425 : ShortTree := SN (some h426) t427 t428
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [F,F] t425 = true := checkShortTree_node_of h426_ok t427_ok t428_ok
private def t432 : ShortTree := (PR 7 0)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [T,F] t432 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t432
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [F] t423 = true := checkShortTree_node_of h424_ok t425_ok t432_ok
private def t433 : ShortTree := (PR 7 0)
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [T] t433 = true := rfl
private def t422 : ShortTree := SN none t423 t433
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_2307 2 F [] t422 = true := checkShortTree_node_of rfl t423_ok t433_ok
private theorem st_2307_ok : ∃ st mv, certSigmaS10Tbl.get 2307 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2307) (mv := MF 2 F (LS (SW 2807 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t422) rfl (checkSigmaMove_freeze_of rfl rfl t422_ok)

private def st_2308 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 0)
private def h436 : HereWit := (DF 4)
private theorem h436_ok : checkHereWit certSigmaS10Tbl st_2308 1 [F] h436 = true := rfl
private def h438 : HereWit := (DF 5)
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_2308 1 [F,F] h438 = true := rfl
private def t439 : ShortTree := PF
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [F,F,F] t439 = true := rfl
private def h441 : HereWit := (DF 4)
private theorem h441_ok : checkHereWit certSigmaS10Tbl st_2308 1 [T,F,F] h441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [F,T,F,F] t442 = true := rfl
private def t443 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [T,T,F,F] t443 = true := rfl
private def t440 : ShortTree := SN (some h441) t442 t443
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [T,F,F] t440 = true := checkShortTree_node_of h441_ok t442_ok t443_ok
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [F,F] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t444 : ShortTree := (PR 4 0)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [T,F] t444 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t444
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [F] t435 = true := checkShortTree_node_of h436_ok t437_ok t444_ok
private def t445 : ShortTree := (PR 4 0)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [T] t445 = true := rfl
private def t434 : ShortTree := SN none t435 t445
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2308 1 F [] t434 = true := checkShortTree_node_of rfl t435_ok t445_ok
private theorem st_2308_ok : ∃ st mv, certSigmaS10Tbl.get 2308 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2308) (mv := MF 1 F (LS (SW 2811 1 0 0 0 [4,5,7,6,0,1,3,2])) t434) rfl (checkSigmaMove_freeze_of rfl rfl t434_ok)

private def st_2309 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 0)
private def h448 : HereWit := (DF 0)
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_2309 0 [F] h448 = true := rfl
private def h450 : HereWit := (DF 1)
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_2309 0 [F,F] h450 = true := rfl
private def t451 : ShortTree := PF
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [F,F,F] t451 = true := rfl
private def h453 : HereWit := (DF 0)
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_2309 0 [T,F,F] h453 = true := rfl
private def t454 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [F,T,F,F] t454 = true := rfl
private def t455 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2813 1 0 0 0 [1,2,0,4,3])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [T,T,F,F] t455 = true := rfl
private def t452 : ShortTree := SN (some h453) t454 t455
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [T,F,F] t452 = true := checkShortTree_node_of h453_ok t454_ok t455_ok
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [F,F] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def t456 : ShortTree := (PR 0 0)
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [T,F] t456 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t456
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [F] t447 = true := checkShortTree_node_of h448_ok t449_ok t456_ok
private def t457 : ShortTree := (PR 0 0)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [T] t457 = true := rfl
private def t446 : ShortTree := SN none t447 t457
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_2309 0 F [] t446 = true := checkShortTree_node_of rfl t447_ok t457_ok
private theorem st_2309_ok : ∃ st mv, certSigmaS10Tbl.get 2309 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2309) (mv := MF 0 F (LS (SW 2812 0 1 0 0 [0,1,2,3,4,5,6,7])) t446) rfl (checkSigmaMove_freeze_of rfl rfl t446_ok)

private def st_2310 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def h460 : HereWit := (DF 4)
private theorem h460_ok : checkHereWit certSigmaS10Tbl st_2310 1 [F] h460 = true := rfl
private def h462 : HereWit := (DF 5)
private theorem h462_ok : checkHereWit certSigmaS10Tbl st_2310 1 [F,F] h462 = true := rfl
private def t463 : ShortTree := PF
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [F,F,F] t463 = true := rfl
private def h465 : HereWit := (DF 4)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_2310 1 [T,F,F] h465 = true := rfl
private def t466 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 2815 0 0 0 0 [0,4,1,2,3]))) PF))) PF) PF))) PF)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [F,T,F,F] t466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [T,T,F,F] t467 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [T,F,F] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t461 : ShortTree := SN (some h462) t463 t464
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [F,F] t461 = true := checkShortTree_node_of h462_ok t463_ok t464_ok
private def t468 : ShortTree := (PR 4 0)
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [T,F] t468 = true := rfl
private def t459 : ShortTree := SN (some h460) t461 t468
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [F] t459 = true := checkShortTree_node_of h460_ok t461_ok t468_ok
private def t469 : ShortTree := (PR 4 0)
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [T] t469 = true := rfl
private def t458 : ShortTree := SN none t459 t469
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2310 1 F [] t458 = true := checkShortTree_node_of rfl t459_ok t469_ok
private theorem st_2310_ok : ∃ st mv, certSigmaS10Tbl.get 2310 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2310) (mv := MF 1 F (LS (SW 2814 1 0 0 0 [4,5,7,6,0,1,3,2])) t458) rfl (checkSigmaMove_freeze_of rfl rfl t458_ok)

private def st_2311 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T]] [] [T])] 1)
private def h472 : HereWit := (DF 4)
private theorem h472_ok : checkHereWit certSigmaS10Tbl st_2311 1 [F] h472 = true := rfl
private def h474 : HereWit := (DF 4)
private theorem h474_ok : checkHereWit certSigmaS10Tbl st_2311 1 [F,F] h474 = true := rfl
private def t475 : ShortTree := PF
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,F] t475 = true := rfl
private def h477 : HereWit := (DF 4)
private theorem h477_ok : checkHereWit certSigmaS10Tbl st_2311 1 [F,F,T] h477 = true := rfl
private def h479 : HereWit := (DF 4)
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_2311 1 [F,F,T,F] h479 = true := rfl
private def h481 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_2311 1 [F,F,T,F,F] h481 = true := rfl
private def t482 : ShortTree := PF
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,F,F,F] t482 = true := rfl
private def h484 : HereWit := (DF 4)
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_2311 1 [F,F,T,F,F,T] h484 = true := rfl
private def t485 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 4))) PF) PF)))
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,F,F,T,F] t485 = true := rfl
private def t486 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF)
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,F,F,T,T] t486 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t486
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,F,F,T] t483 = true := checkShortTree_node_of h484_ok t485_ok t486_ok
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,F,F] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t487 : ShortTree := (PL 4 0)
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,F,T] t487 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t487
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,F] t478 = true := checkShortTree_node_of h479_ok t480_ok t487_ok
private def t488 : ShortTree := (PL 4 0)
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T,T] t488 = true := rfl
private def t476 : ShortTree := SN (some h477) t478 t488
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F,T] t476 = true := checkShortTree_node_of h477_ok t478_ok t488_ok
private def t473 : ShortTree := SN (some h474) t475 t476
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,F] t473 = true := checkShortTree_node_of h474_ok t475_ok t476_ok
private def t489 : ShortTree := (PL 4 0)
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F,T] t489 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t489
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [F] t471 = true := checkShortTree_node_of h472_ok t473_ok t489_ok
private def t490 : ShortTree := (PL 4 0)
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [T] t490 = true := rfl
private def t470 : ShortTree := SN none t471 t490
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_2311 1 T [] t470 = true := checkShortTree_node_of rfl t471_ok t490_ok
private theorem st_2311_ok : ∃ st mv, certSigmaS10Tbl.get 2311 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2311) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t470) rfl (checkSigmaMove_freeze_of rfl rfl t470_ok)

private def st_2312 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [] [T])] 1)
private def t492 : ShortTree := (PL 4 0)
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_2312 1 T [F] t492 = true := rfl
private def h494 : HereWit := (DF 2)
private theorem h494_ok : checkHereWit certSigmaS10Tbl st_2312 1 [T] h494 = true := rfl
private def h496 : HereWit := (DF 2)
private theorem h496_ok : checkHereWit certSigmaS10Tbl st_2312 1 [T,F] h496 = true := rfl
private def t497 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)))
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_2312 1 T [T,F,F] t497 = true := rfl
private def t498 : ShortTree := (PL 2 1)
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_2312 1 T [T,F,T] t498 = true := rfl
private def t495 : ShortTree := SN (some h496) t497 t498
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_2312 1 T [T,F] t495 = true := checkShortTree_node_of h496_ok t497_ok t498_ok
private def t499 : ShortTree := (PL 2 1)
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_2312 1 T [T,T] t499 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t499
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_2312 1 T [T] t493 = true := checkShortTree_node_of h494_ok t495_ok t499_ok
private def t491 : ShortTree := SN none t492 t493
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_2312 1 T [] t491 = true := checkShortTree_node_of rfl t492_ok t493_ok
private theorem st_2312_ok : ∃ st mv, certSigmaS10Tbl.get 2312 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2312) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t491) rfl (checkSigmaMove_freeze_of rfl rfl t491_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 2313 sl16 = true := rfl

private def st_2314 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [] [T])] 1)
private def h502 : HereWit := (DF 4)
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_2314 1 [F] h502 = true := rfl
private def h504 : HereWit := (DF 4)
private theorem h504_ok : checkHereWit certSigmaS10Tbl st_2314 1 [F,F] h504 = true := rfl
private def t505 : ShortTree := PF
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [F,F,F] t505 = true := rfl
private def h507 : HereWit := (DF 4)
private theorem h507_ok : checkHereWit certSigmaS10Tbl st_2314 1 [F,F,T] h507 = true := rfl
private def t508 : ShortTree := (PL 4 0)
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [F,F,T,F] t508 = true := rfl
private def t509 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [F,F,T,T] t509 = true := rfl
private def t506 : ShortTree := SN (some h507) t508 t509
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [F,F,T] t506 = true := checkShortTree_node_of h507_ok t508_ok t509_ok
private def t503 : ShortTree := SN (some h504) t505 t506
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [F,F] t503 = true := checkShortTree_node_of h504_ok t505_ok t506_ok
private def t510 : ShortTree := (PL 4 0)
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [F,T] t510 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t510
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [F] t501 = true := checkShortTree_node_of h502_ok t503_ok t510_ok
private def t511 : ShortTree := (PL 4 0)
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [T] t511 = true := rfl
private def t500 : ShortTree := SN none t501 t511
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_2314 1 T [] t500 = true := checkShortTree_node_of rfl t501_ok t511_ok
private theorem st_2314_ok : ∃ st mv, certSigmaS10Tbl.get 2314 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2314) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t500) rfl (checkSigmaMove_freeze_of rfl rfl t500_ok)

private def st_2315 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def t512 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2817 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0))
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_2315 1 F [] t512 = true := rfl
private theorem st_2315_ok : ∃ st mv, certSigmaS10Tbl.get 2315 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2315) (mv := MF 1 F (LS (SW 2816 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t512) rfl (checkSigmaMove_freeze_of rfl rfl t512_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LS (SW 2818 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 2316 sl17 = true := rfl

private def st_2317 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 1)
private def h515 : HereWit := (DF 4)
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_2317 1 [F] h515 = true := rfl
private def h517 : HereWit := (DF 4)
private theorem h517_ok : checkHereWit certSigmaS10Tbl st_2317 1 [F,F] h517 = true := rfl
private def t518 : ShortTree := PF
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [F,F,F] t518 = true := rfl
private def h520 : HereWit := (DF 4)
private theorem h520_ok : checkHereWit certSigmaS10Tbl st_2317 1 [T,F,F] h520 = true := rfl
private def h522 : HereWit := (DF 2)
private theorem h522_ok : checkHereWit certSigmaS10Tbl st_2317 1 [F,T,F,F] h522 = true := rfl
private def h524 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h524_ok : checkHereWit certSigmaS10Tbl st_2317 1 [F,F,T,F,F] h524 = true := rfl
private def t525 : ShortTree := PF
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [F,F,F,T,F,F] t525 = true := rfl
private def t526 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [T,F,F,T,F,F] t526 = true := rfl
private def t523 : ShortTree := SN (some h524) t525 t526
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [F,F,T,F,F] t523 = true := checkShortTree_node_of h524_ok t525_ok t526_ok
private def t527 : ShortTree := PF
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [T,F,T,F,F] t527 = true := rfl
private def t521 : ShortTree := SN (some h522) t523 t527
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [F,T,F,F] t521 = true := checkShortTree_node_of h522_ok t523_ok t527_ok
private def t528 : ShortTree := (PR 4 0)
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [T,T,F,F] t528 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t528
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [T,F,F] t519 = true := checkShortTree_node_of h520_ok t521_ok t528_ok
private def t516 : ShortTree := SN (some h517) t518 t519
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [F,F] t516 = true := checkShortTree_node_of h517_ok t518_ok t519_ok
private def t529 : ShortTree := (PR 4 0)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [T,F] t529 = true := rfl
private def t514 : ShortTree := SN (some h515) t516 t529
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [F] t514 = true := checkShortTree_node_of h515_ok t516_ok t529_ok
private def t530 : ShortTree := (PR 4 0)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [T] t530 = true := rfl
private def t513 : ShortTree := SN none t514 t530
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_2317 1 F [] t513 = true := checkShortTree_node_of rfl t514_ok t530_ok
private theorem st_2317_ok : ∃ st mv, certSigmaS10Tbl.get 2317 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2317) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def st_2318 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def h533 : HereWit := (DF 4)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_2318 1 [F] h533 = true := rfl
private def h535 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_2318 1 [F,F] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [F,F,F] t536 = true := rfl
private def h538 : HereWit := (DF 4)
private theorem h538_ok : checkHereWit certSigmaS10Tbl st_2318 1 [T,F,F] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [F,T,F,F] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [T,T,F,F] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [T,F,F] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [F,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PR 4 0)
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [T,F] t541 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t541
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [F] t532 = true := checkShortTree_node_of h533_ok t534_ok t541_ok
private def t542 : ShortTree := (PR 4 0)
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [T] t542 = true := rfl
private def t531 : ShortTree := SN none t532 t542
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_2318 1 F [] t531 = true := checkShortTree_node_of rfl t532_ok t542_ok
private theorem st_2318_ok : ∃ st mv, certSigmaS10Tbl.get 2318 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2318) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t531) rfl (checkSigmaMove_freeze_of rfl rfl t531_ok)

private def st_2319 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h545 : HereWit := (DF 4)
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_2319 1 [F] h545 = true := rfl
private def h547 : HereWit := (DF 4)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_2319 1 [F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [F,F,F] t548 = true := rfl
private def h550 : HereWit := (DF 4)
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_2319 1 [T,F,F] h550 = true := rfl
private def t551 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [F,T,F,F] t551 = true := rfl
private def t552 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 2820 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2821 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [T,T,F,F] t552 = true := rfl
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [T,F,F] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t553 : ShortTree := (PR 4 0)
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [T,F] t553 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t553
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [F] t544 = true := checkShortTree_node_of h545_ok t546_ok t553_ok
private def t554 : ShortTree := (PR 4 0)
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [T] t554 = true := rfl
private def t543 : ShortTree := SN none t544 t554
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_2319 1 F [] t543 = true := checkShortTree_node_of rfl t544_ok t554_ok
private theorem st_2319_ok : ∃ st mv, certSigmaS10Tbl.get 2319 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2319) (mv := MF 1 F (LS (SW 2819 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def st_2320 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def h557 : HereWit := (DF 0)
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_2320 0 [F] h557 = true := rfl
private def h559 : HereWit := (DF 0)
private theorem h559_ok : checkHereWit certSigmaS10Tbl st_2320 0 [F,F] h559 = true := rfl
private def t560 : ShortTree := PF
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [F,F,F] t560 = true := rfl
private def h562 : HereWit := (DF 0)
private theorem h562_ok : checkHereWit certSigmaS10Tbl st_2320 0 [T,F,F] h562 = true := rfl
private def t563 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [F,T,F,F] t563 = true := rfl
private def t564 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2823 1 0 0 0 [0,1,2,3,4]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [T,T,F,F] t564 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t564
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [T,F,F] t561 = true := checkShortTree_node_of h562_ok t563_ok t564_ok
private def t558 : ShortTree := SN (some h559) t560 t561
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [F,F] t558 = true := checkShortTree_node_of h559_ok t560_ok t561_ok
private def t565 : ShortTree := (PR 0 0)
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [T,F] t565 = true := rfl
private def t556 : ShortTree := SN (some h557) t558 t565
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [F] t556 = true := checkShortTree_node_of h557_ok t558_ok t565_ok
private def t566 : ShortTree := (PR 0 0)
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [T] t566 = true := rfl
private def t555 : ShortTree := SN none t556 t566
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_2320 0 F [] t555 = true := checkShortTree_node_of rfl t556_ok t566_ok
private theorem st_2320_ok : ∃ st mv, certSigmaS10Tbl.get 2320 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2320) (mv := MF 0 F (LS (SW 2822 0 1 0 0 [0,1,2,3,4,5,6,7])) t555) rfl (checkSigmaMove_freeze_of rfl rfl t555_ok)

private def st_2321 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T]] [] [T])] 1)
private def lst_2321 : SState := ⟨st_2321.frags, setBit4 st_2321.lmask 2⟩
private def d567_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2321 A0 0 F 5 d567_tl = true := rfl
private def d568_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2321 (A0.setP 0 4) 0 T 5 d568_tl = true := rfl
private def d569 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d569_ok : checkDesubTree certSigmaS10Tbl lst_2321 ((A0.setP 0 4).setS 0 4) d569 = true := rfl
private def d568_l4 : List DesubTree := d569 :: d568_tl
private theorem d568_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2321 (A0.setP 0 4) 0 T 4 d568_l4 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d570 : DesubTree := (DL 0)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl lst_2321 ((A0.setP 0 4).setS 0 3) d570 = true := rfl
private def d568_l3 : List DesubTree := d570 :: d568_l4
private theorem d568_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2321 (A0.setP 0 4) 0 T 3 d568_l3 = true := checkDesubChildren_cons_of d570_ok d568_l4_ok
private def d571 : DesubTree := (DL 0)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl lst_2321 ((A0.setP 0 4).setS 0 2) d571 = true := rfl
private def d568_l2 : List DesubTree := d571 :: d568_l3
private theorem d568_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2321 (A0.setP 0 4) 0 T 2 d568_l2 = true := checkDesubChildren_cons_of d571_ok d568_l3_ok
private def d572 : DesubTree := (DL 0)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl lst_2321 ((A0.setP 0 4).setS 0 1) d572 = true := rfl
private def d568_l1 : List DesubTree := d572 :: d568_l2
private theorem d568_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2321 (A0.setP 0 4) 0 T 1 d568_l1 = true := checkDesubChildren_cons_of d572_ok d568_l2_ok
private def d573 : DesubTree := (DG 1 0)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl lst_2321 ((A0.setP 0 4).setS 0 0) d573 = true := rfl
private def d568_l0 : List DesubTree := d573 :: d568_l1
private theorem d568_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2321 (A0.setP 0 4) 0 T 0 d568_l0 = true := checkDesubChildren_cons_of d573_ok d568_l1_ok
private def d568 : DesubTree := BS 0 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS10Tbl lst_2321 (A0.setP 0 4) d568 = true := checkDesubTree_branchS_of rfl d568_l0_ok
private def d567_l4 : List DesubTree := d568 :: d567_tl
private theorem d567_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2321 A0 0 F 4 d567_l4 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d574 : DesubTree := (DR 0)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl lst_2321 (A0.setP 0 3) d574 = true := rfl
private def d567_l3 : List DesubTree := d574 :: d567_l4
private theorem d567_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2321 A0 0 F 3 d567_l3 = true := checkDesubChildren_cons_of d574_ok d567_l4_ok
private def d575 : DesubTree := (BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d575_ok : checkDesubTree certSigmaS10Tbl lst_2321 (A0.setP 0 2) d575 = true := rfl
private def d567_l2 : List DesubTree := d575 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2321 A0 0 F 2 d567_l2 = true := checkDesubChildren_cons_of d575_ok d567_l3_ok
private def d576 : DesubTree := (DR 0)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl lst_2321 (A0.setP 0 1) d576 = true := rfl
private def d567_l1 : List DesubTree := d576 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2321 A0 0 F 1 d567_l1 = true := checkDesubChildren_cons_of d576_ok d567_l2_ok
private def d577 : DesubTree := (DR 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl lst_2321 (A0.setP 0 0) d577 = true := rfl
private def d567_l0 : List DesubTree := d577 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2321 A0 0 F 0 d567_l0 = true := checkDesubChildren_cons_of d577_ok d567_l1_ok
private def d567 : DesubTree := BP 0 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS10Tbl lst_2321 A0 d567 = true := checkDesubTree_branchP_of rfl d567_l0_ok
private def h580 : HereWit := (HS (SW 3871 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h580_ok : checkHereWit certSigmaS10Tbl st_2321 2 [F] h580 = true := rfl
private def h582 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h582_ok : checkHereWit certSigmaS10Tbl st_2321 2 [F,F] h582 = true := rfl
private def t583 : ShortTree := PF
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,F,F] t583 = true := rfl
private def h585 : HereWit := (DF 7)
private theorem h585_ok : checkHereWit certSigmaS10Tbl st_2321 2 [T,F,F] h585 = true := rfl
private def t586 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,T,F,F] t586 = true := rfl
private def h588 : HereWit := (DF 3)
private theorem h588_ok : checkHereWit certSigmaS10Tbl st_2321 2 [T,T,F,F] h588 = true := rfl
private def h590 : HereWit := (DF 9)
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_2321 2 [F,T,T,F,F] h590 = true := rfl
private def t591 : ShortTree := (PR 7 0)
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,F,T,T,F,F] t591 = true := rfl
private def h593 : HereWit := (DF 3)
private theorem h593_ok : checkHereWit certSigmaS10Tbl st_2321 2 [T,F,T,T,F,F] h593 = true := rfl
private def h595 : HereWit := (DF 3)
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_2321 2 [F,T,F,T,T,F,F] h595 = true := rfl
private def h597 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h597_ok : checkHereWit certSigmaS10Tbl st_2321 2 [F,F,T,F,T,T,F,F] h597 = true := rfl
private def t598 : ShortTree := PF
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,F,F,T,F,T,T,F,F] t598 = true := rfl
private def t599 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 9))) PF) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 3))) PF))
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,F,F,T,F,T,T,F,F] t599 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t599
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,F,T,F,T,T,F,F] t596 = true := checkShortTree_node_of h597_ok t598_ok t599_ok
private def t600 : ShortTree := PF
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,F,T,F,T,T,F,F] t600 = true := rfl
private def t594 : ShortTree := SN (some h595) t596 t600
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,T,F,T,T,F,F] t594 = true := checkShortTree_node_of h595_ok t596_ok t600_ok
private def t601 : ShortTree := PF
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,T,F,T,T,F,F] t601 = true := rfl
private def t592 : ShortTree := SN (some h593) t594 t601
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,F,T,T,F,F] t592 = true := checkShortTree_node_of h593_ok t594_ok t601_ok
private def t589 : ShortTree := SN (some h590) t591 t592
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,T,T,F,F] t589 = true := checkShortTree_node_of h590_ok t591_ok t592_ok
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,T,T,F,F] t602 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t602
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,T,F,F] t587 = true := checkShortTree_node_of h588_ok t589_ok t602_ok
private def t584 : ShortTree := SN (some h585) t586 t587
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,F,F] t584 = true := checkShortTree_node_of h585_ok t586_ok t587_ok
private def t581 : ShortTree := SN (some h582) t583 t584
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,F] t581 = true := checkShortTree_node_of h582_ok t583_ok t584_ok
private def h604 : HereWit := (DF 3)
private theorem h604_ok : checkHereWit certSigmaS10Tbl st_2321 2 [T,F] h604 = true := rfl
private def h606 : HereWit := (DF 3)
private theorem h606_ok : checkHereWit certSigmaS10Tbl st_2321 2 [F,T,F] h606 = true := rfl
private def t607 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 9)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF)))
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,F,T,F] t607 = true := rfl
private def t608 : ShortTree := PF
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,F,T,F] t608 = true := rfl
private def t605 : ShortTree := SN (some h606) t607 t608
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F,T,F] t605 = true := checkShortTree_node_of h606_ok t607_ok t608_ok
private def t609 : ShortTree := (PR 3 2)
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,T,F] t609 = true := rfl
private def t603 : ShortTree := SN (some h604) t605 t609
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T,F] t603 = true := checkShortTree_node_of h604_ok t605_ok t609_ok
private def t579 : ShortTree := SN (some h580) t581 t603
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [F] t579 = true := checkShortTree_node_of h580_ok t581_ok t603_ok
private def t610 : ShortTree := (PR 7 0)
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [T] t610 = true := rfl
private def t578 : ShortTree := SN none t579 t610
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2321 2 F [] t578 = true := checkShortTree_node_of rfl t579_ok t610_ok
private theorem st_2321_ok : ∃ st mv, certSigmaS10Tbl.get 2321 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2321) (mv := MF 2 F (LD d567) t578) rfl (checkSigmaMove_freeze_of rfl d567_ok t578_ok)

private def st_2322 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T]] [] [T])] 1)
private def h613 : HereWit := (DF 7)
private theorem h613_ok : checkHereWit certSigmaS10Tbl st_2322 2 [F] h613 = true := rfl
private def h615 : HereWit := (DF 7)
private theorem h615_ok : checkHereWit certSigmaS10Tbl st_2322 2 [F,F] h615 = true := rfl
private def t616 : ShortTree := PF
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_2322 2 T [F,F,F] t616 = true := rfl
private def t617 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2322 2 T [F,F,T] t617 = true := rfl
private def t614 : ShortTree := SN (some h615) t616 t617
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_2322 2 T [F,F] t614 = true := checkShortTree_node_of h615_ok t616_ok t617_ok
private def t618 : ShortTree := (PL 7 0)
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_2322 2 T [F,T] t618 = true := rfl
private def t612 : ShortTree := SN (some h613) t614 t618
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_2322 2 T [F] t612 = true := checkShortTree_node_of h613_ok t614_ok t618_ok
private def t619 : ShortTree := (PL 7 0)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2322 2 T [T] t619 = true := rfl
private def t611 : ShortTree := SN none t612 t619
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_2322 2 T [] t611 = true := checkShortTree_node_of rfl t612_ok t619_ok
private theorem st_2322_ok : ∃ st mv, certSigmaS10Tbl.get 2322 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2322) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t611) rfl (checkSigmaMove_freeze_of rfl rfl t611_ok)

private def st_2323 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 1)
private def t620 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2825 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_2323 1 F [] t620 = true := rfl
private theorem st_2323_ok : ∃ st mv, certSigmaS10Tbl.get 2323 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2323) (mv := MF 1 F (LS (SW 2824 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t620) rfl (checkSigmaMove_freeze_of rfl rfl t620_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LS (SW 2826 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 2324 sl18 = true := rfl

private def st_2325 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h623 : HereWit := (DF 7)
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_2325 2 [F] h623 = true := rfl
private def h625 : HereWit := (DF 7)
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_2325 2 [F,F] h625 = true := rfl
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [F,F,F] t626 = true := rfl
private def h628 : HereWit := (DF 7)
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_2325 2 [T,F,F] h628 = true := rfl
private def t629 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [F,T,F,F] t629 = true := rfl
private def t630 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2828 0 1 0 0 [0,3,1,2,7,4,5,6]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 3)) (SN (some (HS (SW 2829 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [T,T,F,F] t630 = true := rfl
private def t627 : ShortTree := SN (some h628) t629 t630
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [T,F,F] t627 = true := checkShortTree_node_of h628_ok t629_ok t630_ok
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [F,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t631 : ShortTree := (PR 7 0)
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [T,F] t631 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t631
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [F] t622 = true := checkShortTree_node_of h623_ok t624_ok t631_ok
private def t632 : ShortTree := (PR 7 0)
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [T] t632 = true := rfl
private def t621 : ShortTree := SN none t622 t632
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_2325 2 F [] t621 = true := checkShortTree_node_of rfl t622_ok t632_ok
private theorem st_2325_ok : ∃ st mv, certSigmaS10Tbl.get 2325 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2325) (mv := MF 2 F (LS (SW 2827 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t621) rfl (checkSigmaMove_freeze_of rfl rfl t621_ok)

private def st_2326 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [] [T])] 1)
private def t633 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_2326 1 T [] t633 = true := rfl
private theorem st_2326_ok : ∃ st mv, certSigmaS10Tbl.get 2326 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2326) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t633) rfl (checkSigmaMove_freeze_of rfl rfl t633_ok)

private def st_2327 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t635 : ShortTree := (PL 7 0)
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [F] t635 = true := rfl
private def h637 : HereWit := (DF 3)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_2327 2 [T] h637 = true := rfl
private def h639 : HereWit := (DF 3)
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_2327 2 [T,F] h639 = true := rfl
private def h641 : HereWit := (DF 7)
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_2327 2 [T,F,F] h641 = true := rfl
private def t642 : ShortTree := PF
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,F,F] t642 = true := rfl
private def h644 : HereWit := (DF 7)
private theorem h644_ok : checkHereWit certSigmaS10Tbl st_2327 2 [T,F,F,T] h644 = true := rfl
private def h646 : HereWit := (DF 7)
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_2327 2 [T,F,F,T,F] h646 = true := rfl
private def t647 : ShortTree := (PL 7 0)
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,F,T,F,F] t647 = true := rfl
private def t648 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF))
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,F,T,F,T] t648 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t648
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,F,T,F] t645 = true := checkShortTree_node_of h646_ok t647_ok t648_ok
private def t649 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,F,T,T] t649 = true := rfl
private def t643 : ShortTree := SN (some h644) t645 t649
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,F,T] t643 = true := checkShortTree_node_of h644_ok t645_ok t649_ok
private def t640 : ShortTree := SN (some h641) t642 t643
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,F] t640 = true := checkShortTree_node_of h641_ok t642_ok t643_ok
private def t650 : ShortTree := (PL 3 1)
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F,T] t650 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t650
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,F] t638 = true := checkShortTree_node_of h639_ok t640_ok t650_ok
private def t651 : ShortTree := (PL 3 1)
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T,T] t651 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t651
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [T] t636 = true := checkShortTree_node_of h637_ok t638_ok t651_ok
private def t634 : ShortTree := SN none t635 t636
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_2327 2 T [] t634 = true := checkShortTree_node_of rfl t635_ok t636_ok
private theorem st_2327_ok : ∃ st mv, certSigmaS10Tbl.get 2327 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2327) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t634) rfl (checkSigmaMove_freeze_of rfl rfl t634_ok)

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 2328 sl19 = true := rfl

private def st_2329 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 1)
private def h654 : HereWit := (DF 7)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_2329 2 [F] h654 = true := rfl
private def h656 : HereWit := (DF 7)
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_2329 2 [F,F] h656 = true := rfl
private def t657 : ShortTree := PF
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,F] t657 = true := rfl
private def h659 : HereWit := (DF 7)
private theorem h659_ok : checkHereWit certSigmaS10Tbl st_2329 2 [F,F,T] h659 = true := rfl
private def h661 : HereWit := (DF 7)
private theorem h661_ok : checkHereWit certSigmaS10Tbl st_2329 2 [F,F,T,F] h661 = true := rfl
private def t662 : ShortTree := (PL 7 0)
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,T,F,F] t662 = true := rfl
private def h664 : HereWit := (DF 7)
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_2329 2 [F,F,T,F,T] h664 = true := rfl
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,T,F,T,F] t665 = true := rfl
private def t666 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,T,F,T,T] t666 = true := rfl
private def t663 : ShortTree := SN (some h664) t665 t666
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,T,F,T] t663 = true := checkShortTree_node_of h664_ok t665_ok t666_ok
private def t660 : ShortTree := SN (some h661) t662 t663
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,T,F] t660 = true := checkShortTree_node_of h661_ok t662_ok t663_ok
private def t667 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,T,T] t667 = true := rfl
private def t658 : ShortTree := SN (some h659) t660 t667
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F,T] t658 = true := checkShortTree_node_of h659_ok t660_ok t667_ok
private def t655 : ShortTree := SN (some h656) t657 t658
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,F] t655 = true := checkShortTree_node_of h656_ok t657_ok t658_ok
private def t668 : ShortTree := (PL 7 0)
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F,T] t668 = true := rfl
private def t653 : ShortTree := SN (some h654) t655 t668
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [F] t653 = true := checkShortTree_node_of h654_ok t655_ok t668_ok
private def t669 : ShortTree := (PL 7 0)
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [T] t669 = true := rfl
private def t652 : ShortTree := SN none t653 t669
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2329 2 T [] t652 = true := checkShortTree_node_of rfl t653_ok t669_ok
private theorem st_2329_ok : ∃ st mv, certSigmaS10Tbl.get 2329 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2329) (mv := MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t652) rfl (checkSigmaMove_freeze_of rfl rfl t652_ok)

private def st_2330 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def h672 : HereWit := (DF 7)
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_2330 2 [F] h672 = true := rfl
private def h674 : HereWit := (DF 7)
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_2330 2 [F,F] h674 = true := rfl
private def t675 : ShortTree := PF
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [F,F,F] t675 = true := rfl
private def h677 : HereWit := (DF 7)
private theorem h677_ok : checkHereWit certSigmaS10Tbl st_2330 2 [T,F,F] h677 = true := rfl
private def t678 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 2831 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF))) PF) PF))) PF)
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [F,T,F,F] t678 = true := rfl
private def t679 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2832 0 1 0 0 [0,3,1,2,7,4,5,6]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [T,T,F,F] t679 = true := rfl
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [T,F,F] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [F,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t680 : ShortTree := (PR 7 0)
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [T,F] t680 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t680
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [F] t671 = true := checkShortTree_node_of h672_ok t673_ok t680_ok
private def t681 : ShortTree := (PR 7 0)
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [T] t681 = true := rfl
private def t670 : ShortTree := SN none t671 t681
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2330 2 F [] t670 = true := checkShortTree_node_of rfl t671_ok t681_ok
private theorem st_2330_ok : ∃ st mv, certSigmaS10Tbl.get 2330 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2330) (mv := MF 2 F (LS (SW 2830 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t670) rfl (checkSigmaMove_freeze_of rfl rfl t670_ok)

private def st_2331 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def t682 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2331 1 T [] t682 = true := rfl
private theorem st_2331_ok : ∃ st mv, certSigmaS10Tbl.get 2331 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2331) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t682) rfl (checkSigmaMove_freeze_of rfl rfl t682_ok)

private def st_2332 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T]] [] [T])] 1)
private def h685 : HereWit := (DF 4)
private theorem h685_ok : checkHereWit certSigmaS10Tbl st_2332 1 [F] h685 = true := rfl
private def t686 : ShortTree := (PR 4 0)
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_2332 1 F [F,F] t686 = true := rfl
private def h688 : HereWit := (DF 2)
private theorem h688_ok : checkHereWit certSigmaS10Tbl st_2332 1 [T,F] h688 = true := rfl
private def t689 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_2332 1 F [F,T,F] t689 = true := rfl
private def t690 : ShortTree := (PR 2 2)
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2332 1 F [T,T,F] t690 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t690
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2332 1 F [T,F] t687 = true := checkShortTree_node_of h688_ok t689_ok t690_ok
private def t684 : ShortTree := SN (some h685) t686 t687
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2332 1 F [F] t684 = true := checkShortTree_node_of h685_ok t686_ok t687_ok
private def t691 : ShortTree := (PR 4 0)
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2332 1 F [T] t691 = true := rfl
private def t683 : ShortTree := SN none t684 t691
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_2332 1 F [] t683 = true := checkShortTree_node_of rfl t684_ok t691_ok
private theorem st_2332_ok : ∃ st mv, certSigmaS10Tbl.get 2332 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2332) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t683) rfl (checkSigmaMove_freeze_of rfl rfl t683_ok)

private def st_2333 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def h694 : HereWit := (DF 4)
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_2333 1 [F] h694 = true := rfl
private def t695 : ShortTree := (PR 4 0)
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2333 1 F [F,F] t695 = true := rfl
private def h697 : HereWit := (DF 2)
private theorem h697_ok : checkHereWit certSigmaS10Tbl st_2333 1 [T,F] h697 = true := rfl
private def t698 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2333 1 F [F,T,F] t698 = true := rfl
private def t699 : ShortTree := (PR 2 2)
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_2333 1 F [T,T,F] t699 = true := rfl
private def t696 : ShortTree := SN (some h697) t698 t699
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_2333 1 F [T,F] t696 = true := checkShortTree_node_of h697_ok t698_ok t699_ok
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2333 1 F [F] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t700 : ShortTree := (PR 4 0)
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2333 1 F [T] t700 = true := rfl
private def t692 : ShortTree := SN none t693 t700
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_2333 1 F [] t692 = true := checkShortTree_node_of rfl t693_ok t700_ok
private theorem st_2333_ok : ∃ st mv, certSigmaS10Tbl.get 2333 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2333) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t692) rfl (checkSigmaMove_freeze_of rfl rfl t692_ok)

private def st_2334 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 1)
private def h703 : HereWit := (DF 4)
private theorem h703_ok : checkHereWit certSigmaS10Tbl st_2334 1 [F] h703 = true := rfl
private def t704 : ShortTree := (PR 4 0)
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_2334 1 F [F,F] t704 = true := rfl
private def h706 : HereWit := (DF 2)
private theorem h706_ok : checkHereWit certSigmaS10Tbl st_2334 1 [T,F] h706 = true := rfl
private def t707 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_2334 1 F [F,T,F] t707 = true := rfl
private def t708 : ShortTree := (PR 2 2)
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_2334 1 F [T,T,F] t708 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t708
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2334 1 F [T,F] t705 = true := checkShortTree_node_of h706_ok t707_ok t708_ok
private def t702 : ShortTree := SN (some h703) t704 t705
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_2334 1 F [F] t702 = true := checkShortTree_node_of h703_ok t704_ok t705_ok
private def t709 : ShortTree := (PR 4 0)
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_2334 1 F [T] t709 = true := rfl
private def t701 : ShortTree := SN none t702 t709
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2334 1 F [] t701 = true := checkShortTree_node_of rfl t702_ok t709_ok
private theorem st_2334_ok : ∃ st mv, certSigmaS10Tbl.get 2334 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2334) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t701) rfl (checkSigmaMove_freeze_of rfl rfl t701_ok)

private def st_2335 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def h712 : HereWit := (DF 4)
private theorem h712_ok : checkHereWit certSigmaS10Tbl st_2335 1 [F] h712 = true := rfl
private def t713 : ShortTree := (PR 4 0)
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [F,F] t713 = true := rfl
private def h715 : HereWit := (DF 2)
private theorem h715_ok : checkHereWit certSigmaS10Tbl st_2335 1 [T,F] h715 = true := rfl
private def h717 : HereWit := (DF 2)
private theorem h717_ok : checkHereWit certSigmaS10Tbl st_2335 1 [F,T,F] h717 = true := rfl
private def h719 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_2335 1 [F,F,T,F] h719 = true := rfl
private def t720 : ShortTree := PF
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [F,F,F,T,F] t720 = true := rfl
private def h722 : HereWit := (DF 4)
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_2335 1 [T,F,F,T,F] h722 = true := rfl
private def t723 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [F,T,F,F,T,F] t723 = true := rfl
private def t724 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF)
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [T,T,F,F,T,F] t724 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t724
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [T,F,F,T,F] t721 = true := checkShortTree_node_of h722_ok t723_ok t724_ok
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [F,F,T,F] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t725 : ShortTree := PF
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [T,F,T,F] t725 = true := rfl
private def t716 : ShortTree := SN (some h717) t718 t725
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [F,T,F] t716 = true := checkShortTree_node_of h717_ok t718_ok t725_ok
private def t726 : ShortTree := (PR 2 2)
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [T,T,F] t726 = true := rfl
private def t714 : ShortTree := SN (some h715) t716 t726
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [T,F] t714 = true := checkShortTree_node_of h715_ok t716_ok t726_ok
private def t711 : ShortTree := SN (some h712) t713 t714
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [F] t711 = true := checkShortTree_node_of h712_ok t713_ok t714_ok
private def t727 : ShortTree := (PR 4 0)
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [T] t727 = true := rfl
private def t710 : ShortTree := SN none t711 t727
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_2335 1 F [] t710 = true := checkShortTree_node_of rfl t711_ok t727_ok
private theorem st_2335_ok : ∃ st mv, certSigmaS10Tbl.get 2335 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2335) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t710) rfl (checkSigmaMove_freeze_of rfl rfl t710_ok)

private def st_2336 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h730 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h730_ok : checkHereWit certSigmaS10Tbl st_2336 1 [F] h730 = true := rfl
private def t731 : ShortTree := (PR 4 0)
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [F,F] t731 = true := rfl
private def h733 : HereWit := (DF 2)
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_2336 1 [T,F] h733 = true := rfl
private def h735 : HereWit := (DF 2)
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_2336 1 [F,T,F] h735 = true := rfl
private def h737 : HereWit := (DF 4)
private theorem h737_ok : checkHereWit certSigmaS10Tbl st_2336 1 [F,F,T,F] h737 = true := rfl
private def t738 : ShortTree := PF
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [F,F,F,T,F] t738 = true := rfl
private def h740 : HereWit := (DF 4)
private theorem h740_ok : checkHereWit certSigmaS10Tbl st_2336 1 [T,F,F,T,F] h740 = true := rfl
private def t741 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [F,T,F,F,T,F] t741 = true := rfl
private def t742 : ShortTree := (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF)
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [T,T,F,F,T,F] t742 = true := rfl
private def t739 : ShortTree := SN (some h740) t741 t742
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [T,F,F,T,F] t739 = true := checkShortTree_node_of h740_ok t741_ok t742_ok
private def t736 : ShortTree := SN (some h737) t738 t739
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [F,F,T,F] t736 = true := checkShortTree_node_of h737_ok t738_ok t739_ok
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [T,F,T,F] t743 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t743
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [F,T,F] t734 = true := checkShortTree_node_of h735_ok t736_ok t743_ok
private def t744 : ShortTree := (PR 2 2)
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [T,T,F] t744 = true := rfl
private def t732 : ShortTree := SN (some h733) t734 t744
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [T,F] t732 = true := checkShortTree_node_of h733_ok t734_ok t744_ok
private def t729 : ShortTree := SN (some h730) t731 t732
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [F] t729 = true := checkShortTree_node_of h730_ok t731_ok t732_ok
private def t745 : ShortTree := (PR 4 0)
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [T] t745 = true := rfl
private def t728 : ShortTree := SN none t729 t745
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2336 1 F [] t728 = true := checkShortTree_node_of rfl t729_ok t745_ok
private theorem st_2336_ok : ∃ st mv, certSigmaS10Tbl.get 2336 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2336) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t728) rfl (checkSigmaMove_freeze_of rfl rfl t728_ok)

private def st_2337 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [T])] 1)
private def t746 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_2337 1 T [] t746 = true := rfl
private theorem st_2337_ok : ∃ st mv, certSigmaS10Tbl.get 2337 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2337) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t746) rfl (checkSigmaMove_freeze_of rfl rfl t746_ok)

private def st_2338 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t747 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2825 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2338 1 F [] t747 = true := rfl
private theorem st_2338_ok : ∃ st mv, certSigmaS10Tbl.get 2338 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2338) (mv := MF 1 F (LS (SW 2833 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t747) rfl (checkSigmaMove_freeze_of rfl rfl t747_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (PL 2 1) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 2339 sl20 = true := rfl

private def st_2340 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 1)
private def h750 : HereWit := (HS (SW 3682 0 0 0 0 [0,1,4,2,3]))
private theorem h750_ok : checkHereWit certSigmaS10Tbl st_2340 1 [F] h750 = true := rfl
private def h752 : HereWit := (DF 4)
private theorem h752_ok : checkHereWit certSigmaS10Tbl st_2340 1 [F,F] h752 = true := rfl
private def t753 : ShortTree := PF
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [F,F,F] t753 = true := rfl
private def h755 : HereWit := (DF 6)
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_2340 1 [F,F,T] h755 = true := rfl
private def t756 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [F,F,T,F] t756 = true := rfl
private def t757 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 6 1))) PF) PF)) PF) PF)
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [F,F,T,T] t757 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t757
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [F,F,T] t754 = true := checkShortTree_node_of h755_ok t756_ok t757_ok
private def t751 : ShortTree := SN (some h752) t753 t754
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [F,F] t751 = true := checkShortTree_node_of h752_ok t753_ok t754_ok
private def t758 : ShortTree := (PL 4 0)
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [F,T] t758 = true := rfl
private def t749 : ShortTree := SN (some h750) t751 t758
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [F] t749 = true := checkShortTree_node_of h750_ok t751_ok t758_ok
private def t759 : ShortTree := (PL 4 0)
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [T] t759 = true := rfl
private def t748 : ShortTree := SN none t749 t759
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2340 1 T [] t748 = true := checkShortTree_node_of rfl t749_ok t759_ok
private theorem st_2340_ok : ∃ st mv, certSigmaS10Tbl.get 2340 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2340) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t748) rfl (checkSigmaMove_freeze_of rfl rfl t748_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 T (LD (BS 0 [(DL 2),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 0) (PL 1 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 2341 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 4 1)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 2343 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 4)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 2 0) (PL 0 0))) PF) PF)))),
  (MF 0 T (LD (BS 0 [(DL 2),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) (PL 0 0) (PL 2 0)) (PL 2 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 2344 sl23 = true := rfl

private def st_2346 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 1)
private def h762 : HereWit := (HS (SW 3682 0 0 0 0 [0,1,4,2,3]))
private theorem h762_ok : checkHereWit certSigmaS10Tbl st_2346 1 [F] h762 = true := rfl
private def h764 : HereWit := (DF 4)
private theorem h764_ok : checkHereWit certSigmaS10Tbl st_2346 1 [F,F] h764 = true := rfl
private def t765 : ShortTree := PF
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [F,F,F] t765 = true := rfl
private def h767 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)]))
private theorem h767_ok : checkHereWit certSigmaS10Tbl st_2346 1 [F,F,T] h767 = true := rfl
private def t768 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [F,F,T,F] t768 = true := rfl
private def t769 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [F,F,T,T] t769 = true := rfl
private def t766 : ShortTree := SN (some h767) t768 t769
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [F,F,T] t766 = true := checkShortTree_node_of h767_ok t768_ok t769_ok
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [F,F] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def t770 : ShortTree := (PL 5 0)
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [F,T] t770 = true := rfl
private def t761 : ShortTree := SN (some h762) t763 t770
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [F] t761 = true := checkShortTree_node_of h762_ok t763_ok t770_ok
private def t771 : ShortTree := (PL 5 0)
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [T] t771 = true := rfl
private def t760 : ShortTree := SN none t761 t771
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_2346 1 T [] t760 = true := checkShortTree_node_of rfl t761_ok t771_ok
private theorem st_2346_ok : ∃ st mv, certSigmaS10Tbl.get 2346 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2346) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t760) rfl (checkSigmaMove_freeze_of rfl rfl t760_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 2),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 2347 sl24 = true := rfl

private def st_2348 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,F] [F]),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 1)
private def t773 : ShortTree := (SN (some (DF 4)) (PR 4 0) (PR 5 0))
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [F] t773 = true := rfl
private def h775 : HereWit := (HS (SW 2342 0 0 0 0 [0,4,1,2,3]))
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_2348 1 [T] h775 = true := rfl
private def h777 : HereWit := (DF 4)
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_2348 1 [F,T] h777 = true := rfl
private def h779 : HereWit := (DF 3)
private theorem h779_ok : checkHereWit certSigmaS10Tbl st_2348 1 [F,F,T] h779 = true := rfl
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [F,F,F,T] t780 = true := rfl
private def h782 : HereWit := (HD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 4),(DL 1),(DL 0),(DL 0),(DL 0)]))
private theorem h782_ok : checkHereWit certSigmaS10Tbl st_2348 1 [T,F,F,T] h782 = true := rfl
private def t783 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [F,T,F,F,T] t783 = true := rfl
private def t784 : ShortTree := (SN (some (DF 5)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 4)) (SL (DF 3)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [T,T,F,F,T] t784 = true := rfl
private def t781 : ShortTree := SN (some h782) t783 t784
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [T,F,F,T] t781 = true := checkShortTree_node_of h782_ok t783_ok t784_ok
private def t778 : ShortTree := SN (some h779) t780 t781
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [F,F,T] t778 = true := checkShortTree_node_of h779_ok t780_ok t781_ok
private def t785 : ShortTree := (PR 4 0)
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [T,F,T] t785 = true := rfl
private def t776 : ShortTree := SN (some h777) t778 t785
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [F,T] t776 = true := checkShortTree_node_of h777_ok t778_ok t785_ok
private def t786 : ShortTree := (PR 3 2)
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [T,T] t786 = true := rfl
private def t774 : ShortTree := SN (some h775) t776 t786
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [T] t774 = true := checkShortTree_node_of h775_ok t776_ok t786_ok
private def t772 : ShortTree := SN none t773 t774
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_2348 1 F [] t772 = true := checkShortTree_node_of rfl t773_ok t774_ok
private theorem st_2348_ok : ∃ st mv, certSigmaS10Tbl.get 2348 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2348) (mv := MF 1 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 1),(DL 0),(DL 0),(DL 0)])) t772) rfl (checkSigmaMove_freeze_of rfl rfl t772_ok)

private def sl25 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 2),(DL 0),(DL 2),(DL 0),(DL 2)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 2 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 2),(DL 0),(DL 2),(DL 0),(DL 2)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 2 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 2349 sl25 = true := rfl

private def st_2351 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F]] [] [T])] 1)
private def t787 : ShortTree := (SN none (SN (some (HS (SW 3769 0 0 0 0 [0,4,1,2,3]))) (PL 4 0) (SN (some (DF 5)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 3 1) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 7 1))
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_2351 1 T [] t787 = true := rfl
private theorem st_2351_ok : ∃ st mv, certSigmaS10Tbl.get 2351 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2351) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) t787) rfl (checkSigmaMove_freeze_of rfl rfl t787_ok)

private def sl26 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 2352 sl26 = true := rfl

private def st_2353 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [F] [F,F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F])] 1)
private def t789 : ShortTree := (PL 7 1)
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [F] t789 = true := rfl
private def h791 : HereWit := (HS (SW 2352 0 0 0 0 [0,1,4,2,3]))
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_2353 1 [T] h791 = true := rfl
private def h793 : HereWit := (DF 4)
private theorem h793_ok : checkHereWit certSigmaS10Tbl st_2353 1 [T,F] h793 = true := rfl
private def h795 : HereWit := (DF 3)
private theorem h795_ok : checkHereWit certSigmaS10Tbl st_2353 1 [T,F,F] h795 = true := rfl
private def t796 : ShortTree := PF
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,F,F,F] t796 = true := rfl
private def h798 : HereWit := (DF 4)
private theorem h798_ok : checkHereWit certSigmaS10Tbl st_2353 1 [T,F,F,T] h798 = true := rfl
private def t799 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 4),(DL 0),(DL 1),(DL 1),(DL 1)]))) (SL (DF 4)) PF))) PF) PF)))
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,F,F,T,F] t799 = true := rfl
private def t800 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 4),(DL 0),(DL 1),(DL 1),(DL 1)]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 3)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,F,F,T,T] t800 = true := rfl
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,F,F,T] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t794 : ShortTree := SN (some h795) t796 t797
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,F,F] t794 = true := checkShortTree_node_of h795_ok t796_ok t797_ok
private def t801 : ShortTree := (PL 3 1)
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,F,T] t801 = true := rfl
private def t792 : ShortTree := SN (some h793) t794 t801
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,F] t792 = true := checkShortTree_node_of h793_ok t794_ok t801_ok
private def t802 : ShortTree := (PL 3 1)
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T,T] t802 = true := rfl
private def t790 : ShortTree := SN (some h791) t792 t802
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [T] t790 = true := checkShortTree_node_of h791_ok t792_ok t802_ok
private def t788 : ShortTree := SN none t789 t790
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_2353 1 T [] t788 = true := checkShortTree_node_of rfl t789_ok t790_ok
private theorem st_2353_ok : ∃ st mv, certSigmaS10Tbl.get 2353 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2353) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) t788) rfl (checkSigmaMove_freeze_of rfl rfl t788_ok)

private def sl27 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 2 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (PL 4 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 4 1)) (PL 4 1)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 2354 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 0)) (PL 2 0))) (PL 1 0)) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 2),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 2 0) (PL 1 0))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 2357 sl28 = true := rfl

theorem sigmaS10P24_ok :
    ∀ i, 2260 ≤ i → i < 2359 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2309
  · 
    by_cases h1 : i < 2285
    · 
      by_cases h2 : i < 2273
      · 
        by_cases h3 : i < 2267
        · 
          by_cases h4 : i < 2263
          · 
            by_cases h5 : i < 2261
            · exact (by omega : 2260 = i) ▸ st_2260_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2263; omega)
          · 
            by_cases h6 : i < 2265
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2265; omega)
            · 
              by_cases h7 : i < 2266
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2266; omega)
              · exact (by omega : 2266 = i) ▸ st_2266_ok
        · 
          by_cases h8 : i < 2269
          · 
            by_cases h9 : i < 2268
            · exact (by omega : 2267 = i) ▸ st_2267_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2269; omega)
          · 
            by_cases h10 : i < 2270
            · exact (by omega : 2269 = i) ▸ st_2269_ok
            · 
              by_cases h11 : i < 2272
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2272; omega)
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2273; omega)
      · 
        by_cases h12 : i < 2278
        · 
          by_cases h13 : i < 2275
          · 
            by_cases h14 : i < 2274
            · exact (by omega : 2273 = i) ▸ st_2273_ok
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2275; omega)
          · 
            by_cases h15 : i < 2276
            · exact (by omega : 2275 = i) ▸ st_2275_ok
            · 
              by_cases h16 : i < 2277
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2277; omega)
              · exact (by omega : 2277 = i) ▸ st_2277_ok
        · 
          by_cases h17 : i < 2282
          · 
            by_cases h18 : i < 2280
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2280; omega)
            · 
              by_cases h19 : i < 2281
              · exact (by omega : 2280 = i) ▸ st_2280_ok
              · exact (by omega : 2281 = i) ▸ st_2281_ok
          · 
            by_cases h20 : i < 2283
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2283; omega)
            · 
              by_cases h21 : i < 2284
              · exact (by omega : 2283 = i) ▸ st_2283_ok
              · exact (by omega : 2284 = i) ▸ st_2284_ok
    · 
      by_cases h22 : i < 2297
      · 
        by_cases h23 : i < 2291
        · 
          by_cases h24 : i < 2287
          · 
            by_cases h25 : i < 2286
            · exact (by omega : 2285 = i) ▸ st_2285_ok
            · exact (by omega : 2286 = i) ▸ st_2286_ok
          · 
            by_cases h26 : i < 2288
            · exact (by omega : 2287 = i) ▸ st_2287_ok
            · 
              by_cases h27 : i < 2290
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2290; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2291; omega)
        · 
          by_cases h28 : i < 2294
          · 
            by_cases h29 : i < 2292
            · exact (by omega : 2291 = i) ▸ st_2291_ok
            · 
              by_cases h30 : i < 2293
              · exact (by omega : 2292 = i) ▸ st_2292_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2294; omega)
          · 
            by_cases h31 : i < 2295
            · exact (by omega : 2294 = i) ▸ st_2294_ok
            · 
              by_cases h32 : i < 2296
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2296; omega)
              · exact (by omega : 2296 = i) ▸ st_2296_ok
      · 
        by_cases h33 : i < 2303
        · 
          by_cases h34 : i < 2299
          · 
            by_cases h35 : i < 2298
            · exact (by omega : 2297 = i) ▸ st_2297_ok
            · exact (by omega : 2298 = i) ▸ st_2298_ok
          · 
            by_cases h36 : i < 2300
            · exact (by omega : 2299 = i) ▸ st_2299_ok
            · 
              by_cases h37 : i < 2302
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2302; omega)
              · exact (by omega : 2302 = i) ▸ st_2302_ok
        · 
          by_cases h38 : i < 2306
          · 
            by_cases h39 : i < 2304
            · exact (by omega : 2303 = i) ▸ st_2303_ok
            · 
              by_cases h40 : i < 2305
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 2305; omega)
              · exact (by omega : 2305 = i) ▸ st_2305_ok
          · 
            by_cases h41 : i < 2307
            · exact (by omega : 2306 = i) ▸ st_2306_ok
            · 
              by_cases h42 : i < 2308
              · exact (by omega : 2307 = i) ▸ st_2307_ok
              · exact (by omega : 2308 = i) ▸ st_2308_ok
  · 
    by_cases h43 : i < 2331
    · 
      by_cases h44 : i < 2320
      · 
        by_cases h45 : i < 2314
        · 
          by_cases h46 : i < 2311
          · 
            by_cases h47 : i < 2310
            · exact (by omega : 2309 = i) ▸ st_2309_ok
            · exact (by omega : 2310 = i) ▸ st_2310_ok
          · 
            by_cases h48 : i < 2312
            · exact (by omega : 2311 = i) ▸ st_2311_ok
            · 
              by_cases h49 : i < 2313
              · exact (by omega : 2312 = i) ▸ st_2312_ok
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 2314; omega)
        · 
          by_cases h50 : i < 2317
          · 
            by_cases h51 : i < 2315
            · exact (by omega : 2314 = i) ▸ st_2314_ok
            · 
              by_cases h52 : i < 2316
              · exact (by omega : 2315 = i) ▸ st_2315_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 2317; omega)
          · 
            by_cases h53 : i < 2318
            · exact (by omega : 2317 = i) ▸ st_2317_ok
            · 
              by_cases h54 : i < 2319
              · exact (by omega : 2318 = i) ▸ st_2318_ok
              · exact (by omega : 2319 = i) ▸ st_2319_ok
      · 
        by_cases h55 : i < 2325
        · 
          by_cases h56 : i < 2322
          · 
            by_cases h57 : i < 2321
            · exact (by omega : 2320 = i) ▸ st_2320_ok
            · exact (by omega : 2321 = i) ▸ st_2321_ok
          · 
            by_cases h58 : i < 2323
            · exact (by omega : 2322 = i) ▸ st_2322_ok
            · 
              by_cases h59 : i < 2324
              · exact (by omega : 2323 = i) ▸ st_2323_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 2325; omega)
        · 
          by_cases h60 : i < 2328
          · 
            by_cases h61 : i < 2326
            · exact (by omega : 2325 = i) ▸ st_2325_ok
            · 
              by_cases h62 : i < 2327
              · exact (by omega : 2326 = i) ▸ st_2326_ok
              · exact (by omega : 2327 = i) ▸ st_2327_ok
          · 
            by_cases h63 : i < 2329
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 2329; omega)
            · 
              by_cases h64 : i < 2330
              · exact (by omega : 2329 = i) ▸ st_2329_ok
              · exact (by omega : 2330 = i) ▸ st_2330_ok
    · 
      by_cases h65 : i < 2343
      · 
        by_cases h66 : i < 2336
        · 
          by_cases h67 : i < 2333
          · 
            by_cases h68 : i < 2332
            · exact (by omega : 2331 = i) ▸ st_2331_ok
            · exact (by omega : 2332 = i) ▸ st_2332_ok
          · 
            by_cases h69 : i < 2334
            · exact (by omega : 2333 = i) ▸ st_2333_ok
            · 
              by_cases h70 : i < 2335
              · exact (by omega : 2334 = i) ▸ st_2334_ok
              · exact (by omega : 2335 = i) ▸ st_2335_ok
        · 
          by_cases h71 : i < 2339
          · 
            by_cases h72 : i < 2337
            · exact (by omega : 2336 = i) ▸ st_2336_ok
            · 
              by_cases h73 : i < 2338
              · exact (by omega : 2337 = i) ▸ st_2337_ok
              · exact (by omega : 2338 = i) ▸ st_2338_ok
          · 
            by_cases h74 : i < 2340
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 2340; omega)
            · 
              by_cases h75 : i < 2341
              · exact (by omega : 2340 = i) ▸ st_2340_ok
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 2343; omega)
      · 
        by_cases h76 : i < 2349
        · 
          by_cases h77 : i < 2346
          · 
            by_cases h78 : i < 2344
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 2344; omega)
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 2346; omega)
          · 
            by_cases h79 : i < 2347
            · exact (by omega : 2346 = i) ▸ st_2346_ok
            · 
              by_cases h80 : i < 2348
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 2348; omega)
              · exact (by omega : 2348 = i) ▸ st_2348_ok
        · 
          by_cases h81 : i < 2353
          · 
            by_cases h82 : i < 2351
            · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 2351; omega)
            · 
              by_cases h83 : i < 2352
              · exact (by omega : 2351 = i) ▸ st_2351_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 2353; omega)
          · 
            by_cases h84 : i < 2354
            · exact (by omega : 2353 = i) ▸ st_2353_ok
            · 
              by_cases h85 : i < 2357
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 2357; omega)
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 2359; omega)

end SigmaS10P24

end XYXAvoid
