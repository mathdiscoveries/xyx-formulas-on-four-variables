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
# Pure-Kernel `W_sigma` Verification Part 4 for `S10` (states 295..400)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P4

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

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 0)) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 295 sl0 = true := rfl

private def st_296 : SState := (SS [(SF [0] [] [F,T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F] [F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F] [F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F]] [] [])] 1)
private def lst_296 : SState := ⟨st_296.frags, setBit4 st_296.lmask 2⟩
private def d0_tl : List DesubTree := [(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 8 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl lst_296 (A0.setP 0 7) 0 T 4 d1_tl = true := rfl
private def d2 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_296 ((A0.setP 0 7).setS 0 3) d2 = true := rfl
private def d1_l3 : List DesubTree := d2 :: d1_tl
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl lst_296 (A0.setP 0 7) 0 T 3 d1_l3 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DL 0)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl lst_296 ((A0.setP 0 7).setS 0 2) d3 = true := rfl
private def d1_l2 : List DesubTree := d3 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl lst_296 (A0.setP 0 7) 0 T 2 d1_l2 = true := checkDesubChildren_cons_of d3_ok d1_l3_ok
private def d4 : DesubTree := (DL 0)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl lst_296 ((A0.setP 0 7).setS 0 1) d4 = true := rfl
private def d1_l1 : List DesubTree := d4 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl lst_296 (A0.setP 0 7) 0 T 1 d1_l1 = true := checkDesubChildren_cons_of d4_ok d1_l2_ok
private def d5 : DesubTree := (DL 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl lst_296 ((A0.setP 0 7).setS 0 0) d5 = true := rfl
private def d1_l0 : List DesubTree := d5 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl lst_296 (A0.setP 0 7) 0 T 0 d1_l0 = true := checkDesubChildren_cons_of d5_ok d1_l1_ok
private def d1 : DesubTree := BS 0 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 7) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l7 : List DesubTree := d1 :: d0_tl
private theorem d0_l7_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 7 d0_l7 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d6 : DesubTree := (DR 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 6) d6 = true := rfl
private def d0_l6 : List DesubTree := d6 :: d0_l7
private theorem d0_l6_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 6 d0_l6 = true := checkDesubChildren_cons_of d6_ok d0_l7_ok
private def d7 : DesubTree := (DR 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 5) d7 = true := rfl
private def d0_l5 : List DesubTree := d7 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 5 d0_l5 = true := checkDesubChildren_cons_of d7_ok d0_l6_ok
private def d8 : DesubTree := (DR 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 4) d8 = true := rfl
private def d0_l4 : List DesubTree := d8 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 4 d0_l4 = true := checkDesubChildren_cons_of d8_ok d0_l5_ok
private def d9 : DesubTree := (DR 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 3) d9 = true := rfl
private def d0_l3 : List DesubTree := d9 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 3 d0_l3 = true := checkDesubChildren_cons_of d9_ok d0_l4_ok
private def d10 : DesubTree := (DR 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 2) d10 = true := rfl
private def d0_l2 : List DesubTree := d10 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d10_ok d0_l3_ok
private def d11 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)])
private theorem d11_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 1) d11 = true := rfl
private def d0_l1 : List DesubTree := d11 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d11_ok d0_l2_ok
private def d12 : DesubTree := (DR 0)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl lst_296 (A0.setP 0 0) d12 = true := rfl
private def d0_l0 : List DesubTree := d12 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_296 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d12_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_296 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private def h15 : HereWit := (DF 7)
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_296 2 [F] h15 = true := rfl
private def t16 : ShortTree := (PR 7 0)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F] t16 = true := rfl
private def h18 : HereWit := (DF 7)
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_296 2 [T,F] h18 = true := rfl
private def h20 : HereWit := (DF 7)
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_296 2 [F,T,F] h20 = true := rfl
private def h22 : HereWit := (DF 7)
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_296 2 [F,F,T,F] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F,F,T,F] t23 = true := rfl
private def h25 : HereWit := (DF 7)
private theorem h25_ok : checkHereWit certSigmaS10Tbl st_296 2 [T,F,F,T,F] h25 = true := rfl
private def t26 : ShortTree := (PR 7 0)
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,T,F,F,T,F] t26 = true := rfl
private def h28 : HereWit := (DF 7)
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_296 2 [T,T,F,F,T,F] h28 = true := rfl
private def h30 : HereWit := (DF 9)
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_296 2 [F,T,T,F,F,T,F] h30 = true := rfl
private def h32 : HereWit := (DF 7)
private theorem h32_ok : checkHereWit certSigmaS10Tbl st_296 2 [F,F,T,T,F,F,T,F] h32 = true := rfl
private def t33 : ShortTree := PF
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F,F,T,T,F,F,T,F] t33 = true := rfl
private def h35 : HereWit := (DF 7)
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_296 2 [T,F,F,T,T,F,F,T,F] h35 = true := rfl
private def t36 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF)
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,T,F,F,T,T,F,F,T,F] t36 = true := rfl
private def t37 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))) (SN (some (DF 7)) PF (SL (DF 7))) PF)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,T,F,F,T,T,F,F,T,F] t37 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t37
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F,F,T,T,F,F,T,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t37_ok
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F,T,T,F,F,T,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t38 : ShortTree := (PR 7 0)
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F,T,T,F,F,T,F] t38 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t38
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,T,T,F,F,T,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t38_ok
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,T,T,F,F,T,F] t39 = true := rfl
private def t27 : ShortTree := SN (some h28) t29 t39
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,T,F,F,T,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t39_ok
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F,F,T,F] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F,T,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t40 : ShortTree := PF
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F,T,F] t40 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t40
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,T,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t40_ok
private def h42 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_296 2 [T,T,F] h42 = true := rfl
private def h44 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h44_ok : checkHereWit certSigmaS10Tbl st_296 2 [F,T,T,F] h44 = true := rfl
private def h46 : HereWit := (DF 7)
private theorem h46_ok : checkHereWit certSigmaS10Tbl st_296 2 [F,F,T,T,F] h46 = true := rfl
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F,F,T,T,F] t47 = true := rfl
private def h49 : HereWit := (DF 7)
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_296 2 [T,F,F,T,T,F] h49 = true := rfl
private def t50 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF)
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,T,F,F,T,T,F] t50 = true := rfl
private def h52 : HereWit := (DF 9)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_296 2 [T,T,F,F,T,T,F] h52 = true := rfl
private def h54 : HereWit := (DF 7)
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_296 2 [F,T,T,F,F,T,T,F] h54 = true := rfl
private def t55 : ShortTree := PF
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F,T,T,F,F,T,T,F] t55 = true := rfl
private def t56 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F,T,T,F,F,T,T,F] t56 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,T,T,F,F,T,T,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,T,T,F,F,T,T,F] t57 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t57
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,T,F,F,T,T,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t57_ok
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F,F,T,T,F] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,F,T,T,F] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t58 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF) (PR 7 0))) PF) PF)
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F,T,T,F] t58 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t58
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F,T,T,F] t43 = true := checkShortTree_node_of h44_ok t45_ok t58_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,T,T,F] t59 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t59
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,T,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t59_ok
private def t17 : ShortTree := SN (some h18) t19 t41
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T,F] t17 = true := checkShortTree_node_of h18_ok t19_ok t41_ok
private def t14 : ShortTree := SN (some h15) t16 t17
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_296 2 F [F] t14 = true := checkShortTree_node_of h15_ok t16_ok t17_ok
private def t60 : ShortTree := (PR 7 0)
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_296 2 F [T] t60 = true := rfl
private def t13 : ShortTree := SN none t14 t60
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_296 2 F [] t13 = true := checkShortTree_node_of rfl t14_ok t60_ok
private theorem st_296_ok : ∃ st mv, certSigmaS10Tbl.get 296 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_296) (mv := MF 2 F (LD d0) t13) rfl (checkSigmaMove_freeze_of rfl d0_ok t13_ok)

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 297 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 0 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 298 sl2 = true := rfl

private def st_299 : SState := (SS [(SF [0] [] [F,T,F] [F,T,F]),(SF [0] [] [F,T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F] [F,T,F]),(SF [1] [] [F,T,T,F] [F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F]] [] [])] 0)
private def h63 : HereWit := (DF 0)
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_299 0 [F] h63 = true := rfl
private def t64 : ShortTree := (PL 0 0)
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_299 0 T [F,F] t64 = true := rfl
private def h66 : HereWit := (DF 0)
private theorem h66_ok : checkHereWit certSigmaS10Tbl st_299 0 [F,T] h66 = true := rfl
private def t67 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_299 0 T [F,T,F] t67 = true := rfl
private def t68 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_299 0 T [F,T,T] t68 = true := rfl
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_299 0 T [F,T] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t62 : ShortTree := SN (some h63) t64 t65
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_299 0 T [F] t62 = true := checkShortTree_node_of h63_ok t64_ok t65_ok
private def t69 : ShortTree := (PL 1 0)
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_299 0 T [T] t69 = true := rfl
private def t61 : ShortTree := SN none t62 t69
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_299 0 T [] t61 = true := checkShortTree_node_of rfl t62_ok t69_ok
private theorem st_299_ok : ∃ st mv, certSigmaS10Tbl.get 299 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_299) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) t61) rfl (checkSigmaMove_freeze_of rfl rfl t61_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 300 sl3 = true := rfl

private def st_301 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F] [F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F] [F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F]] [] [])] 1)
private def h72 : HereWit := (DF 4)
private theorem h72_ok : checkHereWit certSigmaS10Tbl st_301 1 [F] h72 = true := rfl
private def t73 : ShortTree := (PR 4 0)
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_301 1 F [F,F] t73 = true := rfl
private def h75 : HereWit := (DF 4)
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_301 1 [T,F] h75 = true := rfl
private def t76 : ShortTree := (PR 4 0)
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_301 1 F [F,T,F] t76 = true := rfl
private def h78 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_301 1 [T,T,F] h78 = true := rfl
private def h80 : HereWit := (DF 4)
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_301 1 [F,T,T,F] h80 = true := rfl
private def h82 : HereWit := (DF 4)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_301 1 [F,F,T,T,F] h82 = true := rfl
private def t83 : ShortTree := PF
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_301 1 F [F,F,F,T,T,F] t83 = true := rfl
private def h85 : HereWit := (DF 4)
private theorem h85_ok : checkHereWit certSigmaS10Tbl st_301 1 [T,F,F,T,T,F] h85 = true := rfl
private def t86 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF)
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_301 1 F [F,T,F,F,T,T,F] t86 = true := rfl
private def t87 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF)
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_301 1 F [T,T,F,F,T,T,F] t87 = true := rfl
private def t84 : ShortTree := SN (some h85) t86 t87
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_301 1 F [T,F,F,T,T,F] t84 = true := checkShortTree_node_of h85_ok t86_ok t87_ok
private def t81 : ShortTree := SN (some h82) t83 t84
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_301 1 F [F,F,T,T,F] t81 = true := checkShortTree_node_of h82_ok t83_ok t84_ok
private def t88 : ShortTree := (PR 4 0)
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_301 1 F [T,F,T,T,F] t88 = true := rfl
private def t79 : ShortTree := SN (some h80) t81 t88
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_301 1 F [F,T,T,F] t79 = true := checkShortTree_node_of h80_ok t81_ok t88_ok
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_301 1 F [T,T,T,F] t89 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t89
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_301 1 F [T,T,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t89_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_301 1 F [T,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t71 : ShortTree := SN (some h72) t73 t74
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_301 1 F [F] t71 = true := checkShortTree_node_of h72_ok t73_ok t74_ok
private def t90 : ShortTree := (PR 4 0)
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_301 1 F [T] t90 = true := rfl
private def t70 : ShortTree := SN none t71 t90
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_301 1 F [] t70 = true := checkShortTree_node_of rfl t71_ok t90_ok
private theorem st_301_ok : ∃ st mv, certSigmaS10Tbl.get 301 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_301) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t70) rfl (checkSigmaMove_freeze_of rfl rfl t70_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 302 sl4 = true := rfl

private def st_304 : SState := (SS [(SF [0] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T]] [] [])] 1)
private def h93 : HereWit := (DF 4)
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_304 1 [F] h93 = true := rfl
private def t94 : ShortTree := (PR 4 0)
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_304 1 F [F,F] t94 = true := rfl
private def h96 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_304 1 [T,F] h96 = true := rfl
private def t97 : ShortTree := (PR 4 0)
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_304 1 F [F,T,F] t97 = true := rfl
private def h99 : HereWit := (DF 4)
private theorem h99_ok : checkHereWit certSigmaS10Tbl st_304 1 [T,T,F] h99 = true := rfl
private def h101 : HereWit := (DF 4)
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_304 1 [F,T,T,F] h101 = true := rfl
private def h103 : HereWit := (DF 4)
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_304 1 [F,F,T,T,F] h103 = true := rfl
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_304 1 F [F,F,F,T,T,F] t104 = true := rfl
private def h106 : HereWit := (DF 4)
private theorem h106_ok : checkHereWit certSigmaS10Tbl st_304 1 [T,F,F,T,T,F] h106 = true := rfl
private def t107 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF)
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_304 1 F [F,T,F,F,T,T,F] t107 = true := rfl
private def t108 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF)
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_304 1 F [T,T,F,F,T,T,F] t108 = true := rfl
private def t105 : ShortTree := SN (some h106) t107 t108
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_304 1 F [T,F,F,T,T,F] t105 = true := checkShortTree_node_of h106_ok t107_ok t108_ok
private def t102 : ShortTree := SN (some h103) t104 t105
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_304 1 F [F,F,T,T,F] t102 = true := checkShortTree_node_of h103_ok t104_ok t105_ok
private def t109 : ShortTree := (PR 4 0)
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_304 1 F [T,F,T,T,F] t109 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t109
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_304 1 F [F,T,T,F] t100 = true := checkShortTree_node_of h101_ok t102_ok t109_ok
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_304 1 F [T,T,T,F] t110 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t110
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_304 1 F [T,T,F] t98 = true := checkShortTree_node_of h99_ok t100_ok t110_ok
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_304 1 F [T,F] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_304 1 F [F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t111 : ShortTree := (PR 4 0)
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_304 1 F [T] t111 = true := rfl
private def t91 : ShortTree := SN none t92 t111
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_304 1 F [] t91 = true := checkShortTree_node_of rfl t92_ok t111_ok
private theorem st_304_ok : ∃ st mv, certSigmaS10Tbl.get 304 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_304) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t91) rfl (checkSigmaMove_freeze_of rfl rfl t91_ok)

private def sl5 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 305 sl5 = true := rfl

private def st_307 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F] [F,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F]] [] [])] 1)
private def h114 : HereWit := (DF 4)
private theorem h114_ok : checkHereWit certSigmaS10Tbl st_307 1 [F] h114 = true := rfl
private def t115 : ShortTree := (PR 4 0)
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_307 1 F [F,F] t115 = true := rfl
private def h117 : HereWit := (DF 4)
private theorem h117_ok : checkHereWit certSigmaS10Tbl st_307 1 [T,F] h117 = true := rfl
private def t118 : ShortTree := (PR 4 0)
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_307 1 F [F,T,F] t118 = true := rfl
private def t119 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF)
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_307 1 F [T,T,F] t119 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t119
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_307 1 F [T,F] t116 = true := checkShortTree_node_of h117_ok t118_ok t119_ok
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_307 1 F [F] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t120 : ShortTree := (PR 4 0)
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_307 1 F [T] t120 = true := rfl
private def t112 : ShortTree := SN none t113 t120
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_307 1 F [] t112 = true := checkShortTree_node_of rfl t113_ok t120_ok
private theorem st_307_ok : ∃ st mv, certSigmaS10Tbl.get 307 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_307) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t112) rfl (checkSigmaMove_freeze_of rfl rfl t112_ok)

private def st_308 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T]] [] [])] 1)
private def h123 : HereWit := (DF 4)
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_308 1 [F] h123 = true := rfl
private def t124 : ShortTree := (PR 4 0)
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_308 1 F [F,F] t124 = true := rfl
private def h126 : HereWit := (DF 4)
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_308 1 [T,F] h126 = true := rfl
private def t127 : ShortTree := (PR 4 0)
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_308 1 F [F,T,F] t127 = true := rfl
private def h129 : HereWit := (DF 4)
private theorem h129_ok : checkHereWit certSigmaS10Tbl st_308 1 [T,T,F] h129 = true := rfl
private def h131 : HereWit := (DF 4)
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_308 1 [F,T,T,F] h131 = true := rfl
private def h133 : HereWit := (DF 4)
private theorem h133_ok : checkHereWit certSigmaS10Tbl st_308 1 [F,F,T,T,F] h133 = true := rfl
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_308 1 F [F,F,F,T,T,F] t134 = true := rfl
private def h136 : HereWit := (DF 4)
private theorem h136_ok : checkHereWit certSigmaS10Tbl st_308 1 [T,F,F,T,T,F] h136 = true := rfl
private def t137 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF)
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_308 1 F [F,T,F,F,T,T,F] t137 = true := rfl
private def t138 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF)) PF)
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_308 1 F [T,T,F,F,T,T,F] t138 = true := rfl
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_308 1 F [T,F,F,T,T,F] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def t132 : ShortTree := SN (some h133) t134 t135
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_308 1 F [F,F,T,T,F] t132 = true := checkShortTree_node_of h133_ok t134_ok t135_ok
private def t139 : ShortTree := (PR 4 0)
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_308 1 F [T,F,T,T,F] t139 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t139
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_308 1 F [F,T,T,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t139_ok
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_308 1 F [T,T,T,F] t140 = true := rfl
private def t128 : ShortTree := SN (some h129) t130 t140
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_308 1 F [T,T,F] t128 = true := checkShortTree_node_of h129_ok t130_ok t140_ok
private def t125 : ShortTree := SN (some h126) t127 t128
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_308 1 F [T,F] t125 = true := checkShortTree_node_of h126_ok t127_ok t128_ok
private def t122 : ShortTree := SN (some h123) t124 t125
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_308 1 F [F] t122 = true := checkShortTree_node_of h123_ok t124_ok t125_ok
private def t141 : ShortTree := (PR 4 0)
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_308 1 F [T] t141 = true := rfl
private def t121 : ShortTree := SN none t122 t141
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_308 1 F [] t121 = true := checkShortTree_node_of rfl t122_ok t141_ok
private theorem st_308_ok : ∃ st mv, certSigmaS10Tbl.get 308 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_308) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t121) rfl (checkSigmaMove_freeze_of rfl rfl t121_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 309 sl6 = true := rfl

private def st_310 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T,T]] [] [])] 1)
private def h144 : HereWit := (DF 7)
private theorem h144_ok : checkHereWit certSigmaS10Tbl st_310 2 [F] h144 = true := rfl
private def t145 : ShortTree := (PR 7 0)
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_310 2 F [F,F] t145 = true := rfl
private def h147 : HereWit := (DF 7)
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_310 2 [T,F] h147 = true := rfl
private def t148 : ShortTree := (PR 7 0)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_310 2 F [F,T,F] t148 = true := rfl
private def h150 : HereWit := (DF 7)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_310 2 [T,T,F] h150 = true := rfl
private def h152 : HereWit := (DF 7)
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_310 2 [F,T,T,F] h152 = true := rfl
private def h154 : HereWit := (DF 7)
private theorem h154_ok : checkHereWit certSigmaS10Tbl st_310 2 [F,F,T,T,F] h154 = true := rfl
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_310 2 F [F,F,F,T,T,F] t155 = true := rfl
private def h157 : HereWit := (DF 7)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_310 2 [T,F,F,T,T,F] h157 = true := rfl
private def t158 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF))) PF)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_310 2 F [F,T,F,F,T,T,F] t158 = true := rfl
private def t159 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 7))) PF) PF)) PF)
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_310 2 F [T,T,F,F,T,T,F] t159 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_310 2 F [T,F,F,T,T,F] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t153 : ShortTree := SN (some h154) t155 t156
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_310 2 F [F,F,T,T,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t156_ok
private def t160 : ShortTree := (PR 7 0)
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_310 2 F [T,F,T,T,F] t160 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t160
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_310 2 F [F,T,T,F] t151 = true := checkShortTree_node_of h152_ok t153_ok t160_ok
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_310 2 F [T,T,T,F] t161 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t161
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_310 2 F [T,T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t161_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_310 2 F [T,F] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_310 2 F [F] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def t162 : ShortTree := (PR 7 0)
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_310 2 F [T] t162 = true := rfl
private def t142 : ShortTree := SN none t143 t162
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_310 2 F [] t142 = true := checkShortTree_node_of rfl t143_ok t162_ok
private theorem st_310_ok : ∃ st mv, certSigmaS10Tbl.get 310 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_310) (mv := MF 2 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t142) rfl (checkSigmaMove_freeze_of rfl rfl t142_ok)

private def st_311 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F]] [] [])] 1)
private def h165 : HereWit := (DF 7)
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_311 2 [F] h165 = true := rfl
private def t166 : ShortTree := (PR 7 0)
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_311 2 F [F,F] t166 = true := rfl
private def h168 : HereWit := (DF 7)
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_311 2 [T,F] h168 = true := rfl
private def t169 : ShortTree := (PR 7 0)
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_311 2 F [F,T,F] t169 = true := rfl
private def h171 : HereWit := (DF 7)
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_311 2 [T,T,F] h171 = true := rfl
private def h173 : HereWit := (DF 7)
private theorem h173_ok : checkHereWit certSigmaS10Tbl st_311 2 [F,T,T,F] h173 = true := rfl
private def h175 : HereWit := (DF 7)
private theorem h175_ok : checkHereWit certSigmaS10Tbl st_311 2 [F,F,T,T,F] h175 = true := rfl
private def t176 : ShortTree := PF
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_311 2 F [F,F,F,T,T,F] t176 = true := rfl
private def h178 : HereWit := (DF 7)
private theorem h178_ok : checkHereWit certSigmaS10Tbl st_311 2 [T,F,F,T,T,F] h178 = true := rfl
private def t179 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 7)) PF) PF))) PF)
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_311 2 F [F,T,F,F,T,T,F] t179 = true := rfl
private def t180 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_311 2 F [T,T,F,F,T,T,F] t180 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_311 2 F [T,F,F,T,T,F] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t174 : ShortTree := SN (some h175) t176 t177
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_311 2 F [F,F,T,T,F] t174 = true := checkShortTree_node_of h175_ok t176_ok t177_ok
private def t181 : ShortTree := (PR 7 0)
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_311 2 F [T,F,T,T,F] t181 = true := rfl
private def t172 : ShortTree := SN (some h173) t174 t181
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_311 2 F [F,T,T,F] t172 = true := checkShortTree_node_of h173_ok t174_ok t181_ok
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_311 2 F [T,T,T,F] t182 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t182
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_311 2 F [T,T,F] t170 = true := checkShortTree_node_of h171_ok t172_ok t182_ok
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_311 2 F [T,F] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_311 2 F [F] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t183 : ShortTree := (PR 7 0)
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_311 2 F [T] t183 = true := rfl
private def t163 : ShortTree := SN none t164 t183
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_311 2 F [] t163 = true := checkShortTree_node_of rfl t164_ok t183_ok
private theorem st_311_ok : ∃ st mv, certSigmaS10Tbl.get 311 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_311) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t163) rfl (checkSigmaMove_freeze_of rfl rfl t163_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 312 sl7 = true := rfl

private def st_313 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F]] [] [])] 1)
private def h186 : HereWit := (DF 7)
private theorem h186_ok : checkHereWit certSigmaS10Tbl st_313 2 [F] h186 = true := rfl
private def t187 : ShortTree := (PR 7 0)
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_313 2 F [F,F] t187 = true := rfl
private def h189 : HereWit := (DF 7)
private theorem h189_ok : checkHereWit certSigmaS10Tbl st_313 2 [T,F] h189 = true := rfl
private def t190 : ShortTree := (PR 7 0)
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_313 2 F [F,T,F] t190 = true := rfl
private def h192 : HereWit := (DF 7)
private theorem h192_ok : checkHereWit certSigmaS10Tbl st_313 2 [T,T,F] h192 = true := rfl
private def h194 : HereWit := (DF 7)
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_313 2 [F,T,T,F] h194 = true := rfl
private def h196 : HereWit := (DF 7)
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_313 2 [F,F,T,T,F] h196 = true := rfl
private def t197 : ShortTree := PF
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_313 2 F [F,F,F,T,T,F] t197 = true := rfl
private def h199 : HereWit := (DF 7)
private theorem h199_ok : checkHereWit certSigmaS10Tbl st_313 2 [T,F,F,T,T,F] h199 = true := rfl
private def t200 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF)
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_313 2 F [F,T,F,F,T,T,F] t200 = true := rfl
private def t201 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_313 2 F [T,T,F,F,T,T,F] t201 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t201
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_313 2 F [T,F,F,T,T,F] t198 = true := checkShortTree_node_of h199_ok t200_ok t201_ok
private def t195 : ShortTree := SN (some h196) t197 t198
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_313 2 F [F,F,T,T,F] t195 = true := checkShortTree_node_of h196_ok t197_ok t198_ok
private def t202 : ShortTree := (PR 7 0)
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_313 2 F [T,F,T,T,F] t202 = true := rfl
private def t193 : ShortTree := SN (some h194) t195 t202
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_313 2 F [F,T,T,F] t193 = true := checkShortTree_node_of h194_ok t195_ok t202_ok
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_313 2 F [T,T,T,F] t203 = true := rfl
private def t191 : ShortTree := SN (some h192) t193 t203
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_313 2 F [T,T,F] t191 = true := checkShortTree_node_of h192_ok t193_ok t203_ok
private def t188 : ShortTree := SN (some h189) t190 t191
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_313 2 F [T,F] t188 = true := checkShortTree_node_of h189_ok t190_ok t191_ok
private def t185 : ShortTree := SN (some h186) t187 t188
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_313 2 F [F] t185 = true := checkShortTree_node_of h186_ok t187_ok t188_ok
private def t204 : ShortTree := (PR 7 0)
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_313 2 F [T] t204 = true := rfl
private def t184 : ShortTree := SN none t185 t204
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_313 2 F [] t184 = true := checkShortTree_node_of rfl t185_ok t204_ok
private theorem st_313_ok : ∃ st mv, certSigmaS10Tbl.get 313 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_313) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0)])) t184) rfl (checkSigmaMove_freeze_of rfl rfl t184_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 314 sl8 = true := rfl

private def st_315 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [])] 1)
private def h207 : HereWit := (DF 7)
private theorem h207_ok : checkHereWit certSigmaS10Tbl st_315 2 [F] h207 = true := rfl
private def t208 : ShortTree := (PR 7 0)
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_315 2 F [F,F] t208 = true := rfl
private def h210 : HereWit := (DF 7)
private theorem h210_ok : checkHereWit certSigmaS10Tbl st_315 2 [T,F] h210 = true := rfl
private def t211 : ShortTree := (PR 7 0)
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_315 2 F [F,T,F] t211 = true := rfl
private def h213 : HereWit := (DF 7)
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_315 2 [T,T,F] h213 = true := rfl
private def h215 : HereWit := (DF 7)
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_315 2 [F,T,T,F] h215 = true := rfl
private def h217 : HereWit := (DF 7)
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_315 2 [F,F,T,T,F] h217 = true := rfl
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_315 2 F [F,F,F,T,T,F] t218 = true := rfl
private def h220 : HereWit := (DF 7)
private theorem h220_ok : checkHereWit certSigmaS10Tbl st_315 2 [T,F,F,T,T,F] h220 = true := rfl
private def t221 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_315 2 F [F,T,F,F,T,T,F] t221 = true := rfl
private def t222 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_315 2 F [T,T,F,F,T,T,F] t222 = true := rfl
private def t219 : ShortTree := SN (some h220) t221 t222
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_315 2 F [T,F,F,T,T,F] t219 = true := checkShortTree_node_of h220_ok t221_ok t222_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_315 2 F [F,F,T,T,F] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t223 : ShortTree := (PR 7 0)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_315 2 F [T,F,T,T,F] t223 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t223
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_315 2 F [F,T,T,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t223_ok
private def t224 : ShortTree := PF
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_315 2 F [T,T,T,F] t224 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t224
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_315 2 F [T,T,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t224_ok
private def t209 : ShortTree := SN (some h210) t211 t212
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_315 2 F [T,F] t209 = true := checkShortTree_node_of h210_ok t211_ok t212_ok
private def t206 : ShortTree := SN (some h207) t208 t209
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_315 2 F [F] t206 = true := checkShortTree_node_of h207_ok t208_ok t209_ok
private def t225 : ShortTree := (PR 7 0)
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_315 2 F [T] t225 = true := rfl
private def t205 : ShortTree := SN none t206 t225
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_315 2 F [] t205 = true := checkShortTree_node_of rfl t206_ok t225_ok
private theorem st_315_ok : ∃ st mv, certSigmaS10Tbl.get 315 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_315) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t205) rfl (checkSigmaMove_freeze_of rfl rfl t205_ok)

private def sl9 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 316 sl9 = true := rfl

private def st_317 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [])] 1)
private def t227 : ShortTree := (PL 4 0)
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_317 1 T [F] t227 = true := rfl
private def h229 : HereWit := (DF 4)
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_317 1 [T] h229 = true := rfl
private def t230 : ShortTree := (PL 4 0)
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_317 1 T [T,F] t230 = true := rfl
private def h232 : HereWit := (DF 4)
private theorem h232_ok : checkHereWit certSigmaS10Tbl st_317 1 [T,T] h232 = true := rfl
private def t233 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_317 1 T [T,T,F] t233 = true := rfl
private def t234 : ShortTree := PF
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_317 1 T [T,T,T] t234 = true := rfl
private def t231 : ShortTree := SN (some h232) t233 t234
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_317 1 T [T,T] t231 = true := checkShortTree_node_of h232_ok t233_ok t234_ok
private def t228 : ShortTree := SN (some h229) t230 t231
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_317 1 T [T] t228 = true := checkShortTree_node_of h229_ok t230_ok t231_ok
private def t226 : ShortTree := SN none t227 t228
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_317 1 T [] t226 = true := checkShortTree_node_of rfl t227_ok t228_ok
private theorem st_317_ok : ∃ st mv, certSigmaS10Tbl.get 317 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_317) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t226) rfl (checkSigmaMove_freeze_of rfl rfl t226_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 318 sl10 = true := rfl

private def st_319 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [])] 1)
private def t235 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_319 1 T [] t235 = true := rfl
private theorem st_319_ok : ∃ st mv, certSigmaS10Tbl.get 319 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_319) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t235) rfl (checkSigmaMove_freeze_of rfl rfl t235_ok)

private def st_320 : SState := (SS [(SF [0] [] [F,T,F,F,T,T] [F,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T] [F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T] [F,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T]] [] [])] 1)
private def t236 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_320 1 T [] t236 = true := rfl
private theorem st_320_ok : ∃ st mv, certSigmaS10Tbl.get 320 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_320) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t236) rfl (checkSigmaMove_freeze_of rfl rfl t236_ok)

private def sl11 : List SigmaMove := [
  (MF 1 T (LS (SW 539 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 321 sl11 = true := rfl

private def st_322 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F,F]] [] [])] 1)
private def t237 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_322 1 T [] t237 = true := rfl
private theorem st_322_ok : ∃ st mv, certSigmaS10Tbl.get 322 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_322) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t237) rfl (checkSigmaMove_freeze_of rfl rfl t237_ok)

private def st_323 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [] [])] 1)
private def t238 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_323 1 T [] t238 = true := rfl
private theorem st_323_ok : ∃ st mv, certSigmaS10Tbl.get 323 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_323) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t238) rfl (checkSigmaMove_freeze_of rfl rfl t238_ok)

private def st_324 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F]] [] [])] 1)
private def t239 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_324 1 T [] t239 = true := rfl
private theorem st_324_ok : ∃ st mv, certSigmaS10Tbl.get 324 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_324) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t239) rfl (checkSigmaMove_freeze_of rfl rfl t239_ok)

private def st_325 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F]] [] [])] 1)
private def t240 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_325 1 T [] t240 = true := rfl
private theorem st_325_ok : ∃ st mv, certSigmaS10Tbl.get 325 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_325) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t240) rfl (checkSigmaMove_freeze_of rfl rfl t240_ok)

private def st_326 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [])] 1)
private def t241 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0))
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_326 1 T [] t241 = true := rfl
private theorem st_326_ok : ∃ st mv, certSigmaS10Tbl.get 326 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_326) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t241) rfl (checkSigmaMove_freeze_of rfl rfl t241_ok)

private def st_327 : SState := (SS [(SF [0] [] [F,T,F,T] [F,T,F,T]),(SF [0,0] [[F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T] [F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T] [F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T]] [] [])] 1)
private def t243 : ShortTree := (PL 4 0)
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_327 1 T [F] t243 = true := rfl
private def h245 : HereWit := (DF 4)
private theorem h245_ok : checkHereWit certSigmaS10Tbl st_327 1 [T] h245 = true := rfl
private def h247 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_327 1 [T,F] h247 = true := rfl
private def h249 : HereWit := (DF 4)
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_327 1 [T,F,F] h249 = true := rfl
private def t250 : ShortTree := PF
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,F,F,F] t250 = true := rfl
private def h252 : HereWit := (DF 4)
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_327 1 [T,F,F,T] h252 = true := rfl
private def t253 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,F,F,T,F] t253 = true := rfl
private def t254 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,F,F,T,T] t254 = true := rfl
private def t251 : ShortTree := SN (some h252) t253 t254
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,F,F,T] t251 = true := checkShortTree_node_of h252_ok t253_ok t254_ok
private def t248 : ShortTree := SN (some h249) t250 t251
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,F,F] t248 = true := checkShortTree_node_of h249_ok t250_ok t251_ok
private def t255 : ShortTree := (PL 4 0)
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,F,T] t255 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t255
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,F] t246 = true := checkShortTree_node_of h247_ok t248_ok t255_ok
private def t256 : ShortTree := (PL 4 0)
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T,T] t256 = true := rfl
private def t244 : ShortTree := SN (some h245) t246 t256
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_327 1 T [T] t244 = true := checkShortTree_node_of h245_ok t246_ok t256_ok
private def t242 : ShortTree := SN none t243 t244
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_327 1 T [] t242 = true := checkShortTree_node_of rfl t243_ok t244_ok
private theorem st_327_ok : ∃ st mv, certSigmaS10Tbl.get 327 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_327) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t242) rfl (checkSigmaMove_freeze_of rfl rfl t242_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 1 0) (PL 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 328 sl12 = true := rfl

private def st_330 : SState := (SS [(SF [0] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T]] [] [])] 1)
private def h259 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_330 1 [F] h259 = true := rfl
private def h261 : HereWit := (DF 4)
private theorem h261_ok : checkHereWit certSigmaS10Tbl st_330 1 [F,F] h261 = true := rfl
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_330 1 T [F,F,F] t262 = true := rfl
private def h264 : HereWit := (DF 4)
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_330 1 [F,F,T] h264 = true := rfl
private def t265 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_330 1 T [F,F,T,F] t265 = true := rfl
private def t266 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_330 1 T [F,F,T,T] t266 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t266
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_330 1 T [F,F,T] t263 = true := checkShortTree_node_of h264_ok t265_ok t266_ok
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_330 1 T [F,F] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t267 : ShortTree := (PL 4 0)
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_330 1 T [F,T] t267 = true := rfl
private def t258 : ShortTree := SN (some h259) t260 t267
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_330 1 T [F] t258 = true := checkShortTree_node_of h259_ok t260_ok t267_ok
private def t268 : ShortTree := (PL 4 0)
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_330 1 T [T] t268 = true := rfl
private def t257 : ShortTree := SN none t258 t268
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_330 1 T [] t257 = true := checkShortTree_node_of rfl t258_ok t268_ok
private theorem st_330_ok : ∃ st mv, certSigmaS10Tbl.get 330 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_330) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t257) rfl (checkSigmaMove_freeze_of rfl rfl t257_ok)

private def st_331 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F]] [] [])] 1)
private def h271 : HereWit := (DF 4)
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_331 1 [F] h271 = true := rfl
private def t272 : ShortTree := (PL 4 0)
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_331 1 T [F,F] t272 = true := rfl
private def h274 : HereWit := (DF 4)
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_331 1 [F,T] h274 = true := rfl
private def t275 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_331 1 T [F,T,F] t275 = true := rfl
private def t276 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 541 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_331 1 T [F,T,T] t276 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t276
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_331 1 T [F,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t276_ok
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_331 1 T [F] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t277 : ShortTree := (PL 4 0)
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_331 1 T [T] t277 = true := rfl
private def t269 : ShortTree := SN none t270 t277
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_331 1 T [] t269 = true := checkShortTree_node_of rfl t270_ok t277_ok
private theorem st_331_ok : ∃ st mv, certSigmaS10Tbl.get 331 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_331) (mv := MF 1 T (LS (SW 540 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t269) rfl (checkSigmaMove_freeze_of rfl rfl t269_ok)

private def st_332 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 0)
private def h280 : HereWit := (DF 0)
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_332 0 [F] h280 = true := rfl
private def t281 : ShortTree := (PL 0 0)
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_332 0 T [F,F] t281 = true := rfl
private def h283 : HereWit := (DF 0)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_332 0 [F,T] h283 = true := rfl
private def t284 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_332 0 T [F,T,F] t284 = true := rfl
private def t285 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_332 0 T [F,T,T] t285 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_332 0 T [F,T] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_332 0 T [F] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t286 : ShortTree := (PL 0 0)
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_332 0 T [T] t286 = true := rfl
private def t278 : ShortTree := SN none t279 t286
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_332 0 T [] t278 = true := checkShortTree_node_of rfl t279_ok t286_ok
private theorem st_332_ok : ∃ st mv, certSigmaS10Tbl.get 332 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_332) (mv := MF 0 T (LS (SW 542 0 1 0 0 [0,1,2,3,4,5,6,7])) t278) rfl (checkSigmaMove_freeze_of rfl rfl t278_ok)

private def st_333 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F]] [] [])] 1)
private def h289 : HereWit := (DF 4)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_333 1 [F] h289 = true := rfl
private def t290 : ShortTree := (PR 4 0)
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_333 1 F [F,F] t290 = true := rfl
private def h292 : HereWit := (DF 4)
private theorem h292_ok : checkHereWit certSigmaS10Tbl st_333 1 [T,F] h292 = true := rfl
private def h294 : HereWit := (DF 4)
private theorem h294_ok : checkHereWit certSigmaS10Tbl st_333 1 [F,T,F] h294 = true := rfl
private def h296 : HereWit := (DF 4)
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_333 1 [F,F,T,F] h296 = true := rfl
private def t297 : ShortTree := PF
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_333 1 F [F,F,F,T,F] t297 = true := rfl
private def h299 : HereWit := (DF 4)
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_333 1 [T,F,F,T,F] h299 = true := rfl
private def t300 : ShortTree := (PR 4 0)
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_333 1 F [F,T,F,F,T,F] t300 = true := rfl
private def h302 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_333 1 [T,T,F,F,T,F] h302 = true := rfl
private def t303 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)])))) PF))) (PR 4 0))
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_333 1 F [F,T,T,F,F,T,F] t303 = true := rfl
private def t304 : ShortTree := PF
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_333 1 F [T,T,T,F,F,T,F] t304 = true := rfl
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_333 1 F [T,T,F,F,T,F] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t298 : ShortTree := SN (some h299) t300 t301
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_333 1 F [T,F,F,T,F] t298 = true := checkShortTree_node_of h299_ok t300_ok t301_ok
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_333 1 F [F,F,T,F] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_333 1 F [T,F,T,F] t305 = true := rfl
private def t293 : ShortTree := SN (some h294) t295 t305
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_333 1 F [F,T,F] t293 = true := checkShortTree_node_of h294_ok t295_ok t305_ok
private def t306 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_333 1 F [T,T,F] t306 = true := rfl
private def t291 : ShortTree := SN (some h292) t293 t306
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_333 1 F [T,F] t291 = true := checkShortTree_node_of h292_ok t293_ok t306_ok
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_333 1 F [F] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t307 : ShortTree := (PR 4 0)
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_333 1 F [T] t307 = true := rfl
private def t287 : ShortTree := SN none t288 t307
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_333 1 F [] t287 = true := checkShortTree_node_of rfl t288_ok t307_ok
private theorem st_333_ok : ∃ st mv, certSigmaS10Tbl.get 333 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_333) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t287) rfl (checkSigmaMove_freeze_of rfl rfl t287_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 0) (PL 0 0))) PF) PF)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 334 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 336 sl14 = true := rfl

private def st_337 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T]] [] [])] 1)
private def h310 : HereWit := (DF 7)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_337 2 [F] h310 = true := rfl
private def t311 : ShortTree := (PR 7 0)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,F] t311 = true := rfl
private def h313 : HereWit := (DF 7)
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_337 2 [T,F] h313 = true := rfl
private def h315 : HereWit := (DF 7)
private theorem h315_ok : checkHereWit certSigmaS10Tbl st_337 2 [F,T,F] h315 = true := rfl
private def h317 : HereWit := (DF 7)
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_337 2 [F,F,T,F] h317 = true := rfl
private def t318 : ShortTree := PF
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,F,F,T,F] t318 = true := rfl
private def h320 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_337 2 [T,F,F,T,F] h320 = true := rfl
private def t321 : ShortTree := (PR 7 0)
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,T,F,F,T,F] t321 = true := rfl
private def h323 : HereWit := (DF 7)
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_337 2 [T,T,F,F,T,F] h323 = true := rfl
private def h325 : HereWit := (DF 7)
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_337 2 [F,T,T,F,F,T,F] h325 = true := rfl
private def t326 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SL (DF 7))) PF)))
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,F,T,T,F,F,T,F] t326 = true := rfl
private def t327 : ShortTree := (PR 7 0)
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,F,T,T,F,F,T,F] t327 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t327
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,T,T,F,F,T,F] t324 = true := checkShortTree_node_of h325_ok t326_ok t327_ok
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,T,T,F,F,T,F] t328 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t328
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,T,F,F,T,F] t322 = true := checkShortTree_node_of h323_ok t324_ok t328_ok
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,F,F,T,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,F,T,F] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t329 : ShortTree := PF
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,F,T,F] t329 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t329
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,T,F] t314 = true := checkShortTree_node_of h315_ok t316_ok t329_ok
private def h331 : HereWit := (DF 7)
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_337 2 [T,T,F] h331 = true := rfl
private def h333 : HereWit := (DF 7)
private theorem h333_ok : checkHereWit certSigmaS10Tbl st_337 2 [F,T,T,F] h333 = true := rfl
private def t334 : ShortTree := (PR 7 0)
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,F,T,T,F] t334 = true := rfl
private def h336 : HereWit := (DF 7)
private theorem h336_ok : checkHereWit certSigmaS10Tbl st_337 2 [T,F,T,T,F] h336 = true := rfl
private def t337 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SL (DF 7)))) PF) (PR 7 0))) PF)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,T,F,T,T,F] t337 = true := rfl
private def t338 : ShortTree := PF
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,T,F,T,T,F] t338 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t338
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,F,T,T,F] t335 = true := checkShortTree_node_of h336_ok t337_ok t338_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F,T,T,F] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t339 : ShortTree := PF
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,T,T,F] t339 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t339
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,T,F] t330 = true := checkShortTree_node_of h331_ok t332_ok t339_ok
private def t312 : ShortTree := SN (some h313) t314 t330
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T,F] t312 = true := checkShortTree_node_of h313_ok t314_ok t330_ok
private def t309 : ShortTree := SN (some h310) t311 t312
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_337 2 F [F] t309 = true := checkShortTree_node_of h310_ok t311_ok t312_ok
private def t340 : ShortTree := (PR 7 0)
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_337 2 F [T] t340 = true := rfl
private def t308 : ShortTree := SN none t309 t340
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_337 2 F [] t308 = true := checkShortTree_node_of rfl t309_ok t340_ok
private theorem st_337_ok : ∃ st mv, certSigmaS10Tbl.get 337 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_337) (mv := MF 2 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t308) rfl (checkSigmaMove_freeze_of rfl rfl t308_ok)

private def sl15 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 338 sl15 = true := rfl

private def st_341 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F]] [] [])] 1)
private def t342 : ShortTree := (PL 4 0)
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_341 1 T [F] t342 = true := rfl
private def h344 : HereWit := (DF 4)
private theorem h344_ok : checkHereWit certSigmaS10Tbl st_341 1 [T] h344 = true := rfl
private def t345 : ShortTree := (PL 4 0)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_341 1 T [T,F] t345 = true := rfl
private def h347 : HereWit := (DF 4)
private theorem h347_ok : checkHereWit certSigmaS10Tbl st_341 1 [T,T] h347 = true := rfl
private def t348 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_341 1 T [T,T,F] t348 = true := rfl
private def t349 : ShortTree := PF
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_341 1 T [T,T,T] t349 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_341 1 T [T,T] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t343 : ShortTree := SN (some h344) t345 t346
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_341 1 T [T] t343 = true := checkShortTree_node_of h344_ok t345_ok t346_ok
private def t341 : ShortTree := SN none t342 t343
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_341 1 T [] t341 = true := checkShortTree_node_of rfl t342_ok t343_ok
private theorem st_341_ok : ∃ st mv, certSigmaS10Tbl.get 341 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_341) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t341) rfl (checkSigmaMove_freeze_of rfl rfl t341_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 342 sl16 = true := rfl

private def st_343 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T]] [] [])] 1)
private def t351 : ShortTree := (PL 4 0)
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_343 1 T [F] t351 = true := rfl
private def h353 : HereWit := (DF 4)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_343 1 [T] h353 = true := rfl
private def h355 : HereWit := (DF 4)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_343 1 [T,F] h355 = true := rfl
private def t356 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)))
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_343 1 T [T,F,F] t356 = true := rfl
private def t357 : ShortTree := (PL 4 0)
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_343 1 T [T,F,T] t357 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_343 1 T [T,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t358 : ShortTree := (PL 4 0)
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_343 1 T [T,T] t358 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t358
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_343 1 T [T] t352 = true := checkShortTree_node_of h353_ok t354_ok t358_ok
private def t350 : ShortTree := SN none t351 t352
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_343 1 T [] t350 = true := checkShortTree_node_of rfl t351_ok t352_ok
private theorem st_343_ok : ∃ st mv, certSigmaS10Tbl.get 343 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_343) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t350) rfl (checkSigmaMove_freeze_of rfl rfl t350_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 344 sl17 = true := rfl

private def st_345 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T]] [] [])] 1)
private def h361 : HereWit := (DF 4)
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_345 1 [F] h361 = true := rfl
private def h363 : HereWit := (DF 4)
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_345 1 [F,F] h363 = true := rfl
private def t364 : ShortTree := PF
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_345 1 T [F,F,F] t364 = true := rfl
private def h366 : HereWit := (DF 4)
private theorem h366_ok : checkHereWit certSigmaS10Tbl st_345 1 [F,F,T] h366 = true := rfl
private def t367 : ShortTree := (PL 4 0)
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_345 1 T [F,F,T,F] t367 = true := rfl
private def t368 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_345 1 T [F,F,T,T] t368 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t368
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_345 1 T [F,F,T] t365 = true := checkShortTree_node_of h366_ok t367_ok t368_ok
private def t362 : ShortTree := SN (some h363) t364 t365
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_345 1 T [F,F] t362 = true := checkShortTree_node_of h363_ok t364_ok t365_ok
private def t369 : ShortTree := (PL 4 0)
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_345 1 T [F,T] t369 = true := rfl
private def t360 : ShortTree := SN (some h361) t362 t369
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_345 1 T [F] t360 = true := checkShortTree_node_of h361_ok t362_ok t369_ok
private def t370 : ShortTree := (PL 4 0)
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_345 1 T [T] t370 = true := rfl
private def t359 : ShortTree := SN none t360 t370
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_345 1 T [] t359 = true := checkShortTree_node_of rfl t360_ok t370_ok
private theorem st_345_ok : ∃ st mv, certSigmaS10Tbl.get 345 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_345) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t359) rfl (checkSigmaMove_freeze_of rfl rfl t359_ok)

private def st_346 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [])] 1)
private def t372 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 544 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)))
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_346 1 T [F] t372 = true := rfl
private def t373 : ShortTree := (PL 4 0)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_346 1 T [T] t373 = true := rfl
private def t371 : ShortTree := SN none t372 t373
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_346 1 T [] t371 = true := checkShortTree_node_of rfl t372_ok t373_ok
private theorem st_346_ok : ∃ st mv, certSigmaS10Tbl.get 346 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_346) (mv := MF 1 T (LS (SW 543 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t371) rfl (checkSigmaMove_freeze_of rfl rfl t371_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LS (SW 545 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 347 sl18 = true := rfl

private def st_348 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [] [])] 1)
private def h376 : HereWit := (DF 4)
private theorem h376_ok : checkHereWit certSigmaS10Tbl st_348 1 [F] h376 = true := rfl
private def h378 : HereWit := (DF 4)
private theorem h378_ok : checkHereWit certSigmaS10Tbl st_348 1 [F,F] h378 = true := rfl
private def t379 : ShortTree := PF
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,F] t379 = true := rfl
private def h381 : HereWit := (DF 4)
private theorem h381_ok : checkHereWit certSigmaS10Tbl st_348 1 [F,F,T] h381 = true := rfl
private def h383 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_348 1 [F,F,T,F] h383 = true := rfl
private def h385 : HereWit := (DF 4)
private theorem h385_ok : checkHereWit certSigmaS10Tbl st_348 1 [F,F,T,F,F] h385 = true := rfl
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,F,F,F] t386 = true := rfl
private def h388 : HereWit := (DF 4)
private theorem h388_ok : checkHereWit certSigmaS10Tbl st_348 1 [F,F,T,F,F,T] h388 = true := rfl
private def t389 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)))
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,F,F,T,F] t389 = true := rfl
private def t390 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,F,F,T,T] t390 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,F,F,T] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,F,F] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t391 : ShortTree := (PL 4 0)
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,F,T] t391 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t391
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t391_ok
private def t392 : ShortTree := (PL 4 0)
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T,T] t392 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t392
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F,T] t380 = true := checkShortTree_node_of h381_ok t382_ok t392_ok
private def t377 : ShortTree := SN (some h378) t379 t380
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,F] t377 = true := checkShortTree_node_of h378_ok t379_ok t380_ok
private def t393 : ShortTree := (PL 4 0)
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F,T] t393 = true := rfl
private def t375 : ShortTree := SN (some h376) t377 t393
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_348 1 T [F] t375 = true := checkShortTree_node_of h376_ok t377_ok t393_ok
private def t394 : ShortTree := (PL 4 0)
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_348 1 T [T] t394 = true := rfl
private def t374 : ShortTree := SN none t375 t394
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_348 1 T [] t374 = true := checkShortTree_node_of rfl t375_ok t394_ok
private theorem st_348_ok : ∃ st mv, certSigmaS10Tbl.get 348 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_348) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t374) rfl (checkSigmaMove_freeze_of rfl rfl t374_ok)

private def st_349 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F]] [] [])] 1)
private def h397 : HereWit := (DF 4)
private theorem h397_ok : checkHereWit certSigmaS10Tbl st_349 1 [F] h397 = true := rfl
private def t398 : ShortTree := (PL 4 0)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,F] t398 = true := rfl
private def h400 : HereWit := (DF 4)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_349 1 [F,T] h400 = true := rfl
private def h402 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h402_ok : checkHereWit certSigmaS10Tbl st_349 1 [F,T,F] h402 = true := rfl
private def h404 : HereWit := (DF 4)
private theorem h404_ok : checkHereWit certSigmaS10Tbl st_349 1 [F,T,F,F] h404 = true := rfl
private def t405 : ShortTree := PF
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,F,F,F] t405 = true := rfl
private def h407 : HereWit := (DF 4)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_349 1 [F,T,F,F,T] h407 = true := rfl
private def t408 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,F,F,T,F] t408 = true := rfl
private def t409 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,F,F,T,T] t409 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,F,F,T] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t403 : ShortTree := SN (some h404) t405 t406
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,F,F] t403 = true := checkShortTree_node_of h404_ok t405_ok t406_ok
private def t410 : ShortTree := (PL 4 0)
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,F,T] t410 = true := rfl
private def t401 : ShortTree := SN (some h402) t403 t410
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,F] t401 = true := checkShortTree_node_of h402_ok t403_ok t410_ok
private def t411 : ShortTree := (PL 4 0)
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T,T] t411 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t411
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t411_ok
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_349 1 T [F] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t412 : ShortTree := (PL 4 0)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_349 1 T [T] t412 = true := rfl
private def t395 : ShortTree := SN none t396 t412
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_349 1 T [] t395 = true := checkShortTree_node_of rfl t396_ok t412_ok
private theorem st_349_ok : ∃ st mv, certSigmaS10Tbl.get 349 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_349) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t395) rfl (checkSigmaMove_freeze_of rfl rfl t395_ok)

private def st_350 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [] [])] 1)
private def t414 : ShortTree := (PL 4 0)
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_350 1 T [F] t414 = true := rfl
private def h416 : HereWit := (DF 4)
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_350 1 [T] h416 = true := rfl
private def h418 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_350 1 [T,F] h418 = true := rfl
private def h420 : HereWit := (DF 4)
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_350 1 [T,F,F] h420 = true := rfl
private def t421 : ShortTree := PF
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,F,F,F] t421 = true := rfl
private def h423 : HereWit := (DF 4)
private theorem h423_ok : checkHereWit certSigmaS10Tbl st_350 1 [T,F,F,T] h423 = true := rfl
private def t424 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,F,F,T,F] t424 = true := rfl
private def t425 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,F,F,T,T] t425 = true := rfl
private def t422 : ShortTree := SN (some h423) t424 t425
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,F,F,T] t422 = true := checkShortTree_node_of h423_ok t424_ok t425_ok
private def t419 : ShortTree := SN (some h420) t421 t422
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,F,F] t419 = true := checkShortTree_node_of h420_ok t421_ok t422_ok
private def t426 : ShortTree := (PL 4 0)
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,F,T] t426 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t426
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,F] t417 = true := checkShortTree_node_of h418_ok t419_ok t426_ok
private def t427 : ShortTree := (PL 4 0)
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T,T] t427 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t427
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_350 1 T [T] t415 = true := checkShortTree_node_of h416_ok t417_ok t427_ok
private def t413 : ShortTree := SN none t414 t415
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_350 1 T [] t413 = true := checkShortTree_node_of rfl t414_ok t415_ok
private theorem st_350_ok : ∃ st mv, certSigmaS10Tbl.get 350 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_350) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t413) rfl (checkSigmaMove_freeze_of rfl rfl t413_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 1 0) (PL 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 351 sl19 = true := rfl

private def st_353 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] [])] 1)
private def h430 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_353 1 [F] h430 = true := rfl
private def t431 : ShortTree := (PR 4 0)
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_353 1 F [F,F] t431 = true := rfl
private def h433 : HereWit := (DF 4)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_353 1 [T,F] h433 = true := rfl
private def t434 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF))) (PR 4 0)) PF))) PF)
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_353 1 F [F,T,F] t434 = true := rfl
private def t435 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_353 1 F [T,T,F] t435 = true := rfl
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_353 1 F [T,F] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_353 1 F [F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def t436 : ShortTree := (PR 4 0)
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_353 1 F [T] t436 = true := rfl
private def t428 : ShortTree := SN none t429 t436
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_353 1 F [] t428 = true := checkShortTree_node_of rfl t429_ok t436_ok
private theorem st_353_ok : ∃ st mv, certSigmaS10Tbl.get 353 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_353) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t428) rfl (checkSigmaMove_freeze_of rfl rfl t428_ok)

private def st_354 : SState := (SS [(SF [0] [] [F,T,T] [F,T,T]),(SF [0,0] [[F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T] [F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T] [F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T]] [] [])] 1)
private def lst_354 : SState := ⟨st_354.frags, setBit4 st_354.lmask 2⟩
private def d437_tl : List DesubTree := [(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d437_tl_ok : checkDesubChildren certSigmaS10Tbl lst_354 A0 0 T 1 d437_tl = true := rfl
private def d438 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])
private theorem d438_ok : checkDesubTree certSigmaS10Tbl lst_354 (A0.setS 0 0) d438 = true := rfl
private def d437_l0 : List DesubTree := d438 :: d437_tl
private theorem d437_l0_ok : checkDesubChildren certSigmaS10Tbl lst_354 A0 0 T 0 d437_l0 = true := checkDesubChildren_cons_of d438_ok d437_tl_ok
private def d437 : DesubTree := BS 0 d437_l0
private theorem d437_ok : checkDesubTree certSigmaS10Tbl lst_354 A0 d437 = true := checkDesubTree_branchS_of rfl d437_l0_ok
private def h441 : HereWit := (HS (SW 1284 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h441_ok : checkHereWit certSigmaS10Tbl st_354 2 [F] h441 = true := rfl
private def h443 : HereWit := (DF 7)
private theorem h443_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F] h443 = true := rfl
private def t444 : ShortTree := PF
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,F] t444 = true := rfl
private def h446 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T] h446 = true := rfl
private def h448 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T,F] h448 = true := rfl
private def t449 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF) PF)))
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,F,F] t449 = true := rfl
private def t450 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF))
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,F,T] t450 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t450
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t450_ok
private def h452 : HereWit := (DF 7)
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T,T] h452 = true := rfl
private def h454 : HereWit := (DF 7)
private theorem h454_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T,T,F] h454 = true := rfl
private def h456 : HereWit := (DF 7)
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T,T,F,F] h456 = true := rfl
private def t457 : ShortTree := PF
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,F] t457 = true := rfl
private def h459 : HereWit := (DF 7)
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T,T,F,F,T] h459 = true := rfl
private def h461 : HereWit := (DF 9)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T,T,F,F,T,F] h461 = true := rfl
private def h463 : HereWit := (DF 7)
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_354 2 [F,F,T,T,F,F,T,F,F] h463 = true := rfl
private def t464 : ShortTree := PF
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,T,F,F,F] t464 = true := rfl
private def t465 : ShortTree := (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 7)) (SL (DF 7)) PF))
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,T,F,F,T] t465 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t465
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,T,F,F] t462 = true := checkShortTree_node_of h463_ok t464_ok t465_ok
private def t466 : ShortTree := PF
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,T,F,T] t466 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t466
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,T,F] t460 = true := checkShortTree_node_of h461_ok t462_ok t466_ok
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,T,T] t467 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t467
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F,T] t458 = true := checkShortTree_node_of h459_ok t460_ok t467_ok
private def t455 : ShortTree := SN (some h456) t457 t458
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,F] t455 = true := checkShortTree_node_of h456_ok t457_ok t458_ok
private def t468 : ShortTree := PF
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F,T] t468 = true := rfl
private def t453 : ShortTree := SN (some h454) t455 t468
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,F] t453 = true := checkShortTree_node_of h454_ok t455_ok t468_ok
private def t469 : ShortTree := PF
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T,T] t469 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t469
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T,T] t451 = true := checkShortTree_node_of h452_ok t453_ok t469_ok
private def t445 : ShortTree := SN (some h446) t447 t451
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F,T] t445 = true := checkShortTree_node_of h446_ok t447_ok t451_ok
private def t442 : ShortTree := SN (some h443) t444 t445
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,F] t442 = true := checkShortTree_node_of h443_ok t444_ok t445_ok
private def t470 : ShortTree := (PL 7 0)
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F,T] t470 = true := rfl
private def t440 : ShortTree := SN (some h441) t442 t470
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_354 2 T [F] t440 = true := checkShortTree_node_of h441_ok t442_ok t470_ok
private def t471 : ShortTree := (PL 7 0)
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_354 2 T [T] t471 = true := rfl
private def t439 : ShortTree := SN none t440 t471
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_354 2 T [] t439 = true := checkShortTree_node_of rfl t440_ok t471_ok
private theorem st_354_ok : ∃ st mv, certSigmaS10Tbl.get 354 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_354) (mv := MF 2 T (LD d437) t439) rfl (checkSigmaMove_freeze_of rfl d437_ok t439_ok)

private def st_355 : SState := (SS [(SF [0] [] [F,T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F] [F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F] [F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F]] [] [])] 1)
private def lst_355 : SState := ⟨st_355.frags, setBit4 st_355.lmask 2⟩
private def d472_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d472_tl_ok : checkDesubChildren certSigmaS10Tbl lst_355 A0 0 F 4 d472_tl = true := rfl
private def d473_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d473_tl_ok : checkDesubChildren certSigmaS10Tbl lst_355 (A0.setP 0 3) 0 T 4 d473_tl = true := rfl
private def d474 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d474_ok : checkDesubTree certSigmaS10Tbl lst_355 ((A0.setP 0 3).setS 0 3) d474 = true := rfl
private def d473_l3 : List DesubTree := d474 :: d473_tl
private theorem d473_l3_ok : checkDesubChildren certSigmaS10Tbl lst_355 (A0.setP 0 3) 0 T 3 d473_l3 = true := checkDesubChildren_cons_of d474_ok d473_tl_ok
private def d475 : DesubTree := (DG 1 0)
private theorem d475_ok : checkDesubTree certSigmaS10Tbl lst_355 ((A0.setP 0 3).setS 0 2) d475 = true := rfl
private def d473_l2 : List DesubTree := d475 :: d473_l3
private theorem d473_l2_ok : checkDesubChildren certSigmaS10Tbl lst_355 (A0.setP 0 3) 0 T 2 d473_l2 = true := checkDesubChildren_cons_of d475_ok d473_l3_ok
private def d476 : DesubTree := (DL 0)
private theorem d476_ok : checkDesubTree certSigmaS10Tbl lst_355 ((A0.setP 0 3).setS 0 1) d476 = true := rfl
private def d473_l1 : List DesubTree := d476 :: d473_l2
private theorem d473_l1_ok : checkDesubChildren certSigmaS10Tbl lst_355 (A0.setP 0 3) 0 T 1 d473_l1 = true := checkDesubChildren_cons_of d476_ok d473_l2_ok
private def d477 : DesubTree := (DL 0)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl lst_355 ((A0.setP 0 3).setS 0 0) d477 = true := rfl
private def d473_l0 : List DesubTree := d477 :: d473_l1
private theorem d473_l0_ok : checkDesubChildren certSigmaS10Tbl lst_355 (A0.setP 0 3) 0 T 0 d473_l0 = true := checkDesubChildren_cons_of d477_ok d473_l1_ok
private def d473 : DesubTree := BS 0 d473_l0
private theorem d473_ok : checkDesubTree certSigmaS10Tbl lst_355 (A0.setP 0 3) d473 = true := checkDesubTree_branchS_of rfl d473_l0_ok
private def d472_l3 : List DesubTree := d473 :: d472_tl
private theorem d472_l3_ok : checkDesubChildren certSigmaS10Tbl lst_355 A0 0 F 3 d472_l3 = true := checkDesubChildren_cons_of d473_ok d472_tl_ok
private def d478 : DesubTree := (DR 0)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl lst_355 (A0.setP 0 2) d478 = true := rfl
private def d472_l2 : List DesubTree := d478 :: d472_l3
private theorem d472_l2_ok : checkDesubChildren certSigmaS10Tbl lst_355 A0 0 F 2 d472_l2 = true := checkDesubChildren_cons_of d478_ok d472_l3_ok
private def d479 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d479_ok : checkDesubTree certSigmaS10Tbl lst_355 (A0.setP 0 1) d479 = true := rfl
private def d472_l1 : List DesubTree := d479 :: d472_l2
private theorem d472_l1_ok : checkDesubChildren certSigmaS10Tbl lst_355 A0 0 F 1 d472_l1 = true := checkDesubChildren_cons_of d479_ok d472_l2_ok
private def d480 : DesubTree := (DR 0)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl lst_355 (A0.setP 0 0) d480 = true := rfl
private def d472_l0 : List DesubTree := d480 :: d472_l1
private theorem d472_l0_ok : checkDesubChildren certSigmaS10Tbl lst_355 A0 0 F 0 d472_l0 = true := checkDesubChildren_cons_of d480_ok d472_l1_ok
private def d472 : DesubTree := BP 0 d472_l0
private theorem d472_ok : checkDesubTree certSigmaS10Tbl lst_355 A0 d472 = true := checkDesubTree_branchP_of rfl d472_l0_ok
private def h483 : HereWit := (DF 7)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_355 2 [F] h483 = true := rfl
private def t484 : ShortTree := (PL 7 0)
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,F] t484 = true := rfl
private def h486 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T] h486 = true := rfl
private def h488 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,F] h488 = true := rfl
private def h490 : HereWit := (DF 7)
private theorem h490_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,F,F] h490 = true := rfl
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,F,F,F] t491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,F,F,T] t492 = true := rfl
private def t489 : ShortTree := SN (some h490) t491 t492
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,F,F] t489 = true := checkShortTree_node_of h490_ok t491_ok t492_ok
private def t493 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) PF))
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,F,T] t493 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t493
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,F] t487 = true := checkShortTree_node_of h488_ok t489_ok t493_ok
private def h495 : HereWit := (DF 7)
private theorem h495_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,T] h495 = true := rfl
private def h497 : HereWit := (DF 7)
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,T,F] h497 = true := rfl
private def h499 : HereWit := (DF 7)
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,T,F,F] h499 = true := rfl
private def t500 : ShortTree := PF
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,F] t500 = true := rfl
private def h502 : HereWit := (DF 7)
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,T,F,F,T] h502 = true := rfl
private def h504 : HereWit := (DF 9)
private theorem h504_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,T,F,F,T,F] h504 = true := rfl
private def h506 : HereWit := (DF 7)
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,T,F,F,T,F,F] h506 = true := rfl
private def t507 : ShortTree := PF
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,F,F,F] t507 = true := rfl
private def h509 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h509_ok : checkHereWit certSigmaS10Tbl st_355 2 [F,T,T,F,F,T,F,F,T] h509 = true := rfl
private def t510 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7))))
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,F,F,T,F] t510 = true := rfl
private def t511 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,F,F,T,T] t511 = true := rfl
private def t508 : ShortTree := SN (some h509) t510 t511
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,F,F,T] t508 = true := checkShortTree_node_of h509_ok t510_ok t511_ok
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,F,F] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t512 : ShortTree := (PL 7 0)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,F,T] t512 = true := rfl
private def t503 : ShortTree := SN (some h504) t505 t512
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,F] t503 = true := checkShortTree_node_of h504_ok t505_ok t512_ok
private def t513 : ShortTree := (PL 7 0)
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T,T] t513 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t513
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F,T] t501 = true := checkShortTree_node_of h502_ok t503_ok t513_ok
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,F] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def t514 : ShortTree := PF
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F,T] t514 = true := rfl
private def t496 : ShortTree := SN (some h497) t498 t514
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,F] t496 = true := checkShortTree_node_of h497_ok t498_ok t514_ok
private def t515 : ShortTree := PF
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T,T] t515 = true := rfl
private def t494 : ShortTree := SN (some h495) t496 t515
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T,T] t494 = true := checkShortTree_node_of h495_ok t496_ok t515_ok
private def t485 : ShortTree := SN (some h486) t487 t494
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t494_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_355 2 T [F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t516 : ShortTree := (PL 7 0)
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_355 2 T [T] t516 = true := rfl
private def t481 : ShortTree := SN none t482 t516
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_355 2 T [] t481 = true := checkShortTree_node_of rfl t482_ok t516_ok
private theorem st_355_ok : ∃ st mv, certSigmaS10Tbl.get 355 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_355) (mv := MF 2 T (LD d472) t481) rfl (checkSigmaMove_freeze_of rfl d472_ok t481_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 356 sl20 = true := rfl

private def st_357 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F]] [] [])] 1)
private def lst_357 : SState := ⟨st_357.frags, setBit4 st_357.lmask 2⟩
private def d517_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS10Tbl lst_357 A0 0 F 2 d517_tl = true := rfl
private def d518 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)])
private theorem d518_ok : checkDesubTree certSigmaS10Tbl lst_357 (A0.setP 0 1) d518 = true := rfl
private def d517_l1 : List DesubTree := d518 :: d517_tl
private theorem d517_l1_ok : checkDesubChildren certSigmaS10Tbl lst_357 A0 0 F 1 d517_l1 = true := checkDesubChildren_cons_of d518_ok d517_tl_ok
private def d519 : DesubTree := (DR 0)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl lst_357 (A0.setP 0 0) d519 = true := rfl
private def d517_l0 : List DesubTree := d519 :: d517_l1
private theorem d517_l0_ok : checkDesubChildren certSigmaS10Tbl lst_357 A0 0 F 0 d517_l0 = true := checkDesubChildren_cons_of d519_ok d517_l1_ok
private def d517 : DesubTree := BP 0 d517_l0
private theorem d517_ok : checkDesubTree certSigmaS10Tbl lst_357 A0 d517 = true := checkDesubTree_branchP_of rfl d517_l0_ok
private def t521 : ShortTree := (PL 7 0)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_357 2 T [F] t521 = true := rfl
private def h523 : HereWit := (HS (SW 1299 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_357 2 [T] h523 = true := rfl
private def h525 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h525_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,F] h525 = true := rfl
private def h527 : HereWit := (DF 7)
private theorem h527_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,F,F] h527 = true := rfl
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,F] t528 = true := rfl
private def h530 : HereWit := (DF 9)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,F,F,T] h530 = true := rfl
private def h532 : HereWit := (DF 7)
private theorem h532_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,F,F,T,F] h532 = true := rfl
private def t533 : ShortTree := (PL 7 0)
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,F] t533 = true := rfl
private def h535 : HereWit := (DF 7)
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,F,F,T,F,T] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,T,F] t536 = true := rfl
private def h538 : HereWit := (DF 7)
private theorem h538_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,F,F,T,F,T,T] h538 = true := rfl
private def h540 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,F,F,T,F,T,T,F] h540 = true := rfl
private def t541 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 7)) (SL (DF 7)) PF)))
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,T,T,F,F] t541 = true := rfl
private def t542 : ShortTree := PF
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,T,T,F,T] t542 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,T,T,F] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t543 : ShortTree := PF
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,T,T,T] t543 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t543
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,T,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t543_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F,T] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t531 : ShortTree := SN (some h532) t533 t534
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,F] t531 = true := checkShortTree_node_of h532_ok t533_ok t534_ok
private def t544 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 7)) (PL 7 0))) PF) PF)) PF) PF)
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T,T] t544 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t544
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F,T] t529 = true := checkShortTree_node_of h530_ok t531_ok t544_ok
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t545 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 9)) PF)) PF) PF))) PF) PF))
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F,T] t545 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t545
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,F] t524 = true := checkShortTree_node_of h525_ok t526_ok t545_ok
private def h547 : HereWit := (DF 7)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,T] h547 = true := rfl
private def h549 : HereWit := (DF 7)
private theorem h549_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,T,F] h549 = true := rfl
private def h551 : HereWit := (DF 7)
private theorem h551_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,T,F,F] h551 = true := rfl
private def t552 : ShortTree := PF
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,F] t552 = true := rfl
private def h554 : HereWit := (DF 7)
private theorem h554_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,T,F,F,T] h554 = true := rfl
private def h556 : HereWit := (DF 9)
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,T,F,F,T,F] h556 = true := rfl
private def h558 : HereWit := (DF 7)
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,T,F,F,T,F,F] h558 = true := rfl
private def t559 : ShortTree := PF
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,F,F,F] t559 = true := rfl
private def h561 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_357 2 [T,T,F,F,T,F,F,T] h561 = true := rfl
private def t562 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 9)) PF)))
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,F,F,T,F] t562 = true := rfl
private def t563 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,F,F,T,T] t563 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t563
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,F,F,T] t560 = true := checkShortTree_node_of h561_ok t562_ok t563_ok
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,F,F] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t564 : ShortTree := (PL 7 0)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,F,T] t564 = true := rfl
private def t555 : ShortTree := SN (some h556) t557 t564
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,F] t555 = true := checkShortTree_node_of h556_ok t557_ok t564_ok
private def t565 : ShortTree := (PL 7 0)
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T,T] t565 = true := rfl
private def t553 : ShortTree := SN (some h554) t555 t565
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F,T] t553 = true := checkShortTree_node_of h554_ok t555_ok t565_ok
private def t550 : ShortTree := SN (some h551) t552 t553
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,F] t550 = true := checkShortTree_node_of h551_ok t552_ok t553_ok
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F,T] t566 = true := rfl
private def t548 : ShortTree := SN (some h549) t550 t566
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,F] t548 = true := checkShortTree_node_of h549_ok t550_ok t566_ok
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T,T] t567 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t567
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T,T] t546 = true := checkShortTree_node_of h547_ok t548_ok t567_ok
private def t522 : ShortTree := SN (some h523) t524 t546
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_357 2 T [T] t522 = true := checkShortTree_node_of h523_ok t524_ok t546_ok
private def t520 : ShortTree := SN none t521 t522
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_357 2 T [] t520 = true := checkShortTree_node_of rfl t521_ok t522_ok
private theorem st_357_ok : ∃ st mv, certSigmaS10Tbl.get 357 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_357) (mv := MF 2 T (LD d517) t520) rfl (checkSigmaMove_freeze_of rfl d517_ok t520_ok)

private def st_358 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [0] [] [T] [T]),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t569 : ShortTree := (PL 0 0)
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_358 0 T [F] t569 = true := rfl
private def h571 : HereWit := (DF 1)
private theorem h571_ok : checkHereWit certSigmaS10Tbl st_358 0 [T] h571 = true := rfl
private def h573 : HereWit := (DF 1)
private theorem h573_ok : checkHereWit certSigmaS10Tbl st_358 0 [T,F] h573 = true := rfl
private def h575 : HereWit := (DF 0)
private theorem h575_ok : checkHereWit certSigmaS10Tbl st_358 0 [T,F,F] h575 = true := rfl
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,F,F,F] t576 = true := rfl
private def h578 : HereWit := (DF 2)
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_358 0 [T,F,F,T] h578 = true := rfl
private def t579 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 1 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,F,F,T,F] t579 = true := rfl
private def t580 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,F,F,T,T] t580 = true := rfl
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,F,F,T] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t574 : ShortTree := SN (some h575) t576 t577
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,F,F] t574 = true := checkShortTree_node_of h575_ok t576_ok t577_ok
private def t581 : ShortTree := (PL 1 0)
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,F,T] t581 = true := rfl
private def t572 : ShortTree := SN (some h573) t574 t581
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,F] t572 = true := checkShortTree_node_of h573_ok t574_ok t581_ok
private def t582 : ShortTree := (PL 1 0)
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T,T] t582 = true := rfl
private def t570 : ShortTree := SN (some h571) t572 t582
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_358 0 T [T] t570 = true := checkShortTree_node_of h571_ok t572_ok t582_ok
private def t568 : ShortTree := SN none t569 t570
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_358 0 T [] t568 = true := checkShortTree_node_of rfl t569_ok t570_ok
private theorem st_358_ok : ∃ st mv, certSigmaS10Tbl.get 358 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_358) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 0),(DL 1)])) t568) rfl (checkSigmaMove_freeze_of rfl rfl t568_ok)

private def sl21 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 4),(DL 5)])) (SN none (PL 4 0) (SN (some (DF 7)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 5)) (PL 5 0) (PL 4 0)) (PL 4 0))) PF) PF)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 359 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 361 sl22 = true := rfl

private def st_362 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T]] [] [])] 1)
private def h585 : HereWit := (HS (SW 1282 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h585_ok : checkHereWit certSigmaS10Tbl st_362 2 [F] h585 = true := rfl
private def t586 : ShortTree := (PR 7 0)
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,F] t586 = true := rfl
private def h588 : HereWit := (DF 7)
private theorem h588_ok : checkHereWit certSigmaS10Tbl st_362 2 [T,F] h588 = true := rfl
private def t589 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF))) (PR 7 0)) PF))) PF)
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,T,F] t589 = true := rfl
private def h591 : HereWit := (DF 7)
private theorem h591_ok : checkHereWit certSigmaS10Tbl st_362 2 [T,T,F] h591 = true := rfl
private def h593 : HereWit := (DF 9)
private theorem h593_ok : checkHereWit certSigmaS10Tbl st_362 2 [F,T,T,F] h593 = true := rfl
private def t594 : ShortTree := (PR 7 0)
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,F,T,T,F] t594 = true := rfl
private def h596 : HereWit := (DF 7)
private theorem h596_ok : checkHereWit certSigmaS10Tbl st_362 2 [T,F,T,T,F] h596 = true := rfl
private def h598 : HereWit := (DF 7)
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_362 2 [F,T,F,T,T,F] h598 = true := rfl
private def h600 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h600_ok : checkHereWit certSigmaS10Tbl st_362 2 [F,F,T,F,T,T,F] h600 = true := rfl
private def t601 : ShortTree := PF
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,F,F,T,F,T,T,F] t601 = true := rfl
private def t602 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,F,F,T,F,T,T,F] t602 = true := rfl
private def t599 : ShortTree := SN (some h600) t601 t602
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,F,T,F,T,T,F] t599 = true := checkShortTree_node_of h600_ok t601_ok t602_ok
private def t603 : ShortTree := PF
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,F,T,F,T,T,F] t603 = true := rfl
private def t597 : ShortTree := SN (some h598) t599 t603
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,T,F,T,T,F] t597 = true := checkShortTree_node_of h598_ok t599_ok t603_ok
private def t604 : ShortTree := PF
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,T,F,T,T,F] t604 = true := rfl
private def t595 : ShortTree := SN (some h596) t597 t604
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,F,T,T,F] t595 = true := checkShortTree_node_of h596_ok t597_ok t604_ok
private def t592 : ShortTree := SN (some h593) t594 t595
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,T,T,F] t592 = true := checkShortTree_node_of h593_ok t594_ok t595_ok
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,T,T,F] t605 = true := rfl
private def t590 : ShortTree := SN (some h591) t592 t605
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,T,F] t590 = true := checkShortTree_node_of h591_ok t592_ok t605_ok
private def t587 : ShortTree := SN (some h588) t589 t590
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,F] t587 = true := checkShortTree_node_of h588_ok t589_ok t590_ok
private def t584 : ShortTree := SN (some h585) t586 t587
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F] t584 = true := checkShortTree_node_of h585_ok t586_ok t587_ok
private def h607 : HereWit := (DF 7)
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_362 2 [T] h607 = true := rfl
private def h609 : HereWit := (DF 7)
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_362 2 [F,T] h609 = true := rfl
private def h611 : HereWit := (DF 9)
private theorem h611_ok : checkHereWit certSigmaS10Tbl st_362 2 [F,F,T] h611 = true := rfl
private def t612 : ShortTree := PF
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,F,F,T] t612 = true := rfl
private def h614 : HereWit := (DF 7)
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_362 2 [T,F,F,T] h614 = true := rfl
private def t615 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 547 0 1 0 0 [0,1,3,2,4,7,5,6]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) PF)
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,T,F,F,T] t615 = true := rfl
private def t616 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (PR 7 0))) PF) PF)) PF)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,T,F,F,T] t616 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,F,F,T] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t610 : ShortTree := SN (some h611) t612 t613
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,F,T] t610 = true := checkShortTree_node_of h611_ok t612_ok t613_ok
private def t617 : ShortTree := (PR 7 0)
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,F,T] t617 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t617
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_362 2 F [F,T] t608 = true := checkShortTree_node_of h609_ok t610_ok t617_ok
private def t618 : ShortTree := (PR 7 0)
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T,T] t618 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t618
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_362 2 F [T] t606 = true := checkShortTree_node_of h607_ok t608_ok t618_ok
private def t583 : ShortTree := SN none t584 t606
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_362 2 F [] t583 = true := checkShortTree_node_of rfl t584_ok t606_ok
private theorem st_362_ok : ∃ st mv, certSigmaS10Tbl.get 362 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_362) (mv := MF 2 F (LS (SW 546 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t583) rfl (checkSigmaMove_freeze_of rfl rfl t583_ok)

private def st_363 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 0)
private def t620 : ShortTree := (PR 1 0)
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_363 0 F [F] t620 = true := rfl
private def h622 : HereWit := (DF 0)
private theorem h622_ok : checkHereWit certSigmaS10Tbl st_363 0 [T] h622 = true := rfl
private def h624 : HereWit := (DF 0)
private theorem h624_ok : checkHereWit certSigmaS10Tbl st_363 0 [F,T] h624 = true := rfl
private def h626 : HereWit := (DF 1)
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_363 0 [F,F,T] h626 = true := rfl
private def t627 : ShortTree := PF
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_363 0 F [F,F,F,T] t627 = true := rfl
private def h629 : HereWit := (DF 0)
private theorem h629_ok : checkHereWit certSigmaS10Tbl st_363 0 [T,F,F,T] h629 = true := rfl
private def t630 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_363 0 F [F,T,F,F,T] t630 = true := rfl
private def t631 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_363 0 F [T,T,F,F,T] t631 = true := rfl
private def t628 : ShortTree := SN (some h629) t630 t631
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_363 0 F [T,F,F,T] t628 = true := checkShortTree_node_of h629_ok t630_ok t631_ok
private def t625 : ShortTree := SN (some h626) t627 t628
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_363 0 F [F,F,T] t625 = true := checkShortTree_node_of h626_ok t627_ok t628_ok
private def t632 : ShortTree := (PR 0 0)
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_363 0 F [T,F,T] t632 = true := rfl
private def t623 : ShortTree := SN (some h624) t625 t632
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_363 0 F [F,T] t623 = true := checkShortTree_node_of h624_ok t625_ok t632_ok
private def t633 : ShortTree := (PR 0 0)
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_363 0 F [T,T] t633 = true := rfl
private def t621 : ShortTree := SN (some h622) t623 t633
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_363 0 F [T] t621 = true := checkShortTree_node_of h622_ok t623_ok t633_ok
private def t619 : ShortTree := SN none t620 t621
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_363 0 F [] t619 = true := checkShortTree_node_of rfl t620_ok t621_ok
private theorem st_363_ok : ∃ st mv, certSigmaS10Tbl.get 363 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_363) (mv := MF 0 F (LS (SW 548 0 1 0 0 [0,1,2,3,4,5,6,7])) t619) rfl (checkSigmaMove_freeze_of rfl rfl t619_ok)

private def st_364 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F]] [] [])] 1)
private def h636 : HereWit := (DF 7)
private theorem h636_ok : checkHereWit certSigmaS10Tbl st_364 2 [F] h636 = true := rfl
private def t637 : ShortTree := (PL 7 0)
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_364 2 T [F,F] t637 = true := rfl
private def h639 : HereWit := (DF 9)
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_364 2 [F,T] h639 = true := rfl
private def t640 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HS (SW 550 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (HS (SW 551 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) PF)))
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_364 2 T [F,T,F] t640 = true := rfl
private def t641 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_364 2 T [F,T,T] t641 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_364 2 T [F,T] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t635 : ShortTree := SN (some h636) t637 t638
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_364 2 T [F] t635 = true := checkShortTree_node_of h636_ok t637_ok t638_ok
private def h643 : HereWit := (DF 7)
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_364 2 [T] h643 = true := rfl
private def t644 : ShortTree := (PL 7 0)
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,F] t644 = true := rfl
private def h646 : HereWit := (DF 7)
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_364 2 [T,T] h646 = true := rfl
private def h648 : HereWit := (DF 9)
private theorem h648_ok : checkHereWit certSigmaS10Tbl st_364 2 [T,T,F] h648 = true := rfl
private def h650 : HereWit := (DF 7)
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_364 2 [T,T,F,F] h650 = true := rfl
private def t651 : ShortTree := PF
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,F] t651 = true := rfl
private def h653 : HereWit := (DF 7)
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_364 2 [T,T,F,F,T] h653 = true := rfl
private def t654 : ShortTree := (PL 7 0)
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,F] t654 = true := rfl
private def h656 : HereWit := (DF 7)
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_364 2 [T,T,F,F,T,T] h656 = true := rfl
private def h658 : HereWit := (DF 7)
private theorem h658_ok : checkHereWit certSigmaS10Tbl st_364 2 [T,T,F,F,T,T,F] h658 = true := rfl
private def h660 : HereWit := (DF 7)
private theorem h660_ok : checkHereWit certSigmaS10Tbl st_364 2 [T,T,F,F,T,T,F,F] h660 = true := rfl
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,T,F,F,F] t661 = true := rfl
private def t662 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])))) PF) PF)
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,T,F,F,T] t662 = true := rfl
private def t659 : ShortTree := SN (some h660) t661 t662
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,T,F,F] t659 = true := checkShortTree_node_of h660_ok t661_ok t662_ok
private def t663 : ShortTree := PF
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,T,F,T] t663 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t663
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,T,F] t657 = true := checkShortTree_node_of h658_ok t659_ok t663_ok
private def t664 : ShortTree := PF
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,T,T] t664 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t664
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t664_ok
private def t652 : ShortTree := SN (some h653) t654 t655
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F,T] t652 = true := checkShortTree_node_of h653_ok t654_ok t655_ok
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F,T] t665 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t665
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,F] t647 = true := checkShortTree_node_of h648_ok t649_ok t665_ok
private def t666 : ShortTree := PF
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T,T] t666 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t666
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t666_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_364 2 T [T] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def t634 : ShortTree := SN none t635 t642
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_364 2 T [] t634 = true := checkShortTree_node_of rfl t635_ok t642_ok
private theorem st_364_ok : ∃ st mv, certSigmaS10Tbl.get 364 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_364) (mv := MF 2 T (LS (SW 549 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t634) rfl (checkSigmaMove_freeze_of rfl rfl t634_ok)

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 365 sl23 = true := rfl

private def st_366 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] [])] 1)
private def h669 : HereWit := (DF 7)
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_366 2 [F] h669 = true := rfl
private def t670 : ShortTree := (PR 7 0)
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,F] t670 = true := rfl
private def h672 : HereWit := (DF 7)
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_366 2 [T,F] h672 = true := rfl
private def t673 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 9))) PF))) (PR 7 0)) PF))) PF)
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,T,F] t673 = true := rfl
private def h675 : HereWit := (DF 7)
private theorem h675_ok : checkHereWit certSigmaS10Tbl st_366 2 [T,T,F] h675 = true := rfl
private def h677 : HereWit := (DF 7)
private theorem h677_ok : checkHereWit certSigmaS10Tbl st_366 2 [F,T,T,F] h677 = true := rfl
private def t678 : ShortTree := (PR 7 0)
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,F,T,T,F] t678 = true := rfl
private def h680 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h680_ok : checkHereWit certSigmaS10Tbl st_366 2 [T,F,T,T,F] h680 = true := rfl
private def h682 : HereWit := (DF 7)
private theorem h682_ok : checkHereWit certSigmaS10Tbl st_366 2 [F,T,F,T,T,F] h682 = true := rfl
private def h684 : HereWit := (DF 7)
private theorem h684_ok : checkHereWit certSigmaS10Tbl st_366 2 [F,F,T,F,T,T,F] h684 = true := rfl
private def t685 : ShortTree := PF
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,F,F,T,F,T,T,F] t685 = true := rfl
private def h687 : HereWit := (DF 7)
private theorem h687_ok : checkHereWit certSigmaS10Tbl st_366 2 [T,F,F,T,F,T,T,F] h687 = true := rfl
private def t688 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF)
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,T,F,F,T,F,T,T,F] t688 = true := rfl
private def t689 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)) PF)
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,T,F,F,T,F,T,T,F] t689 = true := rfl
private def t686 : ShortTree := SN (some h687) t688 t689
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,F,F,T,F,T,T,F] t686 = true := checkShortTree_node_of h687_ok t688_ok t689_ok
private def t683 : ShortTree := SN (some h684) t685 t686
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,F,T,F,T,T,F] t683 = true := checkShortTree_node_of h684_ok t685_ok t686_ok
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,F,T,F,T,T,F] t690 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t690
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,T,F,T,T,F] t681 = true := checkShortTree_node_of h682_ok t683_ok t690_ok
private def t691 : ShortTree := PF
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,T,F,T,T,F] t691 = true := rfl
private def t679 : ShortTree := SN (some h680) t681 t691
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,F,T,T,F] t679 = true := checkShortTree_node_of h680_ok t681_ok t691_ok
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F,T,T,F] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,T,T,F] t692 = true := rfl
private def t674 : ShortTree := SN (some h675) t676 t692
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,T,F] t674 = true := checkShortTree_node_of h675_ok t676_ok t692_ok
private def t671 : ShortTree := SN (some h672) t673 t674
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T,F] t671 = true := checkShortTree_node_of h672_ok t673_ok t674_ok
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_366 2 F [F] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t693 : ShortTree := (PR 7 0)
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_366 2 F [T] t693 = true := rfl
private def t667 : ShortTree := SN none t668 t693
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_366 2 F [] t667 = true := checkShortTree_node_of rfl t668_ok t693_ok
private theorem st_366_ok : ∃ st mv, certSigmaS10Tbl.get 366 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_366) (mv := MF 2 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t667) rfl (checkSigmaMove_freeze_of rfl rfl t667_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 367 sl24 = true := rfl

private def st_369 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T]] [] [])] 1)
private def h696 : HereWit := (DF 7)
private theorem h696_ok : checkHereWit certSigmaS10Tbl st_369 2 [F] h696 = true := rfl
private def t697 : ShortTree := (PR 7 0)
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,F] t697 = true := rfl
private def h699 : HereWit := (DF 7)
private theorem h699_ok : checkHereWit certSigmaS10Tbl st_369 2 [T,F] h699 = true := rfl
private def t700 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF))) (PR 7 0)) PF))) PF)
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,T,F] t700 = true := rfl
private def h702 : HereWit := (DF 7)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_369 2 [T,T,F] h702 = true := rfl
private def h704 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h704_ok : checkHereWit certSigmaS10Tbl st_369 2 [F,T,T,F] h704 = true := rfl
private def t705 : ShortTree := (PR 7 0)
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,F,T,T,F] t705 = true := rfl
private def h707 : HereWit := (DF 7)
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_369 2 [T,F,T,T,F] h707 = true := rfl
private def h709 : HereWit := (DF 7)
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_369 2 [F,T,F,T,T,F] h709 = true := rfl
private def h711 : HereWit := (DF 7)
private theorem h711_ok : checkHereWit certSigmaS10Tbl st_369 2 [F,F,T,F,T,T,F] h711 = true := rfl
private def t712 : ShortTree := PF
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,F,F,T,F,T,T,F] t712 = true := rfl
private def h714 : HereWit := (DF 7)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_369 2 [T,F,F,T,F,T,T,F] h714 = true := rfl
private def t715 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF)
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,T,F,F,T,F,T,T,F] t715 = true := rfl
private def t716 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF)
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,T,F,F,T,F,T,T,F] t716 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t716
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,F,F,T,F,T,T,F] t713 = true := checkShortTree_node_of h714_ok t715_ok t716_ok
private def t710 : ShortTree := SN (some h711) t712 t713
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,F,T,F,T,T,F] t710 = true := checkShortTree_node_of h711_ok t712_ok t713_ok
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,F,T,F,T,T,F] t717 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t717
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,T,F,T,T,F] t708 = true := checkShortTree_node_of h709_ok t710_ok t717_ok
private def t718 : ShortTree := PF
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,T,F,T,T,F] t718 = true := rfl
private def t706 : ShortTree := SN (some h707) t708 t718
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,F,T,T,F] t706 = true := checkShortTree_node_of h707_ok t708_ok t718_ok
private def t703 : ShortTree := SN (some h704) t705 t706
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F,T,T,F] t703 = true := checkShortTree_node_of h704_ok t705_ok t706_ok
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,T,T,F] t719 = true := rfl
private def t701 : ShortTree := SN (some h702) t703 t719
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,T,F] t701 = true := checkShortTree_node_of h702_ok t703_ok t719_ok
private def t698 : ShortTree := SN (some h699) t700 t701
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T,F] t698 = true := checkShortTree_node_of h699_ok t700_ok t701_ok
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_369 2 F [F] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t720 : ShortTree := (PR 7 0)
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_369 2 F [T] t720 = true := rfl
private def t694 : ShortTree := SN none t695 t720
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_369 2 F [] t694 = true := checkShortTree_node_of rfl t695_ok t720_ok
private theorem st_369_ok : ∃ st mv, certSigmaS10Tbl.get 369 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_369) (mv := MF 2 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t694) rfl (checkSigmaMove_freeze_of rfl rfl t694_ok)

private def sl25 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 370 sl25 = true := rfl

private def st_371 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F]] [] [])] 1)
private def t722 : ShortTree := (PL 7 0)
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_371 2 T [F] t722 = true := rfl
private def h724 : HereWit := (DF 7)
private theorem h724_ok : checkHereWit certSigmaS10Tbl st_371 2 [T] h724 = true := rfl
private def t725 : ShortTree := (PL 7 0)
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,F] t725 = true := rfl
private def h727 : HereWit := (DF 7)
private theorem h727_ok : checkHereWit certSigmaS10Tbl st_371 2 [T,T] h727 = true := rfl
private def h729 : HereWit := (DF 7)
private theorem h729_ok : checkHereWit certSigmaS10Tbl st_371 2 [T,T,F] h729 = true := rfl
private def h731 : HereWit := (DF 7)
private theorem h731_ok : checkHereWit certSigmaS10Tbl st_371 2 [T,T,F,F] h731 = true := rfl
private def t732 : ShortTree := PF
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,F,F,F] t732 = true := rfl
private def h734 : HereWit := (DF 7)
private theorem h734_ok : checkHereWit certSigmaS10Tbl st_371 2 [T,T,F,F,T] h734 = true := rfl
private def t735 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF) PF)))
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,F,F,T,F] t735 = true := rfl
private def t736 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,F,F,T,T] t736 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t736
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,F,F,T] t733 = true := checkShortTree_node_of h734_ok t735_ok t736_ok
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,F,F] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t737 : ShortTree := PF
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,F,T] t737 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t737
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,F] t728 = true := checkShortTree_node_of h729_ok t730_ok t737_ok
private def t738 : ShortTree := PF
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T,T] t738 = true := rfl
private def t726 : ShortTree := SN (some h727) t728 t738
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T,T] t726 = true := checkShortTree_node_of h727_ok t728_ok t738_ok
private def t723 : ShortTree := SN (some h724) t725 t726
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_371 2 T [T] t723 = true := checkShortTree_node_of h724_ok t725_ok t726_ok
private def t721 : ShortTree := SN none t722 t723
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_371 2 T [] t721 = true := checkShortTree_node_of rfl t722_ok t723_ok
private theorem st_371_ok : ∃ st mv, certSigmaS10Tbl.get 371 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_371) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t721) rfl (checkSigmaMove_freeze_of rfl rfl t721_ok)

private def sl26 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 372 sl26 = true := rfl

private def st_373 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T]] [] [])] 1)
private def t740 : ShortTree := (PL 7 0)
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_373 2 T [F] t740 = true := rfl
private def h742 : HereWit := (DF 7)
private theorem h742_ok : checkHereWit certSigmaS10Tbl st_373 2 [T] h742 = true := rfl
private def h744 : HereWit := (DF 7)
private theorem h744_ok : checkHereWit certSigmaS10Tbl st_373 2 [T,F] h744 = true := rfl
private def h746 : HereWit := (DF 7)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_373 2 [T,F,F] h746 = true := rfl
private def t747 : ShortTree := PF
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,F,F] t747 = true := rfl
private def h749 : HereWit := (DF 7)
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_373 2 [T,F,F,T] h749 = true := rfl
private def h751 : HereWit := (DF 7)
private theorem h751_ok : checkHereWit certSigmaS10Tbl st_373 2 [T,F,F,T,F] h751 = true := rfl
private def t752 : ShortTree := (PL 7 0)
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,F,T,F,F] t752 = true := rfl
private def t753 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,F,T,F,T] t753 = true := rfl
private def t750 : ShortTree := SN (some h751) t752 t753
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,F,T,F] t750 = true := checkShortTree_node_of h751_ok t752_ok t753_ok
private def t754 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,F,T,T] t754 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t754
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,F,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t754_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,F] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t755 : ShortTree := (PL 7 0)
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F,T] t755 = true := rfl
private def t743 : ShortTree := SN (some h744) t745 t755
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,F] t743 = true := checkShortTree_node_of h744_ok t745_ok t755_ok
private def t756 : ShortTree := (PL 7 0)
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T,T] t756 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t756
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_373 2 T [T] t741 = true := checkShortTree_node_of h742_ok t743_ok t756_ok
private def t739 : ShortTree := SN none t740 t741
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_373 2 T [] t739 = true := checkShortTree_node_of rfl t740_ok t741_ok
private theorem st_373_ok : ∃ st mv, certSigmaS10Tbl.get 373 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_373) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t739) rfl (checkSigmaMove_freeze_of rfl rfl t739_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 374 sl27 = true := rfl

private def st_375 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] [])] 1)
private def h759 : HereWit := (DF 7)
private theorem h759_ok : checkHereWit certSigmaS10Tbl st_375 2 [F] h759 = true := rfl
private def h761 : HereWit := (DF 7)
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_375 2 [F,F] h761 = true := rfl
private def t762 : ShortTree := PF
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,F] t762 = true := rfl
private def h764 : HereWit := (DF 7)
private theorem h764_ok : checkHereWit certSigmaS10Tbl st_375 2 [F,F,T] h764 = true := rfl
private def h766 : HereWit := (DF 7)
private theorem h766_ok : checkHereWit certSigmaS10Tbl st_375 2 [F,F,T,F] h766 = true := rfl
private def t767 : ShortTree := (PL 7 0)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,T,F,F] t767 = true := rfl
private def h769 : HereWit := (DF 7)
private theorem h769_ok : checkHereWit certSigmaS10Tbl st_375 2 [F,F,T,F,T] h769 = true := rfl
private def t770 : ShortTree := PF
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,T,F,T,F] t770 = true := rfl
private def t771 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF)
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,T,F,T,T] t771 = true := rfl
private def t768 : ShortTree := SN (some h769) t770 t771
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,T,F,T] t768 = true := checkShortTree_node_of h769_ok t770_ok t771_ok
private def t765 : ShortTree := SN (some h766) t767 t768
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,T,F] t765 = true := checkShortTree_node_of h766_ok t767_ok t768_ok
private def t772 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)) PF) PF)
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,T,T] t772 = true := rfl
private def t763 : ShortTree := SN (some h764) t765 t772
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F,T] t763 = true := checkShortTree_node_of h764_ok t765_ok t772_ok
private def t760 : ShortTree := SN (some h761) t762 t763
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,F] t760 = true := checkShortTree_node_of h761_ok t762_ok t763_ok
private def t773 : ShortTree := (PL 7 0)
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F,T] t773 = true := rfl
private def t758 : ShortTree := SN (some h759) t760 t773
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_375 2 T [F] t758 = true := checkShortTree_node_of h759_ok t760_ok t773_ok
private def t774 : ShortTree := (PL 7 0)
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_375 2 T [T] t774 = true := rfl
private def t757 : ShortTree := SN none t758 t774
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_375 2 T [] t757 = true := checkShortTree_node_of rfl t758_ok t774_ok
private theorem st_375_ok : ∃ st mv, certSigmaS10Tbl.get 375 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_375) (mv := MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t757) rfl (checkSigmaMove_freeze_of rfl rfl t757_ok)

private def st_376 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [] [])] 1)
private def t775 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_376 1 T [] t775 = true := rfl
private theorem st_376_ok : ∃ st mv, certSigmaS10Tbl.get 376 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_376) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t775) rfl (checkSigmaMove_freeze_of rfl rfl t775_ok)

private def st_377 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F]] [] [])] 1)
private def t776 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_377 1 T [] t776 = true := rfl
private theorem st_377_ok : ∃ st mv, certSigmaS10Tbl.get 377 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_377) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t776) rfl (checkSigmaMove_freeze_of rfl rfl t776_ok)

private def st_378 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [])] 1)
private def t777 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_378 1 T [] t777 = true := rfl
private theorem st_378_ok : ∃ st mv, certSigmaS10Tbl.get 378 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_378) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t777) rfl (checkSigmaMove_freeze_of rfl rfl t777_ok)

private def st_379 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [] [])] 1)
private def t779 : ShortTree := (PL 4 0)
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_379 1 T [F] t779 = true := rfl
private def h781 : HereWit := (DF 4)
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_379 1 [T] h781 = true := rfl
private def h783 : HereWit := (DF 4)
private theorem h783_ok : checkHereWit certSigmaS10Tbl st_379 1 [T,F] h783 = true := rfl
private def t784 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)))
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_379 1 T [T,F,F] t784 = true := rfl
private def t785 : ShortTree := (PL 4 0)
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_379 1 T [T,F,T] t785 = true := rfl
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_379 1 T [T,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t786 : ShortTree := (PL 4 0)
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_379 1 T [T,T] t786 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t786
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_379 1 T [T] t780 = true := checkShortTree_node_of h781_ok t782_ok t786_ok
private def t778 : ShortTree := SN none t779 t780
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_379 1 T [] t778 = true := checkShortTree_node_of rfl t779_ok t780_ok
private theorem st_379_ok : ∃ st mv, certSigmaS10Tbl.get 379 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_379) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t778) rfl (checkSigmaMove_freeze_of rfl rfl t778_ok)

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 380 sl28 = true := rfl

private def st_381 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T]] [] [])] 1)
private def t788 : ShortTree := (PR 4 0)
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_381 1 F [F] t788 = true := rfl
private def h790 : HereWit := (DF 4)
private theorem h790_ok : checkHereWit certSigmaS10Tbl st_381 1 [T] h790 = true := rfl
private def h792 : HereWit := (DF 4)
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_381 1 [F,T] h792 = true := rfl
private def t793 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0)))
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_381 1 F [F,F,T] t793 = true := rfl
private def t794 : ShortTree := (PR 4 0)
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_381 1 F [T,F,T] t794 = true := rfl
private def t791 : ShortTree := SN (some h792) t793 t794
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_381 1 F [F,T] t791 = true := checkShortTree_node_of h792_ok t793_ok t794_ok
private def t795 : ShortTree := (PR 4 0)
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_381 1 F [T,T] t795 = true := rfl
private def t789 : ShortTree := SN (some h790) t791 t795
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_381 1 F [T] t789 = true := checkShortTree_node_of h790_ok t791_ok t795_ok
private def t787 : ShortTree := SN none t788 t789
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_381 1 F [] t787 = true := checkShortTree_node_of rfl t788_ok t789_ok
private theorem st_381_ok : ∃ st mv, certSigmaS10Tbl.get 381 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_381) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t787) rfl (checkSigmaMove_freeze_of rfl rfl t787_ok)

private def st_382 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F]] [] [])] 1)
private def t797 : ShortTree := (PR 4 0)
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_382 1 F [F] t797 = true := rfl
private def h799 : HereWit := (DF 4)
private theorem h799_ok : checkHereWit certSigmaS10Tbl st_382 1 [T] h799 = true := rfl
private def h801 : HereWit := (DF 4)
private theorem h801_ok : checkHereWit certSigmaS10Tbl st_382 1 [F,T] h801 = true := rfl
private def t802 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0)))
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_382 1 F [F,F,T] t802 = true := rfl
private def t803 : ShortTree := (PR 4 0)
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_382 1 F [T,F,T] t803 = true := rfl
private def t800 : ShortTree := SN (some h801) t802 t803
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_382 1 F [F,T] t800 = true := checkShortTree_node_of h801_ok t802_ok t803_ok
private def t804 : ShortTree := (PR 4 0)
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_382 1 F [T,T] t804 = true := rfl
private def t798 : ShortTree := SN (some h799) t800 t804
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_382 1 F [T] t798 = true := checkShortTree_node_of h799_ok t800_ok t804_ok
private def t796 : ShortTree := SN none t797 t798
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_382 1 F [] t796 = true := checkShortTree_node_of rfl t797_ok t798_ok
private theorem st_382_ok : ∃ st mv, certSigmaS10Tbl.get 382 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_382) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t796) rfl (checkSigmaMove_freeze_of rfl rfl t796_ok)

private def st_383 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F]] [] [])] 1)
private def t806 : ShortTree := (PR 4 0)
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_383 1 F [F] t806 = true := rfl
private def h808 : HereWit := (DF 4)
private theorem h808_ok : checkHereWit certSigmaS10Tbl st_383 1 [T] h808 = true := rfl
private def h810 : HereWit := (DF 4)
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_383 1 [F,T] h810 = true := rfl
private def t811 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0)))
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_383 1 F [F,F,T] t811 = true := rfl
private def t812 : ShortTree := (PR 4 0)
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_383 1 F [T,F,T] t812 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_383 1 F [F,T] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t813 : ShortTree := (PR 4 0)
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_383 1 F [T,T] t813 = true := rfl
private def t807 : ShortTree := SN (some h808) t809 t813
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_383 1 F [T] t807 = true := checkShortTree_node_of h808_ok t809_ok t813_ok
private def t805 : ShortTree := SN none t806 t807
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_383 1 F [] t805 = true := checkShortTree_node_of rfl t806_ok t807_ok
private theorem st_383_ok : ∃ st mv, certSigmaS10Tbl.get 383 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_383) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t805) rfl (checkSigmaMove_freeze_of rfl rfl t805_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 384 sl29 = true := rfl

private def st_385 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [])] 1)
private def t814 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 553 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0)))
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_385 1 F [] t814 = true := rfl
private theorem st_385_ok : ∃ st mv, certSigmaS10Tbl.get 385 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_385) (mv := MF 1 F (LS (SW 552 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t814) rfl (checkSigmaMove_freeze_of rfl rfl t814_ok)

private def sl30 : List SigmaMove := [
  (MF 0 T (LS (SW 554 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 386 sl30 = true := rfl

private def st_387 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T]] [] [])] 1)
private def h817 : HereWit := (DF 4)
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_387 1 [F] h817 = true := rfl
private def h819 : HereWit := (DF 4)
private theorem h819_ok : checkHereWit certSigmaS10Tbl st_387 1 [F,F] h819 = true := rfl
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,F] t820 = true := rfl
private def h822 : HereWit := (DF 4)
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_387 1 [F,F,T] h822 = true := rfl
private def h824 : HereWit := (DF 4)
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_387 1 [F,F,T,F] h824 = true := rfl
private def h826 : HereWit := (DF 4)
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_387 1 [F,F,T,F,F] h826 = true := rfl
private def t827 : ShortTree := PF
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,F,F,F] t827 = true := rfl
private def h829 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h829_ok : checkHereWit certSigmaS10Tbl st_387 1 [F,F,T,F,F,T] h829 = true := rfl
private def t830 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF)))
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,F,F,T,F] t830 = true := rfl
private def t831 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,F,F,T,T] t831 = true := rfl
private def t828 : ShortTree := SN (some h829) t830 t831
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,F,F,T] t828 = true := checkShortTree_node_of h829_ok t830_ok t831_ok
private def t825 : ShortTree := SN (some h826) t827 t828
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,F,F] t825 = true := checkShortTree_node_of h826_ok t827_ok t828_ok
private def t832 : ShortTree := (PL 4 0)
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,F,T] t832 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t832
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,F] t823 = true := checkShortTree_node_of h824_ok t825_ok t832_ok
private def t833 : ShortTree := (PL 4 0)
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T,T] t833 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t833
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F,T] t821 = true := checkShortTree_node_of h822_ok t823_ok t833_ok
private def t818 : ShortTree := SN (some h819) t820 t821
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,F] t818 = true := checkShortTree_node_of h819_ok t820_ok t821_ok
private def t834 : ShortTree := (PL 4 0)
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F,T] t834 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t834
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_387 1 T [F] t816 = true := checkShortTree_node_of h817_ok t818_ok t834_ok
private def t835 : ShortTree := (PL 4 0)
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_387 1 T [T] t835 = true := rfl
private def t815 : ShortTree := SN none t816 t835
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_387 1 T [] t815 = true := checkShortTree_node_of rfl t816_ok t835_ok
private theorem st_387_ok : ∃ st mv, certSigmaS10Tbl.get 387 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_387) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t815) rfl (checkSigmaMove_freeze_of rfl rfl t815_ok)

private def st_388 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F]] [] [])] 1)
private def h838 : HereWit := (DF 4)
private theorem h838_ok : checkHereWit certSigmaS10Tbl st_388 1 [F] h838 = true := rfl
private def t839 : ShortTree := (PL 4 0)
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,F] t839 = true := rfl
private def h841 : HereWit := (DF 4)
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_388 1 [F,T] h841 = true := rfl
private def h843 : HereWit := (DF 4)
private theorem h843_ok : checkHereWit certSigmaS10Tbl st_388 1 [F,T,F] h843 = true := rfl
private def h845 : HereWit := (DF 4)
private theorem h845_ok : checkHereWit certSigmaS10Tbl st_388 1 [F,T,F,F] h845 = true := rfl
private def t846 : ShortTree := PF
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,F,F,F] t846 = true := rfl
private def h848 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h848_ok : checkHereWit certSigmaS10Tbl st_388 1 [F,T,F,F,T] h848 = true := rfl
private def t849 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,F,F,T,F] t849 = true := rfl
private def t850 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,F,F,T,T] t850 = true := rfl
private def t847 : ShortTree := SN (some h848) t849 t850
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,F,F,T] t847 = true := checkShortTree_node_of h848_ok t849_ok t850_ok
private def t844 : ShortTree := SN (some h845) t846 t847
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,F,F] t844 = true := checkShortTree_node_of h845_ok t846_ok t847_ok
private def t851 : ShortTree := (PL 4 0)
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,F,T] t851 = true := rfl
private def t842 : ShortTree := SN (some h843) t844 t851
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,F] t842 = true := checkShortTree_node_of h843_ok t844_ok t851_ok
private def t852 : ShortTree := (PL 4 0)
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T,T] t852 = true := rfl
private def t840 : ShortTree := SN (some h841) t842 t852
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F,T] t840 = true := checkShortTree_node_of h841_ok t842_ok t852_ok
private def t837 : ShortTree := SN (some h838) t839 t840
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_388 1 T [F] t837 = true := checkShortTree_node_of h838_ok t839_ok t840_ok
private def t853 : ShortTree := (PL 4 0)
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_388 1 T [T] t853 = true := rfl
private def t836 : ShortTree := SN none t837 t853
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_388 1 T [] t836 = true := checkShortTree_node_of rfl t837_ok t853_ok
private theorem st_388_ok : ∃ st mv, certSigmaS10Tbl.get 388 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_388) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t836) rfl (checkSigmaMove_freeze_of rfl rfl t836_ok)

private def st_389 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [] [])] 1)
private def t855 : ShortTree := (PR 4 0)
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_389 1 F [F] t855 = true := rfl
private def h857 : HereWit := (DF 4)
private theorem h857_ok : checkHereWit certSigmaS10Tbl st_389 1 [T] h857 = true := rfl
private def h859 : HereWit := (DF 4)
private theorem h859_ok : checkHereWit certSigmaS10Tbl st_389 1 [F,T] h859 = true := rfl
private def h861 : HereWit := (DF 4)
private theorem h861_ok : checkHereWit certSigmaS10Tbl st_389 1 [F,F,T] h861 = true := rfl
private def t862 : ShortTree := PF
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_389 1 F [F,F,F,T] t862 = true := rfl
private def h864 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h864_ok : checkHereWit certSigmaS10Tbl st_389 1 [T,F,F,T] h864 = true := rfl
private def t865 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_389 1 F [F,T,F,F,T] t865 = true := rfl
private def t866 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_389 1 F [T,T,F,F,T] t866 = true := rfl
private def t863 : ShortTree := SN (some h864) t865 t866
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_389 1 F [T,F,F,T] t863 = true := checkShortTree_node_of h864_ok t865_ok t866_ok
private def t860 : ShortTree := SN (some h861) t862 t863
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_389 1 F [F,F,T] t860 = true := checkShortTree_node_of h861_ok t862_ok t863_ok
private def t867 : ShortTree := (PR 4 0)
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_389 1 F [T,F,T] t867 = true := rfl
private def t858 : ShortTree := SN (some h859) t860 t867
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_389 1 F [F,T] t858 = true := checkShortTree_node_of h859_ok t860_ok t867_ok
private def t868 : ShortTree := (PR 4 0)
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_389 1 F [T,T] t868 = true := rfl
private def t856 : ShortTree := SN (some h857) t858 t868
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_389 1 F [T] t856 = true := checkShortTree_node_of h857_ok t858_ok t868_ok
private def t854 : ShortTree := SN none t855 t856
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_389 1 F [] t854 = true := checkShortTree_node_of rfl t855_ok t856_ok
private theorem st_389_ok : ∃ st mv, certSigmaS10Tbl.get 389 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_389) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t854) rfl (checkSigmaMove_freeze_of rfl rfl t854_ok)

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 390 sl31 = true := rfl

private def st_392 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T]] [] [])] 1)
private def t870 : ShortTree := (PR 4 0)
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_392 1 F [F] t870 = true := rfl
private def h872 : HereWit := (DF 4)
private theorem h872_ok : checkHereWit certSigmaS10Tbl st_392 1 [T] h872 = true := rfl
private def h874 : HereWit := (DF 4)
private theorem h874_ok : checkHereWit certSigmaS10Tbl st_392 1 [F,T] h874 = true := rfl
private def h876 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h876_ok : checkHereWit certSigmaS10Tbl st_392 1 [F,F,T] h876 = true := rfl
private def t877 : ShortTree := PF
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_392 1 F [F,F,F,T] t877 = true := rfl
private def h879 : HereWit := (DF 4)
private theorem h879_ok : checkHereWit certSigmaS10Tbl st_392 1 [T,F,F,T] h879 = true := rfl
private def t880 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_392 1 F [F,T,F,F,T] t880 = true := rfl
private def t881 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_392 1 F [T,T,F,F,T] t881 = true := rfl
private def t878 : ShortTree := SN (some h879) t880 t881
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_392 1 F [T,F,F,T] t878 = true := checkShortTree_node_of h879_ok t880_ok t881_ok
private def t875 : ShortTree := SN (some h876) t877 t878
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_392 1 F [F,F,T] t875 = true := checkShortTree_node_of h876_ok t877_ok t878_ok
private def t882 : ShortTree := (PR 4 0)
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_392 1 F [T,F,T] t882 = true := rfl
private def t873 : ShortTree := SN (some h874) t875 t882
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_392 1 F [F,T] t873 = true := checkShortTree_node_of h874_ok t875_ok t882_ok
private def t883 : ShortTree := (PR 4 0)
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_392 1 F [T,T] t883 = true := rfl
private def t871 : ShortTree := SN (some h872) t873 t883
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_392 1 F [T] t871 = true := checkShortTree_node_of h872_ok t873_ok t883_ok
private def t869 : ShortTree := SN none t870 t871
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_392 1 F [] t869 = true := checkShortTree_node_of rfl t870_ok t871_ok
private theorem st_392_ok : ∃ st mv, certSigmaS10Tbl.get 392 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_392) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t869) rfl (checkSigmaMove_freeze_of rfl rfl t869_ok)

private def st_393 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [] [])] 1)
private def t885 : ShortTree := (PR 4 0)
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_393 1 F [F] t885 = true := rfl
private def h887 : HereWit := (DF 4)
private theorem h887_ok : checkHereWit certSigmaS10Tbl st_393 1 [T] h887 = true := rfl
private def h889 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h889_ok : checkHereWit certSigmaS10Tbl st_393 1 [F,T] h889 = true := rfl
private def h891 : HereWit := (DF 4)
private theorem h891_ok : checkHereWit certSigmaS10Tbl st_393 1 [F,F,T] h891 = true := rfl
private def t892 : ShortTree := PF
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_393 1 F [F,F,F,T] t892 = true := rfl
private def h894 : HereWit := (DF 4)
private theorem h894_ok : checkHereWit certSigmaS10Tbl st_393 1 [T,F,F,T] h894 = true := rfl
private def t895 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_393 1 F [F,T,F,F,T] t895 = true := rfl
private def t896 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_393 1 F [T,T,F,F,T] t896 = true := rfl
private def t893 : ShortTree := SN (some h894) t895 t896
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_393 1 F [T,F,F,T] t893 = true := checkShortTree_node_of h894_ok t895_ok t896_ok
private def t890 : ShortTree := SN (some h891) t892 t893
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_393 1 F [F,F,T] t890 = true := checkShortTree_node_of h891_ok t892_ok t893_ok
private def t897 : ShortTree := (PR 4 0)
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_393 1 F [T,F,T] t897 = true := rfl
private def t888 : ShortTree := SN (some h889) t890 t897
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_393 1 F [F,T] t888 = true := checkShortTree_node_of h889_ok t890_ok t897_ok
private def t898 : ShortTree := (PR 4 0)
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_393 1 F [T,T] t898 = true := rfl
private def t886 : ShortTree := SN (some h887) t888 t898
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_393 1 F [T] t886 = true := checkShortTree_node_of h887_ok t888_ok t898_ok
private def t884 : ShortTree := SN none t885 t886
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_393 1 F [] t884 = true := checkShortTree_node_of rfl t885_ok t886_ok
private theorem st_393_ok : ∃ st mv, certSigmaS10Tbl.get 393 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_393) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t884) rfl (checkSigmaMove_freeze_of rfl rfl t884_ok)

private def st_394 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [])] 1)
private def t900 : ShortTree := (PR 4 0)
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_394 1 F [F] t900 = true := rfl
private def h902 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h902_ok : checkHereWit certSigmaS10Tbl st_394 1 [T] h902 = true := rfl
private def h904 : HereWit := (DF 4)
private theorem h904_ok : checkHereWit certSigmaS10Tbl st_394 1 [F,T] h904 = true := rfl
private def h906 : HereWit := (DF 4)
private theorem h906_ok : checkHereWit certSigmaS10Tbl st_394 1 [F,F,T] h906 = true := rfl
private def t907 : ShortTree := PF
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_394 1 F [F,F,F,T] t907 = true := rfl
private def h909 : HereWit := (DF 4)
private theorem h909_ok : checkHereWit certSigmaS10Tbl st_394 1 [T,F,F,T] h909 = true := rfl
private def t910 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_394 1 F [F,T,F,F,T] t910 = true := rfl
private def t911 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_394 1 F [T,T,F,F,T] t911 = true := rfl
private def t908 : ShortTree := SN (some h909) t910 t911
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_394 1 F [T,F,F,T] t908 = true := checkShortTree_node_of h909_ok t910_ok t911_ok
private def t905 : ShortTree := SN (some h906) t907 t908
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_394 1 F [F,F,T] t905 = true := checkShortTree_node_of h906_ok t907_ok t908_ok
private def t912 : ShortTree := (PR 4 0)
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_394 1 F [T,F,T] t912 = true := rfl
private def t903 : ShortTree := SN (some h904) t905 t912
private theorem t903_ok : checkShortTree certSigmaS10Tbl st_394 1 F [F,T] t903 = true := checkShortTree_node_of h904_ok t905_ok t912_ok
private def t913 : ShortTree := (PR 4 0)
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_394 1 F [T,T] t913 = true := rfl
private def t901 : ShortTree := SN (some h902) t903 t913
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_394 1 F [T] t901 = true := checkShortTree_node_of h902_ok t903_ok t913_ok
private def t899 : ShortTree := SN none t900 t901
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_394 1 F [] t899 = true := checkShortTree_node_of rfl t900_ok t901_ok
private theorem st_394_ok : ∃ st mv, certSigmaS10Tbl.get 394 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_394) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t899) rfl (checkSigmaMove_freeze_of rfl rfl t899_ok)

private def sl32 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 395 sl32 = true := rfl

private def st_397 : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T] [T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def lst_397 : SState := ⟨st_397.frags, setBit4 st_397.lmask 2⟩
private def d914_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d914_tl_ok : checkDesubChildren certSigmaS10Tbl lst_397 A0 0 T 6 d914_tl = true := rfl
private def d915 : DesubTree := (DL 0)
private theorem d915_ok : checkDesubTree certSigmaS10Tbl lst_397 (A0.setS 0 5) d915 = true := rfl
private def d914_l5 : List DesubTree := d915 :: d914_tl
private theorem d914_l5_ok : checkDesubChildren certSigmaS10Tbl lst_397 A0 0 T 5 d914_l5 = true := checkDesubChildren_cons_of d915_ok d914_tl_ok
private def d916 : DesubTree := (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d916_ok : checkDesubTree certSigmaS10Tbl lst_397 (A0.setS 0 4) d916 = true := rfl
private def d914_l4 : List DesubTree := d916 :: d914_l5
private theorem d914_l4_ok : checkDesubChildren certSigmaS10Tbl lst_397 A0 0 T 4 d914_l4 = true := checkDesubChildren_cons_of d916_ok d914_l5_ok
private def d917 : DesubTree := (DL 0)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl lst_397 (A0.setS 0 3) d917 = true := rfl
private def d914_l3 : List DesubTree := d917 :: d914_l4
private theorem d914_l3_ok : checkDesubChildren certSigmaS10Tbl lst_397 A0 0 T 3 d914_l3 = true := checkDesubChildren_cons_of d917_ok d914_l4_ok
private def d918 : DesubTree := (DL 0)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl lst_397 (A0.setS 0 2) d918 = true := rfl
private def d914_l2 : List DesubTree := d918 :: d914_l3
private theorem d914_l2_ok : checkDesubChildren certSigmaS10Tbl lst_397 A0 0 T 2 d914_l2 = true := checkDesubChildren_cons_of d918_ok d914_l3_ok
private def d919 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d919_ok : checkDesubTree certSigmaS10Tbl lst_397 (A0.setS 0 1) d919 = true := rfl
private def d914_l1 : List DesubTree := d919 :: d914_l2
private theorem d914_l1_ok : checkDesubChildren certSigmaS10Tbl lst_397 A0 0 T 1 d914_l1 = true := checkDesubChildren_cons_of d919_ok d914_l2_ok
private def d920_tl : List DesubTree := [(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d920_tl_ok : checkDesubChildren certSigmaS10Tbl lst_397 (A0.setS 0 0) 0 F 4 d920_tl = true := rfl
private def d921 : DesubTree := (DG 1 0)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl lst_397 ((A0.setS 0 0).setP 0 3) d921 = true := rfl
private def d920_l3 : List DesubTree := d921 :: d920_tl
private theorem d920_l3_ok : checkDesubChildren certSigmaS10Tbl lst_397 (A0.setS 0 0) 0 F 3 d920_l3 = true := checkDesubChildren_cons_of d921_ok d920_tl_ok
private def d922 : DesubTree := (DG 1 0)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl lst_397 ((A0.setS 0 0).setP 0 2) d922 = true := rfl
private def d920_l2 : List DesubTree := d922 :: d920_l3
private theorem d920_l2_ok : checkDesubChildren certSigmaS10Tbl lst_397 (A0.setS 0 0) 0 F 2 d920_l2 = true := checkDesubChildren_cons_of d922_ok d920_l3_ok
private def d923 : DesubTree := (DR 0)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl lst_397 ((A0.setS 0 0).setP 0 1) d923 = true := rfl
private def d920_l1 : List DesubTree := d923 :: d920_l2
private theorem d920_l1_ok : checkDesubChildren certSigmaS10Tbl lst_397 (A0.setS 0 0) 0 F 1 d920_l1 = true := checkDesubChildren_cons_of d923_ok d920_l2_ok
private def d924 : DesubTree := (DR 0)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl lst_397 ((A0.setS 0 0).setP 0 0) d924 = true := rfl
private def d920_l0 : List DesubTree := d924 :: d920_l1
private theorem d920_l0_ok : checkDesubChildren certSigmaS10Tbl lst_397 (A0.setS 0 0) 0 F 0 d920_l0 = true := checkDesubChildren_cons_of d924_ok d920_l1_ok
private def d920 : DesubTree := BP 0 d920_l0
private theorem d920_ok : checkDesubTree certSigmaS10Tbl lst_397 (A0.setS 0 0) d920 = true := checkDesubTree_branchP_of rfl d920_l0_ok
private def d914_l0 : List DesubTree := d920 :: d914_l1
private theorem d914_l0_ok : checkDesubChildren certSigmaS10Tbl lst_397 A0 0 T 0 d914_l0 = true := checkDesubChildren_cons_of d920_ok d914_l1_ok
private def d914 : DesubTree := BS 0 d914_l0
private theorem d914_ok : checkDesubTree certSigmaS10Tbl lst_397 A0 d914 = true := checkDesubTree_branchS_of rfl d914_l0_ok
private def h927 : HereWit := (HS (SW 735 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h927_ok : checkHereWit certSigmaS10Tbl st_397 2 [F] h927 = true := rfl
private def h929 : HereWit := (HS (SW 736 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h929_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F] h929 = true := rfl
private def t930 : ShortTree := PF
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,F] t930 = true := rfl
private def h932_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T]] [] []),(SF [1] [] [F,F,T] [F,F,T])] 1)
private def d933_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d933_tl_ok : checkDesubChildren certSigmaS10Tbl h932_st A0 0 T 2 d933_tl = true := rfl
private def d934 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d934_ok : checkDesubTree certSigmaS10Tbl h932_st (A0.setS 0 1) d934 = true := rfl
private def d933_l1 : List DesubTree := d934 :: d933_tl
private theorem d933_l1_ok : checkDesubChildren certSigmaS10Tbl h932_st A0 0 T 1 d933_l1 = true := checkDesubChildren_cons_of d934_ok d933_tl_ok
private def d935 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d935_ok : checkDesubTree certSigmaS10Tbl h932_st (A0.setS 0 0) d935 = true := rfl
private def d933_l0 : List DesubTree := d935 :: d933_l1
private theorem d933_l0_ok : checkDesubChildren certSigmaS10Tbl h932_st A0 0 T 0 d933_l0 = true := checkDesubChildren_cons_of d935_ok d933_l1_ok
private def d933 : DesubTree := BS 0 d933_l0
private theorem d933_ok : checkDesubTree certSigmaS10Tbl h932_st A0 d933 = true := checkDesubTree_branchS_of rfl d933_l0_ok
private def h932 : HereWit := HD d933
private theorem h932_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T] h932 = true := checkHereWit_deadDesub_of (st' := h932_st) rfl d933_ok
private def h937 : HereWit := (DF 9)
private theorem h937_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F] h937 = true := rfl
private def h939 : HereWit := (DF 9)
private theorem h939_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,F] h939 = true := rfl
private def t940 : ShortTree := PF
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,F,F] t940 = true := rfl
private def h942_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T]] [] []),(SF [1] [] [F,F,T,F,F,T] [F,F,T,F,F,T])] 1)
private def d943_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d943_tl_ok : checkDesubChildren certSigmaS10Tbl h942_st A0 0 T 2 d943_tl = true := rfl
private def d944 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d944_ok : checkDesubTree certSigmaS10Tbl h942_st (A0.setS 0 1) d944 = true := rfl
private def d943_l1 : List DesubTree := d944 :: d943_tl
private theorem d943_l1_ok : checkDesubChildren certSigmaS10Tbl h942_st A0 0 T 1 d943_l1 = true := checkDesubChildren_cons_of d944_ok d943_tl_ok
private def d945 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d945_ok : checkDesubTree certSigmaS10Tbl h942_st (A0.setS 0 0) d945 = true := rfl
private def d943_l0 : List DesubTree := d945 :: d943_l1
private theorem d943_l0_ok : checkDesubChildren certSigmaS10Tbl h942_st A0 0 T 0 d943_l0 = true := checkDesubChildren_cons_of d945_ok d943_l1_ok
private def d943 : DesubTree := BS 0 d943_l0
private theorem d943_ok : checkDesubTree certSigmaS10Tbl h942_st A0 d943 = true := checkDesubTree_branchS_of rfl d943_l0_ok
private def h942 : HereWit := HD d943
private theorem h942_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,F,T] h942 = true := checkHereWit_deadDesub_of (st' := h942_st) rfl d943_ok
private def t946 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 9))) PF) PF)))
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,F,T,F] t946 = true := rfl
private def t947 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF)) PF) PF)
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,F,T,T] t947 = true := rfl
private def t941 : ShortTree := SN (some h942) t946 t947
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,F,T] t941 = true := checkShortTree_node_of h942_ok t946_ok t947_ok
private def t938 : ShortTree := SN (some h939) t940 t941
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,F] t938 = true := checkShortTree_node_of h939_ok t940_ok t941_ok
private def h949_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T]] [] []),(SF [1] [] [F,F,T,F,T] [F,F,T,F,T])] 1)
private def d950_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d950_tl_ok : checkDesubChildren certSigmaS10Tbl h949_st A0 0 T 2 d950_tl = true := rfl
private def d951 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d951_ok : checkDesubTree certSigmaS10Tbl h949_st (A0.setS 0 1) d951 = true := rfl
private def d950_l1 : List DesubTree := d951 :: d950_tl
private theorem d950_l1_ok : checkDesubChildren certSigmaS10Tbl h949_st A0 0 T 1 d950_l1 = true := checkDesubChildren_cons_of d951_ok d950_tl_ok
private def d952 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d952_ok : checkDesubTree certSigmaS10Tbl h949_st (A0.setS 0 0) d952 = true := rfl
private def d950_l0 : List DesubTree := d952 :: d950_l1
private theorem d950_l0_ok : checkDesubChildren certSigmaS10Tbl h949_st A0 0 T 0 d950_l0 = true := checkDesubChildren_cons_of d952_ok d950_l1_ok
private def d950 : DesubTree := BS 0 d950_l0
private theorem d950_ok : checkDesubTree certSigmaS10Tbl h949_st A0 d950 = true := checkDesubTree_branchS_of rfl d950_l0_ok
private def h949 : HereWit := HD d950
private theorem h949_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T] h949 = true := checkHereWit_deadDesub_of (st' := h949_st) rfl d950_ok
private def t953 : ShortTree := PF
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,F] t953 = true := rfl
private def h955 : HereWit := (DF 7)
private theorem h955_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T,T] h955 = true := rfl
private def h957 : HereWit := (DF 7)
private theorem h957_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T,T,F] h957 = true := rfl
private def h959 : HereWit := (DF 9)
private theorem h959_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T,T,F,F] h959 = true := rfl
private def t960 : ShortTree := PF
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,F] t960 = true := rfl
private def h962 : HereWit := (DF 9)
private theorem h962_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T,T,F,F,T] h962 = true := rfl
private def t963 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 9)) PF (SL (DF 7))))
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,T,F] t963 = true := rfl
private def h965 : HereWit := (DF 7)
private theorem h965_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T,T,F,F,T,T] h965 = true := rfl
private def h967 : HereWit := (DF 7)
private theorem h967_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T,T,F,F,T,T,F] h967 = true := rfl
private def h969_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F])] 1)
private def d970_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d970_tl_ok : checkDesubChildren certSigmaS10Tbl h969_st A0 0 T 2 d970_tl = true := rfl
private def d971 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d971_ok : checkDesubTree certSigmaS10Tbl h969_st (A0.setS 0 1) d971 = true := rfl
private def d970_l1 : List DesubTree := d971 :: d970_tl
private theorem d970_l1_ok : checkDesubChildren certSigmaS10Tbl h969_st A0 0 T 1 d970_l1 = true := checkDesubChildren_cons_of d971_ok d970_tl_ok
private def d972 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d972_ok : checkDesubTree certSigmaS10Tbl h969_st (A0.setS 0 0) d972 = true := rfl
private def d970_l0 : List DesubTree := d972 :: d970_l1
private theorem d970_l0_ok : checkDesubChildren certSigmaS10Tbl h969_st A0 0 T 0 d970_l0 = true := checkDesubChildren_cons_of d972_ok d970_l1_ok
private def d970 : DesubTree := BS 0 d970_l0
private theorem d970_ok : checkDesubTree certSigmaS10Tbl h969_st A0 d970 = true := checkDesubTree_branchS_of rfl d970_l0_ok
private def h969 : HereWit := HD d970
private theorem h969_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,F,T,T,F,F,T,T,F,F] h969 = true := checkHereWit_deadDesub_of (st' := h969_st) rfl d970_ok
private def t968 : ShortTree := SL h969
private theorem t968_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,T,T,F,F] t968 = true := checkShortTree_leaf_of rfl h969_ok
private def t973 : ShortTree := PF
private theorem t973_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,T,T,F,T] t973 = true := rfl
private def t966 : ShortTree := SN (some h967) t968 t973
private theorem t966_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,T,T,F] t966 = true := checkShortTree_node_of h967_ok t968_ok t973_ok
private def t974 : ShortTree := PF
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,T,T,T] t974 = true := rfl
private def t964 : ShortTree := SN (some h965) t966 t974
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,T,T] t964 = true := checkShortTree_node_of h965_ok t966_ok t974_ok
private def t961 : ShortTree := SN (some h962) t963 t964
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F,T] t961 = true := checkShortTree_node_of h962_ok t963_ok t964_ok
private def t958 : ShortTree := SN (some h959) t960 t961
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,F] t958 = true := checkShortTree_node_of h959_ok t960_ok t961_ok
private def t975 : ShortTree := PF
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F,T] t975 = true := rfl
private def t956 : ShortTree := SN (some h957) t958 t975
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,F] t956 = true := checkShortTree_node_of h957_ok t958_ok t975_ok
private def t976 : ShortTree := PF
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T,T] t976 = true := rfl
private def t954 : ShortTree := SN (some h955) t956 t976
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T,T] t954 = true := checkShortTree_node_of h955_ok t956_ok t976_ok
private def t948 : ShortTree := SN (some h949) t953 t954
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F,T] t948 = true := checkShortTree_node_of h949_ok t953_ok t954_ok
private def t936 : ShortTree := SN (some h937) t938 t948
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,F] t936 = true := checkShortTree_node_of h937_ok t938_ok t948_ok
private def h978 : HereWit := (DF 7)
private theorem h978_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,T] h978 = true := rfl
private def h980 : HereWit := (DF 7)
private theorem h980_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,T,F] h980 = true := rfl
private def h982_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F]] [] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F,F])] 1)
private def d983_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d983_tl_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 0 T 2 d983_tl = true := rfl
private def d984 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d984_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 0 1) d984 = true := rfl
private def d983_l1 : List DesubTree := d984 :: d983_tl
private theorem d983_l1_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 0 T 1 d983_l1 = true := checkDesubChildren_cons_of d984_ok d983_tl_ok
private def d985 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d985_ok : checkDesubTree certSigmaS10Tbl h982_st (A0.setS 0 0) d985 = true := rfl
private def d983_l0 : List DesubTree := d985 :: d983_l1
private theorem d983_l0_ok : checkDesubChildren certSigmaS10Tbl h982_st A0 0 T 0 d983_l0 = true := checkDesubChildren_cons_of d985_ok d983_l1_ok
private def d983 : DesubTree := BS 0 d983_l0
private theorem d983_ok : checkDesubTree certSigmaS10Tbl h982_st A0 d983 = true := checkDesubTree_branchS_of rfl d983_l0_ok
private def h982 : HereWit := HD d983
private theorem h982_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,F,T,T,F,F] h982 = true := checkHereWit_deadDesub_of (st' := h982_st) rfl d983_ok
private def t986 : ShortTree := PF
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,T,F,F,F] t986 = true := rfl
private def t987 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 9)) (SN (some (DF 9)) PF (SL (DF 9))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)
private theorem t987_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,T,F,F,T] t987 = true := rfl
private def t981 : ShortTree := SN (some h982) t986 t987
private theorem t981_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,T,F,F] t981 = true := checkShortTree_node_of h982_ok t986_ok t987_ok
private def t988 : ShortTree := PF
private theorem t988_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,T,F,T] t988 = true := rfl
private def t979 : ShortTree := SN (some h980) t981 t988
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,T,F] t979 = true := checkShortTree_node_of h980_ok t981_ok t988_ok
private def t989 : ShortTree := PF
private theorem t989_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,T,T] t989 = true := rfl
private def t977 : ShortTree := SN (some h978) t979 t989
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T,T] t977 = true := checkShortTree_node_of h978_ok t979_ok t989_ok
private def t931 : ShortTree := SN (some h932) t936 t977
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F,T] t931 = true := checkShortTree_node_of h932_ok t936_ok t977_ok
private def t928 : ShortTree := SN (some h929) t930 t931
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,F] t928 = true := checkShortTree_node_of h929_ok t930_ok t931_ok
private def h991 : HereWit := (DF 9)
private theorem h991_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T] h991 = true := rfl
private def t992 : ShortTree := (PL 7 0)
private theorem t992_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,F] t992 = true := rfl
private def h994 : HereWit := (DF 7)
private theorem h994_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T] h994 = true := rfl
private def h996 : HereWit := (DF 7)
private theorem h996_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F] h996 = true := rfl
private def h998_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F])] 1)
private def d999_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d999_tl_ok : checkDesubChildren certSigmaS10Tbl h998_st A0 0 T 2 d999_tl = true := rfl
private def d1000 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl h998_st (A0.setS 0 1) d1000 = true := rfl
private def d999_l1 : List DesubTree := d1000 :: d999_tl
private theorem d999_l1_ok : checkDesubChildren certSigmaS10Tbl h998_st A0 0 T 1 d999_l1 = true := checkDesubChildren_cons_of d1000_ok d999_tl_ok
private def d1001 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl h998_st (A0.setS 0 0) d1001 = true := rfl
private def d999_l0 : List DesubTree := d1001 :: d999_l1
private theorem d999_l0_ok : checkDesubChildren certSigmaS10Tbl h998_st A0 0 T 0 d999_l0 = true := checkDesubChildren_cons_of d1001_ok d999_l1_ok
private def d999 : DesubTree := BS 0 d999_l0
private theorem d999_ok : checkDesubTree certSigmaS10Tbl h998_st A0 d999 = true := checkDesubTree_branchS_of rfl d999_l0_ok
private def h998 : HereWit := HD d999
private theorem h998_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F] h998 = true := checkHereWit_deadDesub_of (st' := h998_st) rfl d999_ok
private def t1002 : ShortTree := PF
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,F] t1002 = true := rfl
private def h1004 : HereWit := (DF 9)
private theorem h1004_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F,T] h1004 = true := rfl
private def t1005 : ShortTree := (SN (some (DF 9)) (PL 7 0) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 9))) PF) PF)))
private theorem t1005_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,F] t1005 = true := rfl
private def h1007 : HereWit := (DF 7)
private theorem h1007_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F,T,T] h1007 = true := rfl
private def h1009 : HereWit := (DF 7)
private theorem h1009_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F,T,T,F] h1009 = true := rfl
private def h1011 : HereWit := (DF 9)
private theorem h1011_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F,T,T,F,F] h1011 = true := rfl
private def t1012 : ShortTree := PF
private theorem t1012_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,F,F] t1012 = true := rfl
private def h1014 : HereWit := (DF 7)
private theorem h1014_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F,T,T,F,F,T] h1014 = true := rfl
private def h1016 : HereWit := (DF 7)
private theorem h1016_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F,T,T,F,F,T,F] h1016 = true := rfl
private def h1018_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F])] 1)
private def d1019_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d1019_tl_ok : checkDesubChildren certSigmaS10Tbl h1018_st A0 0 T 2 d1019_tl = true := rfl
private def d1020 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d1020_ok : checkDesubTree certSigmaS10Tbl h1018_st (A0.setS 0 1) d1020 = true := rfl
private def d1019_l1 : List DesubTree := d1020 :: d1019_tl
private theorem d1019_l1_ok : checkDesubChildren certSigmaS10Tbl h1018_st A0 0 T 1 d1019_l1 = true := checkDesubChildren_cons_of d1020_ok d1019_tl_ok
private def d1021 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d1021_ok : checkDesubTree certSigmaS10Tbl h1018_st (A0.setS 0 0) d1021 = true := rfl
private def d1019_l0 : List DesubTree := d1021 :: d1019_l1
private theorem d1019_l0_ok : checkDesubChildren certSigmaS10Tbl h1018_st A0 0 T 0 d1019_l0 = true := checkDesubChildren_cons_of d1021_ok d1019_l1_ok
private def d1019 : DesubTree := BS 0 d1019_l0
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl h1018_st A0 d1019 = true := checkDesubTree_branchS_of rfl d1019_l0_ok
private def h1018 : HereWit := HD d1019
private theorem h1018_ok : checkHereWit certSigmaS10Tbl st_397 2 [F,T,T,F,F,T,T,F,F,T,F,F] h1018 = true := checkHereWit_deadDesub_of (st' := h1018_st) rfl d1019_ok
private def t1017 : ShortTree := SL h1018
private theorem t1017_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,F,T,F,F] t1017 = true := checkShortTree_leaf_of rfl h1018_ok
private def t1022 : ShortTree := PF
private theorem t1022_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,F,T,F,T] t1022 = true := rfl
private def t1015 : ShortTree := SN (some h1016) t1017 t1022
private theorem t1015_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,F,T,F] t1015 = true := checkShortTree_node_of h1016_ok t1017_ok t1022_ok
private def t1023 : ShortTree := PF
private theorem t1023_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,F,T,T] t1023 = true := rfl
private def t1013 : ShortTree := SN (some h1014) t1015 t1023
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,F,T] t1013 = true := checkShortTree_node_of h1014_ok t1015_ok t1023_ok
private def t1010 : ShortTree := SN (some h1011) t1012 t1013
private theorem t1010_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,F] t1010 = true := checkShortTree_node_of h1011_ok t1012_ok t1013_ok
private def t1024 : ShortTree := PF
private theorem t1024_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F,T] t1024 = true := rfl
private def t1008 : ShortTree := SN (some h1009) t1010 t1024
private theorem t1008_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,F] t1008 = true := checkShortTree_node_of h1009_ok t1010_ok t1024_ok
private def t1025 : ShortTree := PF
private theorem t1025_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T,T] t1025 = true := rfl
private def t1006 : ShortTree := SN (some h1007) t1008 t1025
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T,T] t1006 = true := checkShortTree_node_of h1007_ok t1008_ok t1025_ok
private def t1003 : ShortTree := SN (some h1004) t1005 t1006
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F,T] t1003 = true := checkShortTree_node_of h1004_ok t1005_ok t1006_ok
private def t997 : ShortTree := SN (some h998) t1002 t1003
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,F] t997 = true := checkShortTree_node_of h998_ok t1002_ok t1003_ok
private def t1026 : ShortTree := PF
private theorem t1026_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F,T] t1026 = true := rfl
private def t995 : ShortTree := SN (some h996) t997 t1026
private theorem t995_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,F] t995 = true := checkShortTree_node_of h996_ok t997_ok t1026_ok
private def t1027 : ShortTree := PF
private theorem t1027_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T,T] t1027 = true := rfl
private def t993 : ShortTree := SN (some h994) t995 t1027
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T,T] t993 = true := checkShortTree_node_of h994_ok t995_ok t1027_ok
private def t990 : ShortTree := SN (some h991) t992 t993
private theorem t990_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F,T] t990 = true := checkShortTree_node_of h991_ok t992_ok t993_ok
private def t926 : ShortTree := SN (some h927) t928 t990
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_397 2 T [F] t926 = true := checkShortTree_node_of h927_ok t928_ok t990_ok
private def h1029 : HereWit := (DF 7)
private theorem h1029_ok : checkHereWit certSigmaS10Tbl st_397 2 [T] h1029 = true := rfl
private def h1031 : HereWit := (DF 7)
private theorem h1031_ok : checkHereWit certSigmaS10Tbl st_397 2 [T,F] h1031 = true := rfl
private def h1033_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F]] [] []),(SF [1] [] [T,F,F] [T,F,F])] 1)
private def d1034_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d1034_tl_ok : checkDesubChildren certSigmaS10Tbl h1033_st A0 0 T 2 d1034_tl = true := rfl
private def d1035 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d1035_ok : checkDesubTree certSigmaS10Tbl h1033_st (A0.setS 0 1) d1035 = true := rfl
private def d1034_l1 : List DesubTree := d1035 :: d1034_tl
private theorem d1034_l1_ok : checkDesubChildren certSigmaS10Tbl h1033_st A0 0 T 1 d1034_l1 = true := checkDesubChildren_cons_of d1035_ok d1034_tl_ok
private def d1036 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d1036_ok : checkDesubTree certSigmaS10Tbl h1033_st (A0.setS 0 0) d1036 = true := rfl
private def d1034_l0 : List DesubTree := d1036 :: d1034_l1
private theorem d1034_l0_ok : checkDesubChildren certSigmaS10Tbl h1033_st A0 0 T 0 d1034_l0 = true := checkDesubChildren_cons_of d1036_ok d1034_l1_ok
private def d1034 : DesubTree := BS 0 d1034_l0
private theorem d1034_ok : checkDesubTree certSigmaS10Tbl h1033_st A0 d1034 = true := checkDesubTree_branchS_of rfl d1034_l0_ok
private def h1033 : HereWit := HD d1034
private theorem h1033_ok : checkHereWit certSigmaS10Tbl st_397 2 [T,F,F] h1033 = true := checkHereWit_deadDesub_of (st' := h1033_st) rfl d1034_ok
private def t1037 : ShortTree := PF
private theorem t1037_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,F] t1037 = true := rfl
private def h1039 : HereWit := (DF 9)
private theorem h1039_ok : checkHereWit certSigmaS10Tbl st_397 2 [T,F,F,T] h1039 = true := rfl
private def h1041_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F])] 1)
private def d1042_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d1042_tl_ok : checkDesubChildren certSigmaS10Tbl h1041_st A0 0 T 2 d1042_tl = true := rfl
private def d1043 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d1043_ok : checkDesubTree certSigmaS10Tbl h1041_st (A0.setS 0 1) d1043 = true := rfl
private def d1042_l1 : List DesubTree := d1043 :: d1042_tl
private theorem d1042_l1_ok : checkDesubChildren certSigmaS10Tbl h1041_st A0 0 T 1 d1042_l1 = true := checkDesubChildren_cons_of d1043_ok d1042_tl_ok
private def d1044 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d1044_ok : checkDesubTree certSigmaS10Tbl h1041_st (A0.setS 0 0) d1044 = true := rfl
private def d1042_l0 : List DesubTree := d1044 :: d1042_l1
private theorem d1042_l0_ok : checkDesubChildren certSigmaS10Tbl h1041_st A0 0 T 0 d1042_l0 = true := checkDesubChildren_cons_of d1044_ok d1042_l1_ok
private def d1042 : DesubTree := BS 0 d1042_l0
private theorem d1042_ok : checkDesubTree certSigmaS10Tbl h1041_st A0 d1042 = true := checkDesubTree_branchS_of rfl d1042_l0_ok
private def h1041 : HereWit := HD d1042
private theorem h1041_ok : checkHereWit certSigmaS10Tbl st_397 2 [T,F,F,T,F] h1041 = true := checkHereWit_deadDesub_of (st' := h1041_st) rfl d1042_ok
private def h1046_st : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F]] [] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F,F])] 1)
private def d1047_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d1047_tl_ok : checkDesubChildren certSigmaS10Tbl h1046_st A0 0 T 2 d1047_tl = true := rfl
private def d1048 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d1048_ok : checkDesubTree certSigmaS10Tbl h1046_st (A0.setS 0 1) d1048 = true := rfl
private def d1047_l1 : List DesubTree := d1048 :: d1047_tl
private theorem d1047_l1_ok : checkDesubChildren certSigmaS10Tbl h1046_st A0 0 T 1 d1047_l1 = true := checkDesubChildren_cons_of d1048_ok d1047_tl_ok
private def d1049 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])
private theorem d1049_ok : checkDesubTree certSigmaS10Tbl h1046_st (A0.setS 0 0) d1049 = true := rfl
private def d1047_l0 : List DesubTree := d1049 :: d1047_l1
private theorem d1047_l0_ok : checkDesubChildren certSigmaS10Tbl h1046_st A0 0 T 0 d1047_l0 = true := checkDesubChildren_cons_of d1049_ok d1047_l1_ok
private def d1047 : DesubTree := BS 0 d1047_l0
private theorem d1047_ok : checkDesubTree certSigmaS10Tbl h1046_st A0 d1047 = true := checkDesubTree_branchS_of rfl d1047_l0_ok
private def h1046 : HereWit := HD d1047
private theorem h1046_ok : checkHereWit certSigmaS10Tbl st_397 2 [T,F,F,T,F,F] h1046 = true := checkHereWit_deadDesub_of (st' := h1046_st) rfl d1047_ok
private def t1050 : ShortTree := PF
private theorem t1050_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,T,F,F,F] t1050 = true := rfl
private def t1051 : ShortTree := (SN (some (DF 9)) (SN (some (DF 9)) PF (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 9)) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF) PF))
private theorem t1051_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,T,F,F,T] t1051 = true := rfl
private def t1045 : ShortTree := SN (some h1046) t1050 t1051
private theorem t1045_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,T,F,F] t1045 = true := checkShortTree_node_of h1046_ok t1050_ok t1051_ok
private def t1052 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 9)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t1052_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,T,F,T] t1052 = true := rfl
private def t1040 : ShortTree := SN (some h1041) t1045 t1052
private theorem t1040_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,T,F] t1040 = true := checkShortTree_node_of h1041_ok t1045_ok t1052_ok
private def t1053 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 9)) (SL (DF 9)) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t1053_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,T,T] t1053 = true := rfl
private def t1038 : ShortTree := SN (some h1039) t1040 t1053
private theorem t1038_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F,T] t1038 = true := checkShortTree_node_of h1039_ok t1040_ok t1053_ok
private def t1032 : ShortTree := SN (some h1033) t1037 t1038
private theorem t1032_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,F] t1032 = true := checkShortTree_node_of h1033_ok t1037_ok t1038_ok
private def t1054 : ShortTree := (PL 7 0)
private theorem t1054_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F,T] t1054 = true := rfl
private def t1030 : ShortTree := SN (some h1031) t1032 t1054
private theorem t1030_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,F] t1030 = true := checkShortTree_node_of h1031_ok t1032_ok t1054_ok
private def t1055 : ShortTree := (PL 7 0)
private theorem t1055_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T,T] t1055 = true := rfl
private def t1028 : ShortTree := SN (some h1029) t1030 t1055
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_397 2 T [T] t1028 = true := checkShortTree_node_of h1029_ok t1030_ok t1055_ok
private def t925 : ShortTree := SN none t926 t1028
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_397 2 T [] t925 = true := checkShortTree_node_of rfl t926_ok t1028_ok
private theorem st_397_ok : ∃ st mv, certSigmaS10Tbl.get 397 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_397) (mv := MF 2 T (LD d914) t925) rfl (checkSigmaMove_freeze_of rfl d914_ok t925_ok)

private def st_398 : SState := (SS [(SF [0] [] [T] [T]),(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F]] [] [])] 0)
private def t1057 : ShortTree := (PL 1 0)
private theorem t1057_ok : checkShortTree certSigmaS10Tbl st_398 0 T [F] t1057 = true := rfl
private def h1059 : HereWit := (DF 0)
private theorem h1059_ok : checkHereWit certSigmaS10Tbl st_398 0 [T] h1059 = true := rfl
private def h1061 : HereWit := (DF 0)
private theorem h1061_ok : checkHereWit certSigmaS10Tbl st_398 0 [T,F] h1061 = true := rfl
private def h1063 : HereWit := (DF 1)
private theorem h1063_ok : checkHereWit certSigmaS10Tbl st_398 0 [T,F,F] h1063 = true := rfl
private def t1064 : ShortTree := PF
private theorem t1064_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,F,F,F] t1064 = true := rfl
private def h1066 : HereWit := (DF 2)
private theorem h1066_ok : checkHereWit certSigmaS10Tbl st_398 0 [T,F,F,T] h1066 = true := rfl
private def t1067 : ShortTree := (SN (some (DF 1)) (PL 1 0) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t1067_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,F,F,T,F] t1067 = true := rfl
private def t1068 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 1)) (PL 1 0))) PF) PF)) PF) PF)
private theorem t1068_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,F,F,T,T] t1068 = true := rfl
private def t1065 : ShortTree := SN (some h1066) t1067 t1068
private theorem t1065_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,F,F,T] t1065 = true := checkShortTree_node_of h1066_ok t1067_ok t1068_ok
private def t1062 : ShortTree := SN (some h1063) t1064 t1065
private theorem t1062_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,F,F] t1062 = true := checkShortTree_node_of h1063_ok t1064_ok t1065_ok
private def t1069 : ShortTree := (PL 0 0)
private theorem t1069_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,F,T] t1069 = true := rfl
private def t1060 : ShortTree := SN (some h1061) t1062 t1069
private theorem t1060_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,F] t1060 = true := checkShortTree_node_of h1061_ok t1062_ok t1069_ok
private def t1070 : ShortTree := (PL 0 0)
private theorem t1070_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T,T] t1070 = true := rfl
private def t1058 : ShortTree := SN (some h1059) t1060 t1070
private theorem t1058_ok : checkShortTree certSigmaS10Tbl st_398 0 T [T] t1058 = true := checkShortTree_node_of h1059_ok t1060_ok t1070_ok
private def t1056 : ShortTree := SN none t1057 t1058
private theorem t1056_ok : checkShortTree certSigmaS10Tbl st_398 0 T [] t1056 = true := checkShortTree_node_of rfl t1057_ok t1058_ok
private theorem st_398_ok : ∃ st mv, certSigmaS10Tbl.get 398 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_398) (mv := MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 1),(DG 2 0),(DR 1),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) t1056) rfl (checkSigmaMove_freeze_of rfl rfl t1056_ok)

private def sl33 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 555 1 0 0 0 [0,1,2,3,4]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 399 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 0) (PL 0 0)) (PL 0 0))))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 400 sl34 = true := rfl

theorem sigmaS10P4_ok :
    ∀ i, 295 ≤ i → i < 401 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 348
  · 
    by_cases h1 : i < 320
    · 
      by_cases h2 : i < 308
      · 
        by_cases h3 : i < 300
        · 
          by_cases h4 : i < 297
          · 
            by_cases h5 : i < 296
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 296; omega)
            · exact (by omega : 296 = i) ▸ st_296_ok
          · 
            by_cases h6 : i < 298
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 298; omega)
            · 
              by_cases h7 : i < 299
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 299; omega)
              · exact (by omega : 299 = i) ▸ st_299_ok
        · 
          by_cases h8 : i < 304
          · 
            by_cases h9 : i < 301
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 301; omega)
            · 
              by_cases h10 : i < 302
              · exact (by omega : 301 = i) ▸ st_301_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 304; omega)
          · 
            by_cases h11 : i < 305
            · exact (by omega : 304 = i) ▸ st_304_ok
            · 
              by_cases h12 : i < 307
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 307; omega)
              · exact (by omega : 307 = i) ▸ st_307_ok
      · 
        by_cases h13 : i < 314
        · 
          by_cases h14 : i < 311
          · 
            by_cases h15 : i < 309
            · exact (by omega : 308 = i) ▸ st_308_ok
            · 
              by_cases h16 : i < 310
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 310; omega)
              · exact (by omega : 310 = i) ▸ st_310_ok
          · 
            by_cases h17 : i < 312
            · exact (by omega : 311 = i) ▸ st_311_ok
            · 
              by_cases h18 : i < 313
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 313; omega)
              · exact (by omega : 313 = i) ▸ st_313_ok
        · 
          by_cases h19 : i < 317
          · 
            by_cases h20 : i < 315
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 315; omega)
            · 
              by_cases h21 : i < 316
              · exact (by omega : 315 = i) ▸ st_315_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 317; omega)
          · 
            by_cases h22 : i < 318
            · exact (by omega : 317 = i) ▸ st_317_ok
            · 
              by_cases h23 : i < 319
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 319; omega)
              · exact (by omega : 319 = i) ▸ st_319_ok
    · 
      by_cases h24 : i < 333
      · 
        by_cases h25 : i < 326
        · 
          by_cases h26 : i < 323
          · 
            by_cases h27 : i < 321
            · exact (by omega : 320 = i) ▸ st_320_ok
            · 
              by_cases h28 : i < 322
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 322; omega)
              · exact (by omega : 322 = i) ▸ st_322_ok
          · 
            by_cases h29 : i < 324
            · exact (by omega : 323 = i) ▸ st_323_ok
            · 
              by_cases h30 : i < 325
              · exact (by omega : 324 = i) ▸ st_324_ok
              · exact (by omega : 325 = i) ▸ st_325_ok
        · 
          by_cases h31 : i < 330
          · 
            by_cases h32 : i < 327
            · exact (by omega : 326 = i) ▸ st_326_ok
            · 
              by_cases h33 : i < 328
              · exact (by omega : 327 = i) ▸ st_327_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 330; omega)
          · 
            by_cases h34 : i < 331
            · exact (by omega : 330 = i) ▸ st_330_ok
            · 
              by_cases h35 : i < 332
              · exact (by omega : 331 = i) ▸ st_331_ok
              · exact (by omega : 332 = i) ▸ st_332_ok
      · 
        by_cases h36 : i < 342
        · 
          by_cases h37 : i < 337
          · 
            by_cases h38 : i < 334
            · exact (by omega : 333 = i) ▸ st_333_ok
            · 
              by_cases h39 : i < 336
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 336; omega)
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 337; omega)
          · 
            by_cases h40 : i < 338
            · exact (by omega : 337 = i) ▸ st_337_ok
            · 
              by_cases h41 : i < 341
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 341; omega)
              · exact (by omega : 341 = i) ▸ st_341_ok
        · 
          by_cases h42 : i < 345
          · 
            by_cases h43 : i < 343
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 343; omega)
            · 
              by_cases h44 : i < 344
              · exact (by omega : 343 = i) ▸ st_343_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 345; omega)
          · 
            by_cases h45 : i < 346
            · exact (by omega : 345 = i) ▸ st_345_ok
            · 
              by_cases h46 : i < 347
              · exact (by omega : 346 = i) ▸ st_346_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 348; omega)
  · 
    by_cases h47 : i < 375
    · 
      by_cases h48 : i < 362
      · 
        by_cases h49 : i < 355
        · 
          by_cases h50 : i < 351
          · 
            by_cases h51 : i < 349
            · exact (by omega : 348 = i) ▸ st_348_ok
            · 
              by_cases h52 : i < 350
              · exact (by omega : 349 = i) ▸ st_349_ok
              · exact (by omega : 350 = i) ▸ st_350_ok
          · 
            by_cases h53 : i < 353
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 353; omega)
            · 
              by_cases h54 : i < 354
              · exact (by omega : 353 = i) ▸ st_353_ok
              · exact (by omega : 354 = i) ▸ st_354_ok
        · 
          by_cases h55 : i < 358
          · 
            by_cases h56 : i < 356
            · exact (by omega : 355 = i) ▸ st_355_ok
            · 
              by_cases h57 : i < 357
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 357; omega)
              · exact (by omega : 357 = i) ▸ st_357_ok
          · 
            by_cases h58 : i < 359
            · exact (by omega : 358 = i) ▸ st_358_ok
            · 
              by_cases h59 : i < 361
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 361; omega)
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 362; omega)
      · 
        by_cases h60 : i < 369
        · 
          by_cases h61 : i < 365
          · 
            by_cases h62 : i < 363
            · exact (by omega : 362 = i) ▸ st_362_ok
            · 
              by_cases h63 : i < 364
              · exact (by omega : 363 = i) ▸ st_363_ok
              · exact (by omega : 364 = i) ▸ st_364_ok
          · 
            by_cases h64 : i < 366
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 366; omega)
            · 
              by_cases h65 : i < 367
              · exact (by omega : 366 = i) ▸ st_366_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 369; omega)
        · 
          by_cases h66 : i < 372
          · 
            by_cases h67 : i < 370
            · exact (by omega : 369 = i) ▸ st_369_ok
            · 
              by_cases h68 : i < 371
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 371; omega)
              · exact (by omega : 371 = i) ▸ st_371_ok
          · 
            by_cases h69 : i < 373
            · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 373; omega)
            · 
              by_cases h70 : i < 374
              · exact (by omega : 373 = i) ▸ st_373_ok
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 375; omega)
    · 
      by_cases h71 : i < 387
      · 
        by_cases h72 : i < 381
        · 
          by_cases h73 : i < 378
          · 
            by_cases h74 : i < 376
            · exact (by omega : 375 = i) ▸ st_375_ok
            · 
              by_cases h75 : i < 377
              · exact (by omega : 376 = i) ▸ st_376_ok
              · exact (by omega : 377 = i) ▸ st_377_ok
          · 
            by_cases h76 : i < 379
            · exact (by omega : 378 = i) ▸ st_378_ok
            · 
              by_cases h77 : i < 380
              · exact (by omega : 379 = i) ▸ st_379_ok
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 381; omega)
        · 
          by_cases h78 : i < 384
          · 
            by_cases h79 : i < 382
            · exact (by omega : 381 = i) ▸ st_381_ok
            · 
              by_cases h80 : i < 383
              · exact (by omega : 382 = i) ▸ st_382_ok
              · exact (by omega : 383 = i) ▸ st_383_ok
          · 
            by_cases h81 : i < 385
            · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 385; omega)
            · 
              by_cases h82 : i < 386
              · exact (by omega : 385 = i) ▸ st_385_ok
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 387; omega)
      · 
        by_cases h83 : i < 394
        · 
          by_cases h84 : i < 390
          · 
            by_cases h85 : i < 388
            · exact (by omega : 387 = i) ▸ st_387_ok
            · 
              by_cases h86 : i < 389
              · exact (by omega : 388 = i) ▸ st_388_ok
              · exact (by omega : 389 = i) ▸ st_389_ok
          · 
            by_cases h87 : i < 392
            · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 392; omega)
            · 
              by_cases h88 : i < 393
              · exact (by omega : 392 = i) ▸ st_392_ok
              · exact (by omega : 393 = i) ▸ st_393_ok
        · 
          by_cases h89 : i < 398
          · 
            by_cases h90 : i < 395
            · exact (by omega : 394 = i) ▸ st_394_ok
            · 
              by_cases h91 : i < 397
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 397; omega)
              · exact (by omega : 397 = i) ▸ st_397_ok
          · 
            by_cases h92 : i < 399
            · exact (by omega : 398 = i) ▸ st_398_ok
            · 
              by_cases h93 : i < 400
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 400; omega)
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 401; omega)

end SigmaS10P4

end XYXAvoid
