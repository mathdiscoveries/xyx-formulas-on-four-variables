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
# Pure-Kernel `W_sigma` Verification Part 19 for `S10` (states 1760..1846)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P19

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

private def st_1760 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def lst_1760 : SState := ⟨st_1760.frags, setBit4 st_1760.lmask 1⟩
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1760 A0 0 T 2 d0_tl = true := rfl
private def d1 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 3),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3),(DG 5 0),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_1760 (A0.setS 0 1) d1 = true := rfl
private def d0_l1 : List DesubTree := d1 :: d0_tl
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1760 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (DL 0)
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_1760 (A0.setS 0 0) d2 = true := rfl
private def d0_l0 : List DesubTree := d2 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1760 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d2_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_1760 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private def t4 : ShortTree := (SN (some (DF 3)) (PR 6 1) (PR 3 0))
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [F] t4 = true := rfl
private def h6 : HereWit := (HS (SW 3848 2 0 0 0 [4,5,7,6,3,0,2,1]))
private theorem h6_ok : checkHereWit certSigmaS10Tbl st_1760 1 [T] h6 = true := rfl
private def h8 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h8_ok : checkHereWit certSigmaS10Tbl st_1760 1 [F,T] h8 = true := rfl
private def h10 : HereWit := (DF 1)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_1760 1 [F,F,T] h10 = true := rfl
private def t11 : ShortTree := PF
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [F,F,F,T] t11 = true := rfl
private def h13 : HereWit := (DF 3)
private theorem h13_ok : checkHereWit certSigmaS10Tbl st_1760 1 [T,F,F,T] h13 = true := rfl
private def t14 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 5)))) PF) PF))) PF)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [F,T,F,F,T] t14 = true := rfl
private def t15 : ShortTree := (SN (some (DF 5)) (SN (some (DF 1)) (PR 1 2) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 1)) PF) (PR 6 1))) PF) PF)) PF)
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [T,T,F,F,T] t15 = true := rfl
private def t12 : ShortTree := SN (some h13) t14 t15
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [T,F,F,T] t12 = true := checkShortTree_node_of h13_ok t14_ok t15_ok
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t16 : ShortTree := (PR 6 1)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [T,F,T] t16 = true := rfl
private def t7 : ShortTree := SN (some h8) t9 t16
private theorem t7_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [F,T] t7 = true := checkShortTree_node_of h8_ok t9_ok t16_ok
private def t17 : ShortTree := (PR 1 2)
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [T,T] t17 = true := rfl
private def t5 : ShortTree := SN (some h6) t7 t17
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [T] t5 = true := checkShortTree_node_of h6_ok t7_ok t17_ok
private def t3 : ShortTree := SN none t4 t5
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_1760 1 F [] t3 = true := checkShortTree_node_of rfl t4_ok t5_ok
private theorem st_1760_ok : ∃ st mv, certSigmaS10Tbl.get 1760 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1760) (mv := MF 1 F (LD d0) t3) rfl (checkSigmaMove_freeze_of rfl d0_ok t3_ok)

private def st_1761 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 0)
private def t19 : ShortTree := (PL 1 0)
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [F] t19 = true := rfl
private def h21 : HereWit := (DF 1)
private theorem h21_ok : checkHereWit certSigmaS10Tbl st_1761 0 [T] h21 = true := rfl
private def t22 : ShortTree := (PL 0 0)
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [T,F] t22 = true := rfl
private def h24 : HereWit := (DF 0)
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_1761 0 [T,T] h24 = true := rfl
private def h26 : HereWit := (DF 0)
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_1761 0 [T,T,F] h26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 2))) PF) PF)) PF) PF)))
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [T,T,F,F] t27 = true := rfl
private def t28 : ShortTree := PF
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [T,T,F,T] t28 = true := rfl
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [T,T,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [T,T,T] t29 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t29
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [T,T] t23 = true := checkShortTree_node_of h24_ok t25_ok t29_ok
private def t20 : ShortTree := SN (some h21) t22 t23
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [T] t20 = true := checkShortTree_node_of h21_ok t22_ok t23_ok
private def t18 : ShortTree := SN none t19 t20
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_1761 0 T [] t18 = true := checkShortTree_node_of rfl t19_ok t20_ok
private theorem st_1761_ok : ∃ st mv, certSigmaS10Tbl.get 1761 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1761) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0)])) t18) rfl (checkSigmaMove_freeze_of rfl rfl t18_ok)

private def st_1762 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t30 : ShortTree := (SN none (PL 1 0) (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 2))) PF) PF)) PF) PF))) PF) PF)))
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_1762 0 T [] t30 = true := rfl
private theorem st_1762_ok : ∃ st mv, certSigmaS10Tbl.get 1762 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1762) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0)])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def st_1763 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1763 : SState := ⟨st_1763.frags, setBit4 st_1763.lmask 1⟩
private def d31_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d31_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1763 A0 0 F 3 d31_tl = true := rfl
private def d32 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d32_ok : checkDesubTree certSigmaS10Tbl lst_1763 (A0.setP 0 2) d32 = true := rfl
private def d31_l2 : List DesubTree := d32 :: d31_tl
private theorem d31_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1763 A0 0 F 2 d31_l2 = true := checkDesubChildren_cons_of d32_ok d31_tl_ok
private def d33 : DesubTree := (DR 0)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl lst_1763 (A0.setP 0 1) d33 = true := rfl
private def d31_l1 : List DesubTree := d33 :: d31_l2
private theorem d31_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1763 A0 0 F 1 d31_l1 = true := checkDesubChildren_cons_of d33_ok d31_l2_ok
private def d34 : DesubTree := (DR 0)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl lst_1763 (A0.setP 0 0) d34 = true := rfl
private def d31_l0 : List DesubTree := d34 :: d31_l1
private theorem d31_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1763 A0 0 F 0 d31_l0 = true := checkDesubChildren_cons_of d34_ok d31_l1_ok
private def d31 : DesubTree := BP 0 d31_l0
private theorem d31_ok : checkDesubTree certSigmaS10Tbl lst_1763 A0 d31 = true := checkDesubTree_branchP_of rfl d31_l0_ok
private def t35 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (PR 5 1))) PF) (PR 4 0))) (PR 4 0))
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_1763 1 F [] t35 = true := rfl
private theorem st_1763_ok : ∃ st mv, certSigmaS10Tbl.get 1763 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1763) (mv := MF 1 F (LD d31) t35) rfl (checkSigmaMove_freeze_of rfl d31_ok t35_ok)

private def st_1764 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t37 : ShortTree := (PL 3 0)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [F] t37 = true := rfl
private def h39 : HereWit := (DF 3)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_1764 1 [T] h39 = true := rfl
private def t40 : ShortTree := (PL 3 0)
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,F] t40 = true := rfl
private def h42 : HereWit := (DF 1)
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_1764 1 [T,T] h42 = true := rfl
private def h44 : HereWit := (DF 1)
private theorem h44_ok : checkHereWit certSigmaS10Tbl st_1764 1 [T,T,F] h44 = true := rfl
private def h46 : HereWit := (DF 3)
private theorem h46_ok : checkHereWit certSigmaS10Tbl st_1764 1 [T,T,F,F] h46 = true := rfl
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,T,F,F,F] t47 = true := rfl
private def t48 : ShortTree := (SN (some (HS (SW 2491 0 2 0 0 [3,0,1,2,4,5,6,7]))) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 6)) PF (SL (DF 1)))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF)) PF) PF))
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,T,F,F,T] t48 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,T,F,F] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t49 : ShortTree := PF
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,T,F,T] t49 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t49
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,T,F] t43 = true := checkShortTree_node_of h44_ok t45_ok t49_ok
private def t50 : ShortTree := PF
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,T,T] t50 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t50
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T,T] t41 = true := checkShortTree_node_of h42_ok t43_ok t50_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [T] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t36 : ShortTree := SN none t37 t38
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_1764 1 T [] t36 = true := checkShortTree_node_of rfl t37_ok t38_ok
private theorem st_1764_ok : ∃ st mv, certSigmaS10Tbl.get 1764 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1764) (mv := MF 1 T (LS (SW 2490 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) t36) rfl (checkSigmaMove_freeze_of rfl rfl t36_ok)

private def sl0 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1765 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 3),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 3)) (PR 6 1) (PR 3 0)) (SN (some (HS (SW 3849 2 0 0 0 [4,5,7,6,3,0,2,1]))) (SN (some (DF 3)) (PR 3 0) (PR 6 1)) (PR 1 2))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1766 sl1 = true := rfl

private def st_1767 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t51 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (PR 5 1) (SN (some (HD (BS 0 [(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 2) (PR 6 1)) PF))) PF) (PR 1 2))) (PR 3 0))
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1767 1 F [] t51 = true := rfl
private theorem st_1767_ok : ∃ st mv, certSigmaS10Tbl.get 1767 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1767) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 3),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t51) rfl (checkSigmaMove_freeze_of rfl rfl t51_ok)

private def sl2 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1768 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 5 1)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1769 sl3 = true := rfl

private def st_1770 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t52 : ShortTree := (SN none (PL 3 0) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (HS (SW 2493 0 2 0 0 [3,0,1,2,4,5,6,7]))) (PL 3 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SL (HS (SW 2494 0 2 0 0 [3,0,1,2,4,5,6,7])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_1770 1 T [] t52 = true := rfl
private theorem st_1770_ok : ∃ st mv, certSigmaS10Tbl.get 1770 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1770) (mv := MF 1 T (LS (SW 2492 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) t52) rfl (checkSigmaMove_freeze_of rfl rfl t52_ok)

private def st_1771 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t53 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2496 1 0 0 0 [0,1,2,3,4]))) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 2))) PF) PF)) PF) PF))) PF) PF)))
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_1771 0 T [] t53 = true := rfl
private theorem st_1771_ok : ∃ st mv, certSigmaS10Tbl.get 1771 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1771) (mv := MF 0 T (LS (SW 2495 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t53) rfl (checkSigmaMove_freeze_of rfl rfl t53_ok)

private def st_1772 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 3)
private def h56 : HereWit := (HS (SW 3643 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))
private theorem h56_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F] h56 = true := rfl
private def t57 : ShortTree := (PR 7 2)
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F] t57 = true := rfl
private def h59 : HereWit := (DF 2)
private theorem h59_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T,F] h59 = true := rfl
private def h61 : HereWit := (DF 2)
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,T,F] h61 = true := rfl
private def h63_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F])] 3)
private def d64_tl : List DesubTree := [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(BS 0 [(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d64_tl_ok : checkDesubChildren certSigmaS10Tbl h63_st A0 1 T 6 d64_tl = true := rfl
private def d65 : DesubTree := (DL 3)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl h63_st (A0.setS 1 5) d65 = true := rfl
private def d64_l5 : List DesubTree := d65 :: d64_tl
private theorem d64_l5_ok : checkDesubChildren certSigmaS10Tbl h63_st A0 1 T 5 d64_l5 = true := checkDesubChildren_cons_of d65_ok d64_tl_ok
private def d66 : DesubTree := (DL 8)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl h63_st (A0.setS 1 4) d66 = true := rfl
private def d64_l4 : List DesubTree := d66 :: d64_l5
private theorem d64_l4_ok : checkDesubChildren certSigmaS10Tbl h63_st A0 1 T 4 d64_l4 = true := checkDesubChildren_cons_of d66_ok d64_l5_ok
private def d67 : DesubTree := (DL 3)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl h63_st (A0.setS 1 3) d67 = true := rfl
private def d64_l3 : List DesubTree := d67 :: d64_l4
private theorem d64_l3_ok : checkDesubChildren certSigmaS10Tbl h63_st A0 1 T 3 d64_l3 = true := checkDesubChildren_cons_of d67_ok d64_l4_ok
private def d68 : DesubTree := (DL 3)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl h63_st (A0.setS 1 2) d68 = true := rfl
private def d64_l2 : List DesubTree := d68 :: d64_l3
private theorem d64_l2_ok : checkDesubChildren certSigmaS10Tbl h63_st A0 1 T 2 d64_l2 = true := checkDesubChildren_cons_of d68_ok d64_l3_ok
private def d69 : DesubTree := (DL 8)
private theorem d69_ok : checkDesubTree certSigmaS10Tbl h63_st (A0.setS 1 1) d69 = true := rfl
private def d64_l1 : List DesubTree := d69 :: d64_l2
private theorem d64_l1_ok : checkDesubChildren certSigmaS10Tbl h63_st A0 1 T 1 d64_l1 = true := checkDesubChildren_cons_of d69_ok d64_l2_ok
private def d70 : DesubTree := (DL 8)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl h63_st (A0.setS 1 0) d70 = true := rfl
private def d64_l0 : List DesubTree := d70 :: d64_l1
private theorem d64_l0_ok : checkDesubChildren certSigmaS10Tbl h63_st A0 1 T 0 d64_l0 = true := checkDesubChildren_cons_of d70_ok d64_l1_ok
private def d64 : DesubTree := BS 1 d64_l0
private theorem d64_ok : checkDesubTree certSigmaS10Tbl h63_st A0 d64 = true := checkDesubTree_branchS_of rfl d64_l0_ok
private def h63 : HereWit := HD d64
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,F,T,F] h63 = true := checkHereWit_deadDesub_of (st' := h63_st) rfl d64_ok
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,F,T,F] t71 = true := rfl
private def t72 : ShortTree := (SN (some (HS (SW 2498 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))) (PR 7 2) (SN (some (DF 2)) (SN (some (DF 7)) (PR 2 2) (PR 7 2)) PF))
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,F,T,F] t72 = true := rfl
private def t62 : ShortTree := SN (some h63) t71 t72
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,T,F] t62 = true := checkShortTree_node_of h63_ok t71_ok t72_ok
private def t73 : ShortTree := PF
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,T,F] t73 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t73
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T,F] t60 = true := checkShortTree_node_of h61_ok t62_ok t73_ok
private def t74 : ShortTree := (PR 2 2)
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T,F] t74 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t74
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F] t58 = true := checkShortTree_node_of h59_ok t60_ok t74_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def h76 : HereWit := (DF 2)
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T] h76 = true := rfl
private def h78 : HereWit := (DF 7)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,T] h78 = true := rfl
private def h80_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [2] [] [T,F,F,T,F] [T,F,F,T])] 3)
private def d81_tl : List DesubTree := [(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d81_tl_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 1 T 2 d81_tl = true := rfl
private def d82 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(BS 0 [(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d82_ok : checkDesubTree certSigmaS10Tbl h80_st (A0.setS 1 1) d82 = true := rfl
private def d81_l1 : List DesubTree := d82 :: d81_tl
private theorem d81_l1_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 1 T 1 d81_l1 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d83 : DesubTree := (DL 8)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl h80_st (A0.setS 1 0) d83 = true := rfl
private def d81_l0 : List DesubTree := d83 :: d81_l1
private theorem d81_l0_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 1 T 0 d81_l0 = true := checkDesubChildren_cons_of d83_ok d81_l1_ok
private def d81 : DesubTree := BS 1 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS10Tbl h80_st A0 d81 = true := checkDesubTree_branchS_of rfl d81_l0_ok
private def h80 : HereWit := HD d81
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,F,T] h80 = true := checkHereWit_deadDesub_of (st' := h80_st) rfl d81_ok
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,F,T] t84 = true := rfl
private def h86 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T,F,F,T] h86 = true := rfl
private def h88 : HereWit := (DF 2)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,T,F,F,T] h88 = true := rfl
private def h90 : HereWit := (HS (SW 2499 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))
private theorem h90_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,F,T,F,F,T] h90 = true := rfl
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,F,T,F,F,T] t91 = true := rfl
private def h93 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 0 1),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T,F,F,T,F,F,T] h93 = true := rfl
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T,F,F,T,F,F,T] t94 = true := rfl
private def h96 : HereWit := (DF 2)
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T,T,F,F,T,F,F,T] h96 = true := rfl
private def h98 : HereWit := (DF 2)
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,T,T,F,F,T,F,F,T] h98 = true := rfl
private def h100 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h100_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,F,T,T,F,F,T,F,F,T] h100 = true := rfl
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,F,T,T,F,F,T,F,F,T] t101 = true := rfl
private def h103 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T,F,F,T,T,F,F,T,F,F,T] h103 = true := rfl
private def t104 : ShortTree := (PR 2 2)
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T,F,F,T,T,F,F,T,F,F,T] t104 = true := rfl
private def t105 : ShortTree := (SL (DF 2))
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T,F,F,T,T,F,F,T,F,F,T] t105 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t105
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,F,T,T,F,F,T,F,F,T] t102 = true := checkShortTree_node_of h103_ok t104_ok t105_ok
private def t99 : ShortTree := SN (some h100) t101 t102
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,T,T,F,F,T,F,F,T] t99 = true := checkShortTree_node_of h100_ok t101_ok t102_ok
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,T,T,F,F,T,F,F,T] t106 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t106
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T,T,F,F,T,F,F,T] t97 = true := checkShortTree_node_of h98_ok t99_ok t106_ok
private def t107 : ShortTree := PF
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T,T,F,F,T,F,F,T] t107 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t107
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T,F,F,T,F,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t107_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,F,T,F,F,T] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,T,F,F,T] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,T,F,F,T] t108 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t108
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T,F,F,T] t87 = true := checkShortTree_node_of h88_ok t89_ok t108_ok
private def h110 : HereWit := (DF 2)
private theorem h110_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T,T,F,F,T] h110 = true := rfl
private def h112 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 0 1),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,T,T,F,F,T] h112 = true := rfl
private def t113 : ShortTree := (PR 2 2)
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,T,T,F,F,T] t113 = true := rfl
private def h115 : HereWit := (DF 2)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_1772 3 [T,F,T,T,F,F,T] h115 = true := rfl
private def h117 : HereWit := (DF 2)
private theorem h117_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,T,F,T,T,F,F,T] h117 = true := rfl
private def h119_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T])] 3)
private def d120_tl : List DesubTree := [(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d120_tl_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 2 d120_tl = true := rfl
private def d121 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(BS 0 [(DG 2 0),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d121_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 1) d121 = true := rfl
private def d120_l1 : List DesubTree := d121 :: d120_tl
private theorem d120_l1_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 1 d120_l1 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (DL 8)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 0) d122 = true := rfl
private def d120_l0 : List DesubTree := d122 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 0 d120_l0 = true := checkDesubChildren_cons_of d122_ok d120_l1_ok
private def d120 : DesubTree := BS 1 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS10Tbl h119_st A0 d120 = true := checkDesubTree_branchS_of rfl d120_l0_ok
private def h119 : HereWit := HD d120
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_1772 3 [F,F,T,F,T,T,F,F,T] h119 = true := checkHereWit_deadDesub_of (st' := h119_st) rfl d120_ok
private def t123 : ShortTree := PF
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,F,T,F,T,T,F,F,T] t123 = true := rfl
private def t124 : ShortTree := (SN (some (DF 7)) (SN (some (DF 2)) (SL (HS (SW 2500 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))) PF) (PR 7 2))
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,F,T,F,T,T,F,F,T] t124 = true := rfl
private def t118 : ShortTree := SN (some h119) t123 t124
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,T,F,T,T,F,F,T] t118 = true := checkShortTree_node_of h119_ok t123_ok t124_ok
private def t125 : ShortTree := PF
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,T,F,T,T,F,F,T] t125 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t125
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T,F,T,T,F,F,T] t116 = true := checkShortTree_node_of h117_ok t118_ok t125_ok
private def t126 : ShortTree := PF
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T,F,T,T,F,F,T] t126 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t126
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,T,T,F,F,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t126_ok
private def t111 : ShortTree := SN (some h112) t113 t114
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T,T,F,F,T] t111 = true := checkShortTree_node_of h112_ok t113_ok t114_ok
private def t127 : ShortTree := PF
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T,T,F,F,T] t127 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t127
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T,F,F,T] t109 = true := checkShortTree_node_of h110_ok t111_ok t127_ok
private def t85 : ShortTree := SN (some h86) t87 t109
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,F,T] t85 = true := checkShortTree_node_of h86_ok t87_ok t109_ok
private def t79 : ShortTree := SN (some h80) t84 t85
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,F,T] t79 = true := checkShortTree_node_of h80_ok t84_ok t85_ok
private def t128 : ShortTree := (PR 7 2)
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,F,T] t128 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t128
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [F,T] t77 = true := checkShortTree_node_of h78_ok t79_ok t128_ok
private def t129 : ShortTree := (PR 2 2)
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T,T] t129 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t129
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [T] t75 = true := checkShortTree_node_of h76_ok t77_ok t129_ok
private def t54 : ShortTree := SN none t55 t75
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1772 3 F [] t54 = true := checkShortTree_node_of rfl t55_ok t75_ok
private theorem st_1772_ok : ∃ st mv, certSigmaS10Tbl.get 1772 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1772) (mv := MF 3 F (LS (SW 2497 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) t54) rfl (checkSigmaMove_freeze_of rfl rfl t54_ok)

private def sl4 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (PR 9 1)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1773 sl4 = true := rfl

private def st_1774 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T]] [T] [])] 1)
private def t130 : ShortTree := (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (SN (some (DF 3)) (SN (some (DF 6)) (PR 9 1) (PR 6 2)) (PR 3 2)))
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_1774 2 F [] t130 = true := rfl
private theorem st_1774_ok : ∃ st mv, certSigmaS10Tbl.get 1774 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1774) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t130) rfl (checkSigmaMove_freeze_of rfl rfl t130_ok)

private def sl5 : List SigmaMove := [
  (MF 2 F (LS (SW 2501 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 6 2) (PR 7 0))) PF) (PR 3 2))) (PR 7 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1775 sl5 = true := rfl

private def st_1776 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,T]] [T] [])] 1)
private def t131 : ShortTree := (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (SN (some (DF 3)) (SN (some (DF 6)) (PR 9 1) (PR 6 2)) (PR 3 2)))
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_1776 2 F [] t131 = true := rfl
private theorem st_1776_ok : ∃ st mv, certSigmaS10Tbl.get 1776 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1776) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t131) rfl (checkSigmaMove_freeze_of rfl rfl t131_ok)

private def st_1777 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t132 : ShortTree := (SN none (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_1777 2 F [] t132 = true := rfl
private theorem st_1777_ok : ∃ st mv, certSigmaS10Tbl.get 1777 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1777) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t132) rfl (checkSigmaMove_freeze_of rfl rfl t132_ok)

private def sl6 : List SigmaMove := [
  (MF 2 T (LS (SW 2502 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1778 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (PR 7 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1779 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 9 1) (SN (some (DF 3)) (SN (some (DF 6)) (PR 7 0) (PR 6 2)) (PR 3 2))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1780 sl8 = true := rfl

private def st_1781 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t133 : ShortTree := (SN none (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1781 2 F [] t133 = true := rfl
private theorem st_1781_ok : ∃ st mv, certSigmaS10Tbl.get 1781 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1781) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t133) rfl (checkSigmaMove_freeze_of rfl rfl t133_ok)

private def sl9 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (PR 7 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1782 sl9 = true := rfl

private def st_1783 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t134 : ShortTree := (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (SN (some (DF 3)) (SN (some (DF 6)) (PR 7 0) (PR 6 2)) (PR 3 2)))
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_1783 2 F [] t134 = true := rfl
private theorem st_1783_ok : ∃ st mv, certSigmaS10Tbl.get 1783 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1783) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t134) rfl (checkSigmaMove_freeze_of rfl rfl t134_ok)

private def sl10 : List SigmaMove := [
  (MF 2 F (LS (SW 2503 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (PR 7 0) (SN (some (DF 3)) (SN (some (DF 6)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 9 1) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 6)) (PR 7 0) (PR 6 2))) PF) PF)) PF))) (PR 6 2)) (PR 3 2))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1784 sl10 = true := rfl

private def st_1785 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t136 : ShortTree := (PL 3 0)
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [F] t136 = true := rfl
private def h138 : HereWit := (DF 2)
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_1785 1 [T] h138 = true := rfl
private def h140 : HereWit := (DF 2)
private theorem h140_ok : checkHereWit certSigmaS10Tbl st_1785 1 [T,F] h140 = true := rfl
private def h142 : HereWit := (DF 5)
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_1785 1 [T,F,F] h142 = true := rfl
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,F,F,F] t143 = true := rfl
private def h145 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1785 1 [T,F,F,T] h145 = true := rfl
private def t146 : ShortTree := (SN (some (DF 3)) (PL 3 0) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 5)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,F,F,T,F] t146 = true := rfl
private def t147 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 3)) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,F,F,T,T] t147 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,F,F,T] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t141 : ShortTree := SN (some h142) t143 t144
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,F,F] t141 = true := checkShortTree_node_of h142_ok t143_ok t144_ok
private def t148 : ShortTree := (PL 2 1)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,F,T] t148 = true := rfl
private def t139 : ShortTree := SN (some h140) t141 t148
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,F] t139 = true := checkShortTree_node_of h140_ok t141_ok t148_ok
private def t149 : ShortTree := (PL 2 1)
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T,T] t149 = true := rfl
private def t137 : ShortTree := SN (some h138) t139 t149
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [T] t137 = true := checkShortTree_node_of h138_ok t139_ok t149_ok
private def t135 : ShortTree := SN none t136 t137
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_1785 1 T [] t135 = true := checkShortTree_node_of rfl t136_ok t137_ok
private theorem st_1785_ok : ∃ st mv, certSigmaS10Tbl.get 1785 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1785) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t135) rfl (checkSigmaMove_freeze_of rfl rfl t135_ok)

private def st_1786 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 1)
private def t151 : ShortTree := (PL 3 0)
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [F] t151 = true := rfl
private def h153 : HereWit := (DF 2)
private theorem h153_ok : checkHereWit certSigmaS10Tbl st_1786 1 [T] h153 = true := rfl
private def h155 : HereWit := (DF 2)
private theorem h155_ok : checkHereWit certSigmaS10Tbl st_1786 1 [T,F] h155 = true := rfl
private def h157 : HereWit := (DF 3)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_1786 1 [T,F,F] h157 = true := rfl
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,F,F,F] t158 = true := rfl
private def h160 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_1786 1 [T,F,F,T] h160 = true := rfl
private def t161 : ShortTree := (SN (some (DF 3)) (PL 3 0) (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 5)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,F,F,T,F] t161 = true := rfl
private def t162 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 3)) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,F,F,T,T] t162 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,F,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,F,F] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t163 : ShortTree := (PL 2 1)
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,F,T] t163 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t163
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t163_ok
private def t164 : ShortTree := (PL 2 1)
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T,T] t164 = true := rfl
private def t152 : ShortTree := SN (some h153) t154 t164
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [T] t152 = true := checkShortTree_node_of h153_ok t154_ok t164_ok
private def t150 : ShortTree := SN none t151 t152
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_1786 1 T [] t150 = true := checkShortTree_node_of rfl t151_ok t152_ok
private theorem st_1786_ok : ∃ st mv, certSigmaS10Tbl.get 1786 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1786) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t150) rfl (checkSigmaMove_freeze_of rfl rfl t150_ok)

private def sl11 : List SigmaMove := [
  (MF 2 F (LS (SW 2504 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) (SN none (SN (some (DF 7)) (PR 6 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 6 2) (PR 7 0))) PF) (PR 2 2))) (PR 7 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1787 sl11 = true := rfl

private def st_1788 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def lst_1788 : SState := ⟨st_1788.frags, setBit4 st_1788.lmask 1⟩
private def d165_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d165_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1788 A0 0 T 2 d165_tl = true := rfl
private def d166 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d166_ok : checkDesubTree certSigmaS10Tbl lst_1788 (A0.setS 0 1) d166 = true := rfl
private def d165_l1 : List DesubTree := d166 :: d165_tl
private theorem d165_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1788 A0 0 T 1 d165_l1 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d167 : DesubTree := (DL 0)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl lst_1788 (A0.setS 0 0) d167 = true := rfl
private def d165_l0 : List DesubTree := d167 :: d165_l1
private theorem d165_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1788 A0 0 T 0 d165_l0 = true := checkDesubChildren_cons_of d167_ok d165_l1_ok
private def d165 : DesubTree := BS 0 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS10Tbl lst_1788 A0 d165 = true := checkDesubTree_branchS_of rfl d165_l0_ok
private def h170 : HereWit := (DF 3)
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_1788 1 [F] h170 = true := rfl
private def h172 : HereWit := (DF 5)
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_1788 1 [F,F] h172 = true := rfl
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,F] t173 = true := rfl
private def h175 : HereWit := (DF 3)
private theorem h175_ok : checkHereWit certSigmaS10Tbl st_1788 1 [F,F,T] h175 = true := rfl
private def h177 : HereWit := (DF 3)
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_1788 1 [F,F,T,F] h177 = true := rfl
private def h179 : HereWit := (DF 3)
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_1788 1 [F,F,T,F,F] h179 = true := rfl
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,F,F,F] t180 = true := rfl
private def h182 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h182_ok : checkHereWit certSigmaS10Tbl st_1788 1 [F,F,T,F,F,T] h182 = true := rfl
private def t183 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SL (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF)))
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,F,F,T,F] t183 = true := rfl
private def t184 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 3)) PF) PF)) PF) PF)
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,F,F,T,T] t184 = true := rfl
private def t181 : ShortTree := SN (some h182) t183 t184
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,F,F,T] t181 = true := checkShortTree_node_of h182_ok t183_ok t184_ok
private def t178 : ShortTree := SN (some h179) t180 t181
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,F,F] t178 = true := checkShortTree_node_of h179_ok t180_ok t181_ok
private def t185 : ShortTree := (PL 3 0)
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,F,T] t185 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t185
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,F] t176 = true := checkShortTree_node_of h177_ok t178_ok t185_ok
private def t186 : ShortTree := (PL 3 0)
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T,T] t186 = true := rfl
private def t174 : ShortTree := SN (some h175) t176 t186
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F,T] t174 = true := checkShortTree_node_of h175_ok t176_ok t186_ok
private def t171 : ShortTree := SN (some h172) t173 t174
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,F] t171 = true := checkShortTree_node_of h172_ok t173_ok t174_ok
private def t187 : ShortTree := (PL 3 0)
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F,T] t187 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t187
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [F] t169 = true := checkShortTree_node_of h170_ok t171_ok t187_ok
private def t188 : ShortTree := (PL 3 0)
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [T] t188 = true := rfl
private def t168 : ShortTree := SN none t169 t188
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1788 1 T [] t168 = true := checkShortTree_node_of rfl t169_ok t188_ok
private theorem st_1788_ok : ∃ st mv, certSigmaS10Tbl.get 1788 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1788) (mv := MF 1 T (LD d165) t168) rfl (checkSigmaMove_freeze_of rfl d165_ok t168_ok)

private def st_1789 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t189 : ShortTree := (SN none (SN (some (DF 7)) (PR 6 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (PR 6 2)) PF))) PF) (PR 2 2))) (PR 7 0))
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1789 2 F [] t189 = true := rfl
private theorem st_1789_ok : ∃ st mv, certSigmaS10Tbl.get 1789 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1789) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t189) rfl (checkSigmaMove_freeze_of rfl rfl t189_ok)

private def sl12 : List SigmaMove := [
  (MF 2 T (LS (SW 2505 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) (SN none (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1790 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (PR 7 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 3)) (PR 5 1) (PR 3 0)) (SN (some (DF 2)) (SN (some (DF 3)) (PR 3 0) (PR 5 1)) (PR 2 2))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1791 sl13 = true := rfl

private def st_1793 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t190 : ShortTree := (SN none (SN (some (DF 7)) (PR 6 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (PR 6 2)) PF))) PF) (PR 2 2))) (PR 7 0))
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_1793 2 F [] t190 = true := rfl
private theorem st_1793_ok : ∃ st mv, certSigmaS10Tbl.get 1793 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1793) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t190) rfl (checkSigmaMove_freeze_of rfl rfl t190_ok)

private def sl14 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (PR 7 0))),
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (SN (some (DF 2)) (SN (some (DF 6)) (PR 7 0) (PR 6 2)) (PR 2 2))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1794 sl14 = true := rfl

private def st_1796 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t191 : ShortTree := (SN none (SN (some (DF 3)) (SN (some (DF 3)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 3)) PF (SN (some (HS (SW 2507 0 2 0 0 [0,3,1,2,4,5,6,7,8]))) (PL 3 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 3)) PF) PF)) PF) PF))) (PL 3 0)) (PL 3 0))) (PL 3 0)) (PL 3 0))
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_1796 1 T [] t191 = true := rfl
private theorem st_1796_ok : ∃ st mv, certSigmaS10Tbl.get 1796 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1796) (mv := MF 1 T (LS (SW 2506 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t191) rfl (checkSigmaMove_freeze_of rfl rfl t191_ok)

private def st_1797 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,3,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,1,3] [[T],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 3)
private def h194 : HereWit := (DF 7)
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F] h194 = true := rfl
private def t195 : ShortTree := (PR 7 1)
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F] t195 = true := rfl
private def h197 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,F] h197 = true := rfl
private def h199 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h199_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,T,F] h199 = true := rfl
private def h201 : HereWit := (DF 1)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,F,T,F] h201 = true := rfl
private def t202 : ShortTree := PF
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,F,T,F] t202 = true := rfl
private def h204 : HereWit := (DF 7)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,F,F,T,F] h204 = true := rfl
private def t205 : ShortTree := (PR 7 1)
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,F,F,T,F] t205 = true := rfl
private def h207 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h207_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,T,F,F,T,F] h207 = true := rfl
private def t208 : ShortTree := (SN (some (DF 1)) (PR 1 2) (PR 7 1))
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,T,F,F,T,F] t208 = true := rfl
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,T,F,F,T,F] t209 = true := rfl
private def t206 : ShortTree := SN (some h207) t208 t209
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,F,F,T,F] t206 = true := checkShortTree_node_of h207_ok t208_ok t209_ok
private def t203 : ShortTree := SN (some h204) t205 t206
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,F,T,F] t203 = true := checkShortTree_node_of h204_ok t205_ok t206_ok
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,T,F] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,T,F] t210 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t210
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,F] t198 = true := checkShortTree_node_of h199_ok t200_ok t210_ok
private def t211 : ShortTree := (PR 1 2)
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,F] t211 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t211
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F] t196 = true := checkShortTree_node_of h197_ok t198_ok t211_ok
private def t193 : ShortTree := SN (some h194) t195 t196
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F] t193 = true := checkShortTree_node_of h194_ok t195_ok t196_ok
private def h213 : HereWit := (HS (SW 3627 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T] h213 = true := rfl
private def h215 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,T] h215 = true := rfl
private def h217 : HereWit := (DF 1)
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,F,T] h217 = true := rfl
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,F,T] t218 = true := rfl
private def h220 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h220_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,F,F,T] h220 = true := rfl
private def h222 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,T,F,F,T] h222 = true := rfl
private def h224 : HereWit := (DF 1)
private theorem h224_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,F,T,F,F,T] h224 = true := rfl
private def t225 : ShortTree := PF
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,F,T,F,F,T] t225 = true := rfl
private def h227 : HereWit := (DF 1)
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,F,F,T,F,F,T] h227 = true := rfl
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,F,F,T,F,F,T] t228 = true := rfl
private def h230 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,T,F,F,T,F,F,T] h230 = true := rfl
private def h232 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h232_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,T,T,F,F,T,F,F,T] h232 = true := rfl
private def t233 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (HS (SW 2509 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))))
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,T,T,F,F,T,F,F,T] t233 = true := rfl
private def t234 : ShortTree := PF
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,T,T,F,F,T,F,F,T] t234 = true := rfl
private def t231 : ShortTree := SN (some h232) t233 t234
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,T,F,F,T,F,F,T] t231 = true := checkShortTree_node_of h232_ok t233_ok t234_ok
private def t235 : ShortTree := PF
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,T,F,F,T,F,F,T] t235 = true := rfl
private def t229 : ShortTree := SN (some h230) t231 t235
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,F,F,T,F,F,T] t229 = true := checkShortTree_node_of h230_ok t231_ok t235_ok
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,F,T,F,F,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t223 : ShortTree := SN (some h224) t225 t226
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,T,F,F,T] t223 = true := checkShortTree_node_of h224_ok t225_ok t226_ok
private def t236 : ShortTree := PF
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,T,F,F,T] t236 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t236
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,F,F,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t236_ok
private def h238 : HereWit := (HS (SW 2510 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,T,F,F,T] h238 = true := rfl
private def h240 : HereWit := (DF 1)
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,T,T,F,F,T] h240 = true := rfl
private def t241 : ShortTree := (PR 1 2)
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,T,T,F,F,T] t241 = true := rfl
private def h243 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h243_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,F,T,T,F,F,T] h243 = true := rfl
private def h245 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h245_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,T,F,T,T,F,F,T] h245 = true := rfl
private def h247 : HereWit := (DF 1)
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,F,T,F,T,T,F,F,T] h247 = true := rfl
private def t248 : ShortTree := PF
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,F,T,F,T,T,F,F,T] t248 = true := rfl
private def h250 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h250_ok : checkHereWit certSigmaS10Tbl st_1797 2 [T,F,F,T,F,T,T,F,F,T] h250 = true := rfl
private def h252 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_1797 2 [F,T,F,F,T,F,T,T,F,F,T] h252 = true := rfl
private def t253 : ShortTree := (SL (DF 1))
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,T,F,F,T,F,T,T,F,F,T] t253 = true := rfl
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,T,F,F,T,F,T,T,F,F,T] t254 = true := rfl
private def t251 : ShortTree := SN (some h252) t253 t254
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,F,F,T,F,T,T,F,F,T] t251 = true := checkShortTree_node_of h252_ok t253_ok t254_ok
private def t255 : ShortTree := (PR 7 1)
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,F,F,T,F,T,T,F,F,T] t255 = true := rfl
private def t249 : ShortTree := SN (some h250) t251 t255
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,F,T,F,T,T,F,F,T] t249 = true := checkShortTree_node_of h250_ok t251_ok t255_ok
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,T,F,T,T,F,F,T] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t256 : ShortTree := PF
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,T,F,T,T,F,F,T] t256 = true := rfl
private def t244 : ShortTree := SN (some h245) t246 t256
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,F,T,T,F,F,T] t244 = true := checkShortTree_node_of h245_ok t246_ok t256_ok
private def t257 : ShortTree := PF
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,F,T,T,F,F,T] t257 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t257
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,T,T,F,F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t257_ok
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T,T,F,F,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,T,F,F,T] t258 = true := rfl
private def t237 : ShortTree := SN (some h238) t239 t258
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T,F,F,T] t237 = true := checkShortTree_node_of h238_ok t239_ok t258_ok
private def t219 : ShortTree := SN (some h220) t221 t237
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,F,T] t219 = true := checkShortTree_node_of h220_ok t221_ok t237_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,F,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t259 : ShortTree := (PR 7 1)
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,F,T] t259 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t259
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [F,T] t214 = true := checkShortTree_node_of h215_ok t216_ok t259_ok
private def t260 : ShortTree := (PR 1 2)
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T,T] t260 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t260
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [T] t212 = true := checkShortTree_node_of h213_ok t214_ok t260_ok
private def t192 : ShortTree := SN none t193 t212
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_1797 2 F [] t192 = true := checkShortTree_node_of rfl t193_ok t212_ok
private theorem st_1797_ok : ∃ st mv, certSigmaS10Tbl.get 1797 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1797) (mv := MF 2 F (LS (SW 2508 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) t192) rfl (checkSigmaMove_freeze_of rfl rfl t192_ok)

private def st_1798 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t262 : ShortTree := (SN (some (DF 6)) (PR 6 2) (PR 7 0))
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [F] t262 = true := rfl
private def h264 : HereWit := (HS (SW 3707 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_1798 2 [T] h264 = true := rfl
private def h266 : HereWit := (DF 7)
private theorem h266_ok : checkHereWit certSigmaS10Tbl st_1798 2 [F,T] h266 = true := rfl
private def h268 : HereWit := (DF 3)
private theorem h268_ok : checkHereWit certSigmaS10Tbl st_1798 2 [F,F,T] h268 = true := rfl
private def t269 : ShortTree := PF
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [F,F,F,T] t269 = true := rfl
private def h271 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_1798 2 [T,F,F,T] h271 = true := rfl
private def t272 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (DF 7)))) PF) PF))) PF)
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [F,T,F,F,T] t272 = true := rfl
private def t273 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 6 2))) PF) PF)) PF)
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [T,T,F,F,T] t273 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [T,F,F,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [F,F,T] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t274 : ShortTree := (PR 6 2)
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [T,F,T] t274 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t274
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [F,T] t265 = true := checkShortTree_node_of h266_ok t267_ok t274_ok
private def t275 : ShortTree := (PR 3 2)
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [T,T] t275 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t275
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [T] t263 = true := checkShortTree_node_of h264_ok t265_ok t275_ok
private def t261 : ShortTree := SN none t262 t263
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1798 2 F [] t261 = true := checkShortTree_node_of rfl t262_ok t263_ok
private theorem st_1798_ok : ∃ st mv, certSigmaS10Tbl.get 1798 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1798) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t261) rfl (checkSigmaMove_freeze_of rfl rfl t261_ok)

private def st_1799 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 1)
private def t277 : ShortTree := (PR 9 1)
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [F] t277 = true := rfl
private def h279 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h279_ok : checkHereWit certSigmaS10Tbl st_1799 2 [T] h279 = true := rfl
private def h281 : HereWit := (DF 7)
private theorem h281_ok : checkHereWit certSigmaS10Tbl st_1799 2 [F,T] h281 = true := rfl
private def h283 : HereWit := (DF 3)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_1799 2 [F,F,T] h283 = true := rfl
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [F,F,F,T] t284 = true := rfl
private def h286 : HereWit := (DF 7)
private theorem h286_ok : checkHereWit certSigmaS10Tbl st_1799 2 [T,F,F,T] h286 = true := rfl
private def t287 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (DF 7)))) PF) PF))) PF)
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [F,T,F,F,T] t287 = true := rfl
private def h289 : HereWit := (DF 7)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_1799 2 [T,T,F,F,T] h289 = true := rfl
private def t290 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 6 2))) PF) PF))
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [F,T,T,F,F,T] t290 = true := rfl
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [T,T,T,F,F,T] t291 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [T,T,F,F,T] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t285 : ShortTree := SN (some h286) t287 t288
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [T,F,F,T] t285 = true := checkShortTree_node_of h286_ok t287_ok t288_ok
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [F,F,T] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t292 : ShortTree := (PR 6 2)
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [T,F,T] t292 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t292
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [F,T] t280 = true := checkShortTree_node_of h281_ok t282_ok t292_ok
private def t293 : ShortTree := (PR 3 2)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [T,T] t293 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t293
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [T] t278 = true := checkShortTree_node_of h279_ok t280_ok t293_ok
private def t276 : ShortTree := SN none t277 t278
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_1799 2 F [] t276 = true := checkShortTree_node_of rfl t277_ok t278_ok
private theorem st_1799_ok : ∃ st mv, certSigmaS10Tbl.get 1799 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1799) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t276) rfl (checkSigmaMove_freeze_of rfl rfl t276_ok)

private def st_1800 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 1)
private def t294 : ShortTree := (SN none (SN (some (DF 6)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 5 2) (PR 6 0))) PF) (PR 6 0))) (PR 6 0))
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1800 2 F [] t294 = true := rfl
private theorem st_1800_ok : ∃ st mv, certSigmaS10Tbl.get 1800 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1800) (mv := MF 2 F (LD (BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 7 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 6),(DL 6),(DL 6),(DL 6)])) t294) rfl (checkSigmaMove_freeze_of rfl rfl t294_ok)

private def st_1801 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def t296 : ShortTree := (SN (some (DF 6)) (PR 6 2) (PR 7 0))
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [F] t296 = true := rfl
private def h298 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h298_ok : checkHereWit certSigmaS10Tbl st_1801 2 [T] h298 = true := rfl
private def h300 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_1801 2 [F,T] h300 = true := rfl
private def h302 : HereWit := (DF 3)
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_1801 2 [F,F,T] h302 = true := rfl
private def t303 : ShortTree := PF
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [F,F,F,T] t303 = true := rfl
private def h305 : HereWit := (DF 7)
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_1801 2 [T,F,F,T] h305 = true := rfl
private def t306 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (DF 9)))) PF) PF))) PF)
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [F,T,F,F,T] t306 = true := rfl
private def h308 : HereWit := (DF 9)
private theorem h308_ok : checkHereWit certSigmaS10Tbl st_1801 2 [T,T,F,F,T] h308 = true := rfl
private def t309 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 6 2))) PF) PF))
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [F,T,T,F,F,T] t309 = true := rfl
private def t310 : ShortTree := PF
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [T,T,T,F,F,T] t310 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t310
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [T,T,F,F,T] t307 = true := checkShortTree_node_of h308_ok t309_ok t310_ok
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [T,F,F,T] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [F,F,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t311 : ShortTree := (PR 6 2)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [T,F,T] t311 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t311
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [F,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t311_ok
private def t312 : ShortTree := (PR 3 2)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [T,T] t312 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t312
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [T] t297 = true := checkShortTree_node_of h298_ok t299_ok t312_ok
private def t295 : ShortTree := SN none t296 t297
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_1801 2 F [] t295 = true := checkShortTree_node_of rfl t296_ok t297_ok
private theorem st_1801_ok : ∃ st mv, certSigmaS10Tbl.get 1801 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1801) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t295) rfl (checkSigmaMove_freeze_of rfl rfl t295_ok)

private def st_1802 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t313 : ShortTree := (SN none (SN (some (DF 6)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (PR 6 0) (PR 5 2)) PF))) PF) (PR 6 0))) (PR 6 0))
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_1802 2 F [] t313 = true := rfl
private theorem st_1802_ok : ∃ st mv, certSigmaS10Tbl.get 1802 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1802) (mv := MF 2 F (LD (BS 2 [(DL 6),(BP 0 [(DR 0),(DR 0),(DG 7 1),(DR 0),(DG 7 1),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t313) rfl (checkSigmaMove_freeze_of rfl rfl t313_ok)

private def st_1803 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t315 : ShortTree := (PL 7 0)
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [F] t315 = true := rfl
private def h317 : HereWit := (DF 7)
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_1803 2 [T] h317 = true := rfl
private def t318 : ShortTree := (PL 7 0)
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,F] t318 = true := rfl
private def h320 : HereWit := (DF 3)
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_1803 2 [T,T] h320 = true := rfl
private def h322 : HereWit := (DF 3)
private theorem h322_ok : checkHereWit certSigmaS10Tbl st_1803 2 [T,T,F] h322 = true := rfl
private def h324 : HereWit := (DF 6)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_1803 2 [T,T,F,F] h324 = true := rfl
private def t325 : ShortTree := PF
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,T,F,F,F] t325 = true := rfl
private def t326 : ShortTree := (SN (some (HS (SW 2512 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SL (DF 3)))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,T,F,F,T] t326 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,T,F,F] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,T,F,T] t327 = true := rfl
private def t321 : ShortTree := SN (some h322) t323 t327
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,T,F] t321 = true := checkShortTree_node_of h322_ok t323_ok t327_ok
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,T,T] t328 = true := rfl
private def t319 : ShortTree := SN (some h320) t321 t328
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T,T] t319 = true := checkShortTree_node_of h320_ok t321_ok t328_ok
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [T] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t314 : ShortTree := SN none t315 t316
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_1803 2 T [] t314 = true := checkShortTree_node_of rfl t315_ok t316_ok
private theorem st_1803_ok : ∃ st mv, certSigmaS10Tbl.get 1803 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1803) (mv := MF 2 T (LS (SW 2511 2 0 1 0 [7,9,8,0,3,1,2,4,6,5])) t314) rfl (checkSigmaMove_freeze_of rfl rfl t314_ok)

private def sl15 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 3 0)) (PR 3 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1804 sl15 = true := rfl

private def st_1805 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t329 : ShortTree := (SN none (SN (some (DF 4)) (PR 6 1) (PR 4 0)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 4)]))) (SN (some (DF 4)) (PR 4 0) (PR 6 1)) (PR 2 2)))
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_1805 1 F [] t329 = true := rfl
private theorem st_1805_ok : ∃ st mv, certSigmaS10Tbl.get 1805 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1805) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def st_1806 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t330 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) (PR 2 2) (PR 6 1)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1806 1 F [] t330 = true := rfl
private theorem st_1806_ok : ∃ st mv, certSigmaS10Tbl.get 1806 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1806) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t330) rfl (checkSigmaMove_freeze_of rfl rfl t330_ok)

private def sl16 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 3 0)) (PR 3 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 3 0)) (SN (some (DF 3)) (SN (some (DF 3)) (PR 3 0) (PR 2 2)) (PR 3 0))))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1807 sl16 = true := rfl

private def st_1809 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t331 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2514 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2515 0 2 0 0 [4,0,2,1,3,5,6,7,8])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_1809 1 T [] t331 = true := rfl
private theorem st_1809_ok : ∃ st mv, certSigmaS10Tbl.get 1809 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1809) (mv := MF 1 T (LS (SW 2513 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) t331) rfl (checkSigmaMove_freeze_of rfl rfl t331_ok)

private def st_1810 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 3)
private def h334 : HereWit := (HS (SW 3702 2 0 1 0 [9,5,6,7,1,2,0,8,3,4]))
private theorem h334_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F] h334 = true := rfl
private def t335 : ShortTree := (PR 9 1)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F] t335 = true := rfl
private def h337 : HereWit := (DF 2)
private theorem h337_ok : checkHereWit certSigmaS10Tbl st_1810 3 [T,F] h337 = true := rfl
private def h339 : HereWit := (DF 2)
private theorem h339_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,T,F] h339 = true := rfl
private def h341_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F])] 3)
private def d342 : DesubTree := (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DL 7),(DL 0),(DL 0),(DL 0)])
private theorem d342_ok : checkDesubTree certSigmaS10Tbl h341_st A0 d342 = true := rfl
private def h341 : HereWit := HD d342
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,F,T,F] h341 = true := checkHereWit_deadDesub_of (st' := h341_st) rfl d342_ok
private def t343 : ShortTree := PF
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,F,T,F] t343 = true := rfl
private def t344 : ShortTree := (SN (some (HS (SW 2517 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))) (PR 9 1) (SN (some (DF 2)) (SN (some (DF 9)) (PR 2 2) (PR 9 1)) PF))
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,F,T,F] t344 = true := rfl
private def t340 : ShortTree := SN (some h341) t343 t344
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,T,F] t340 = true := checkShortTree_node_of h341_ok t343_ok t344_ok
private def t345 : ShortTree := PF
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,T,F] t345 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t345
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,T,F] t338 = true := checkShortTree_node_of h339_ok t340_ok t345_ok
private def t346 : ShortTree := (PR 2 2)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,T,F] t346 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t346
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F] t336 = true := checkShortTree_node_of h337_ok t338_ok t346_ok
private def t333 : ShortTree := SN (some h334) t335 t336
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F] t333 = true := checkShortTree_node_of h334_ok t335_ok t336_ok
private def h348 : HereWit := (DF 2)
private theorem h348_ok : checkHereWit certSigmaS10Tbl st_1810 3 [T] h348 = true := rfl
private def h350 : HereWit := (DF 9)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,T] h350 = true := rfl
private def h352_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [2] [] [T,F,F,T,F] [T,F,F,T])] 3)
private def d353 : DesubTree := (BS 0 [(DL 7),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)])
private theorem d353_ok : checkDesubTree certSigmaS10Tbl h352_st A0 d353 = true := rfl
private def h352 : HereWit := HD d353
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,F,T] h352 = true := checkHereWit_deadDesub_of (st' := h352_st) rfl d353_ok
private def t354 : ShortTree := PF
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,F,T] t354 = true := rfl
private def h356 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h356_ok : checkHereWit certSigmaS10Tbl st_1810 3 [T,F,F,T] h356 = true := rfl
private def h358 : HereWit := (DF 2)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,T,F,F,T] h358 = true := rfl
private def h360 : HereWit := (HS (SW 2518 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))
private theorem h360_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,F,T,F,F,T] h360 = true := rfl
private def t361 : ShortTree := PF
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,F,T,F,F,T] t361 = true := rfl
private def h363 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_1810 3 [T,F,F,T,F,F,T] h363 = true := rfl
private def t364 : ShortTree := PF
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,T,F,F,T,F,F,T] t364 = true := rfl
private def h366 : HereWit := (DF 2)
private theorem h366_ok : checkHereWit certSigmaS10Tbl st_1810 3 [T,T,F,F,T,F,F,T] h366 = true := rfl
private def h368 : HereWit := (DF 2)
private theorem h368_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,T,T,F,F,T,F,F,T] h368 = true := rfl
private def h370 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,F,T,T,F,F,T,F,F,T] h370 = true := rfl
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,F,T,T,F,F,T,F,F,T] t371 = true := rfl
private def t372 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (PR 2 2) (SL (DF 2)))
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,F,T,T,F,F,T,F,F,T] t372 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,T,T,F,F,T,F,F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t373 : ShortTree := PF
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,T,T,F,F,T,F,F,T] t373 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t373
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,T,T,F,F,T,F,F,T] t367 = true := checkShortTree_node_of h368_ok t369_ok t373_ok
private def t374 : ShortTree := PF
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,T,T,F,F,T,F,F,T] t374 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t374
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,T,F,F,T,F,F,T] t365 = true := checkShortTree_node_of h366_ok t367_ok t374_ok
private def t362 : ShortTree := SN (some h363) t364 t365
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,F,T,F,F,T] t362 = true := checkShortTree_node_of h363_ok t364_ok t365_ok
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,T,F,F,T] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,T,F,F,T] t375 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t375
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,T,F,F,T] t357 = true := checkShortTree_node_of h358_ok t359_ok t375_ok
private def h377 : HereWit := (DF 2)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_1810 3 [T,T,F,F,T] h377 = true := rfl
private def h379 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,T,T,F,F,T] h379 = true := rfl
private def t380 : ShortTree := (PR 2 2)
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,T,T,F,F,T] t380 = true := rfl
private def h382 : HereWit := (DF 2)
private theorem h382_ok : checkHereWit certSigmaS10Tbl st_1810 3 [T,F,T,T,F,F,T] h382 = true := rfl
private def h384 : HereWit := (DF 2)
private theorem h384_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,T,F,T,T,F,F,T] h384 = true := rfl
private def h386_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T])] 3)
private def d387 : DesubTree := (BS 0 [(DL 7),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)])
private theorem d387_ok : checkDesubTree certSigmaS10Tbl h386_st A0 d387 = true := rfl
private def h386 : HereWit := HD d387
private theorem h386_ok : checkHereWit certSigmaS10Tbl st_1810 3 [F,F,T,F,T,T,F,F,T] h386 = true := checkHereWit_deadDesub_of (st' := h386_st) rfl d387_ok
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,F,T,F,T,T,F,F,T] t388 = true := rfl
private def t389 : ShortTree := (SN (some (DF 9)) (SN (some (DF 2)) (SL (HS (SW 2519 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))) PF) (PR 9 1))
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,F,T,F,T,T,F,F,T] t389 = true := rfl
private def t385 : ShortTree := SN (some h386) t388 t389
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,T,F,T,T,F,F,T] t385 = true := checkShortTree_node_of h386_ok t388_ok t389_ok
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,T,F,T,T,F,F,T] t390 = true := rfl
private def t383 : ShortTree := SN (some h384) t385 t390
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,T,F,T,T,F,F,T] t383 = true := checkShortTree_node_of h384_ok t385_ok t390_ok
private def t391 : ShortTree := PF
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,T,F,T,T,F,F,T] t391 = true := rfl
private def t381 : ShortTree := SN (some h382) t383 t391
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,T,T,F,F,T] t381 = true := checkShortTree_node_of h382_ok t383_ok t391_ok
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,T,T,F,F,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t392 : ShortTree := PF
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,T,T,F,F,T] t392 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t392
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,T,F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t392_ok
private def t355 : ShortTree := SN (some h356) t357 t376
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,F,T] t355 = true := checkShortTree_node_of h356_ok t357_ok t376_ok
private def t351 : ShortTree := SN (some h352) t354 t355
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,F,T] t351 = true := checkShortTree_node_of h352_ok t354_ok t355_ok
private def t393 : ShortTree := (PR 9 1)
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,F,T] t393 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t393
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [F,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t393_ok
private def t394 : ShortTree := (PR 2 2)
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T,T] t394 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t394
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [T] t347 = true := checkShortTree_node_of h348_ok t349_ok t394_ok
private def t332 : ShortTree := SN none t333 t347
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1810 3 F [] t332 = true := checkShortTree_node_of rfl t333_ok t347_ok
private theorem st_1810_ok : ∃ st mv, certSigmaS10Tbl.get 1810 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1810) (mv := MF 3 F (LS (SW 2516 3 0 1 2 [7,8,9,2,0,1,4,3,5,6])) t332) rfl (checkSigmaMove_freeze_of rfl rfl t332_ok)

private def st_1811 : SState := (SS [(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [2] [] [T,F,T] [T,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 1)
private def t395 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (PR 9 1))
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_1811 2 F [] t395 = true := rfl
private theorem st_1811_ok : ∃ st mv, certSigmaS10Tbl.get 1811 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1811) (mv := MF 2 F (LD (BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DG 9 0),(DR 6),(DG 9 0),(DR 6),(DR 6),(DG 9 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6)])) t395) rfl (checkSigmaMove_freeze_of rfl rfl t395_ok)

private def st_1812 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T]] [T] [])] 1)
private def lst_1812 : SState := ⟨st_1812.frags, setBit4 st_1812.lmask 2⟩
private def d396_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DG 9 0),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d396_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1812 A0 2 T 6 d396_tl = true := rfl
private def d397 : DesubTree := (DL 6)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl lst_1812 (A0.setS 2 5) d397 = true := rfl
private def d396_l5 : List DesubTree := d397 :: d396_tl
private theorem d396_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1812 A0 2 T 5 d396_l5 = true := checkDesubChildren_cons_of d397_ok d396_tl_ok
private def d398 : DesubTree := (DL 6)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl lst_1812 (A0.setS 2 4) d398 = true := rfl
private def d396_l4 : List DesubTree := d398 :: d396_l5
private theorem d396_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1812 A0 2 T 4 d396_l4 = true := checkDesubChildren_cons_of d398_ok d396_l5_ok
private def d399 : DesubTree := (DL 6)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl lst_1812 (A0.setS 2 3) d399 = true := rfl
private def d396_l3 : List DesubTree := d399 :: d396_l4
private theorem d396_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1812 A0 2 T 3 d396_l3 = true := checkDesubChildren_cons_of d399_ok d396_l4_ok
private def d400 : DesubTree := (DL 6)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl lst_1812 (A0.setS 2 2) d400 = true := rfl
private def d396_l2 : List DesubTree := d400 :: d396_l3
private theorem d396_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1812 A0 2 T 2 d396_l2 = true := checkDesubChildren_cons_of d400_ok d396_l3_ok
private def d401 : DesubTree := (DL 6)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl lst_1812 (A0.setS 2 1) d401 = true := rfl
private def d396_l1 : List DesubTree := d401 :: d396_l2
private theorem d396_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1812 A0 2 T 1 d396_l1 = true := checkDesubChildren_cons_of d401_ok d396_l2_ok
private def d402 : DesubTree := (DL 6)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl lst_1812 (A0.setS 2 0) d402 = true := rfl
private def d396_l0 : List DesubTree := d402 :: d396_l1
private theorem d396_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1812 A0 2 T 0 d396_l0 = true := checkDesubChildren_cons_of d402_ok d396_l1_ok
private def d396 : DesubTree := BS 2 d396_l0
private theorem d396_ok : checkDesubTree certSigmaS10Tbl lst_1812 A0 d396 = true := checkDesubTree_branchS_of rfl d396_l0_ok
private def t403 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (SN (some (DF 2)) (SN (some (DF 6)) (PR 9 1) (PR 8 1)) (PR 2 2)))
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_1812 2 F [] t403 = true := rfl
private theorem st_1812_ok : ∃ st mv, certSigmaS10Tbl.get 1812 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1812) (mv := MF 2 F (LD d396) t403) rfl (checkSigmaMove_freeze_of rfl d396_ok t403_ok)

private def sl17 : List SigmaMove := [
  (MF 2 F (LS (SW 2520 2 0 1 0 [6,9,7,8,2,0,1,3,4,5])) (SN none (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 8 1) (PR 6 0))) PF) (PR 2 2))) (PR 6 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1813 sl17 = true := rfl

private def st_1814 : SState := (SS [(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,T]] [T] [])] 1)
private def lst_1814 : SState := ⟨st_1814.frags, setBit4 st_1814.lmask 2⟩
private def d404_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d404_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1814 A0 2 T 2 d404_tl = true := rfl
private def d405 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DG 9 0),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d405_ok : checkDesubTree certSigmaS10Tbl lst_1814 (A0.setS 2 1) d405 = true := rfl
private def d404_l1 : List DesubTree := d405 :: d404_tl
private theorem d404_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1814 A0 2 T 1 d404_l1 = true := checkDesubChildren_cons_of d405_ok d404_tl_ok
private def d406 : DesubTree := (DL 6)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl lst_1814 (A0.setS 2 0) d406 = true := rfl
private def d404_l0 : List DesubTree := d406 :: d404_l1
private theorem d404_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1814 A0 2 T 0 d404_l0 = true := checkDesubChildren_cons_of d406_ok d404_l1_ok
private def d404 : DesubTree := BS 2 d404_l0
private theorem d404_ok : checkDesubTree certSigmaS10Tbl lst_1814 A0 d404 = true := checkDesubTree_branchS_of rfl d404_l0_ok
private def t407 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (SN (some (DF 2)) (SN (some (DF 6)) (PR 9 1) (PR 8 1)) (PR 2 2)))
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_1814 2 F [] t407 = true := rfl
private theorem st_1814_ok : ∃ st mv, certSigmaS10Tbl.get 1814 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1814) (mv := MF 2 F (LD d404) t407) rfl (checkSigmaMove_freeze_of rfl d404_ok t407_ok)

private def st_1815 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t408 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (PR 8 1)) PF))) PF) (PR 2 2))) (PR 6 0))
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_1815 2 F [] t408 = true := rfl
private theorem st_1815_ok : ∃ st mv, certSigmaS10Tbl.get 1815 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1815) (mv := MF 2 F (LD (BS 2 [(DL 6),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 9 0),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t408) rfl (checkSigmaMove_freeze_of rfl rfl t408_ok)

private def sl18 : List SigmaMove := [
  (MF 2 T (LS (SW 2521 2 0 1 0 [6,9,7,8,2,0,1,3,4,5])) (SN none (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 6))) PF) PF))) (PL 6 0))) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1816 sl18 = true := rfl

private def st_1817 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [2] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t409 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (PR 6 0))
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_1817 2 F [] t409 = true := rfl
private theorem st_1817_ok : ∃ st mv, certSigmaS10Tbl.get 1817 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1817) (mv := MF 2 F (LD (BS 2 [(DL 6),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t409) rfl (checkSigmaMove_freeze_of rfl rfl t409_ok)

private def st_1818 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t410 : ShortTree := (SN none (PR 9 1) (SN (some (DF 2)) (SN (some (DF 6)) (PR 6 0) (PR 8 1)) (PR 2 2)))
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1818 2 F [] t410 = true := rfl
private theorem st_1818_ok : ∃ st mv, certSigmaS10Tbl.get 1818 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1818) (mv := MF 2 F (LD (BS 2 [(DL 6),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(DG 9 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t410) rfl (checkSigmaMove_freeze_of rfl rfl t410_ok)

private def st_1819 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t411 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (PR 8 1)) PF))) PF) (PR 2 2))) (PR 6 0))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_1819 2 F [] t411 = true := rfl
private theorem st_1819_ok : ∃ st mv, certSigmaS10Tbl.get 1819 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1819) (mv := MF 2 F (LD (BS 2 [(DL 6),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t411) rfl (checkSigmaMove_freeze_of rfl rfl t411_ok)

private def st_1820 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [F] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t412 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (PR 6 0))
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1820 2 F [] t412 = true := rfl
private theorem st_1820_ok : ∃ st mv, certSigmaS10Tbl.get 1820 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1820) (mv := MF 2 F (LD (BS 2 [(DL 6),(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t412) rfl (checkSigmaMove_freeze_of rfl rfl t412_ok)

private def st_1821 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def lst_1821 : SState := ⟨st_1821.frags, setBit4 st_1821.lmask 2⟩
private def d413_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d413_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1821 A0 2 T 2 d413_tl = true := rfl
private def d414 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d414_ok : checkDesubTree certSigmaS10Tbl lst_1821 (A0.setS 2 1) d414 = true := rfl
private def d413_l1 : List DesubTree := d414 :: d413_tl
private theorem d413_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1821 A0 2 T 1 d413_l1 = true := checkDesubChildren_cons_of d414_ok d413_tl_ok
private def d415 : DesubTree := (DL 6)
private theorem d415_ok : checkDesubTree certSigmaS10Tbl lst_1821 (A0.setS 2 0) d415 = true := rfl
private def d413_l0 : List DesubTree := d415 :: d413_l1
private theorem d413_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1821 A0 2 T 0 d413_l0 = true := checkDesubChildren_cons_of d415_ok d413_l1_ok
private def d413 : DesubTree := BS 2 d413_l0
private theorem d413_ok : checkDesubTree certSigmaS10Tbl lst_1821 A0 d413 = true := checkDesubTree_branchS_of rfl d413_l0_ok
private def t416 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (SN (some (DF 2)) (SN (some (DF 6)) (PR 6 0) (PR 8 1)) (PR 2 2)))
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1821 2 F [] t416 = true := rfl
private theorem st_1821_ok : ∃ st mv, certSigmaS10Tbl.get 1821 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1821) (mv := MF 2 F (LD d413) t416) rfl (checkSigmaMove_freeze_of rfl d413_ok t416_ok)

private def sl19 : List SigmaMove := [
  (MF 2 F (LS (SW 2522 2 0 1 0 [6,9,7,8,2,0,1,3,4,5])) (SN none (PR 6 0) (SN (some (DF 2)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 9 1) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 6 0) (PR 8 1))) PF) PF)) PF))) (PR 6 0)) (PR 2 2))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1822 sl19 = true := rfl

private def st_1823 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,T] [T,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t418 : ShortTree := (PL 7 0)
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [F] t418 = true := rfl
private def h420 : HereWit := (DF 3)
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_1823 2 [T] h420 = true := rfl
private def h422 : HereWit := (DF 3)
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_1823 2 [T,F] h422 = true := rfl
private def h424 : HereWit := (DF 6)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_1823 2 [T,F,F] h424 = true := rfl
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,F,F,F] t425 = true := rfl
private def h427 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_1823 2 [T,F,F,T] h427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,F,F,T,F] t428 = true := rfl
private def t429 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 6)) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,F,F,T,T] t429 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,F,F,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,F,F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t430 : ShortTree := (PL 3 1)
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,F,T] t430 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t430
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,F] t421 = true := checkShortTree_node_of h422_ok t423_ok t430_ok
private def t431 : ShortTree := (PL 3 1)
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T,T] t431 = true := rfl
private def t419 : ShortTree := SN (some h420) t421 t431
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [T] t419 = true := checkShortTree_node_of h420_ok t421_ok t431_ok
private def t417 : ShortTree := SN none t418 t419
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1823 2 T [] t417 = true := checkShortTree_node_of rfl t418_ok t419_ok
private theorem st_1823_ok : ∃ st mv, certSigmaS10Tbl.get 1823 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1823) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t417) rfl (checkSigmaMove_freeze_of rfl rfl t417_ok)

private def st_1824 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t433 : ShortTree := (PL 7 0)
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [F] t433 = true := rfl
private def h435 : HereWit := (DF 3)
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_1824 2 [T] h435 = true := rfl
private def h437 : HereWit := (DF 3)
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_1824 2 [T,F] h437 = true := rfl
private def h439 : HereWit := (DF 6)
private theorem h439_ok : checkHereWit certSigmaS10Tbl st_1824 2 [T,F,F] h439 = true := rfl
private def t440 : ShortTree := PF
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,F,F,F] t440 = true := rfl
private def h442 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h442_ok : checkHereWit certSigmaS10Tbl st_1824 2 [T,F,F,T] h442 = true := rfl
private def t443 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,F,F,T,F] t443 = true := rfl
private def t444 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 6)) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,F,F,T,T] t444 = true := rfl
private def t441 : ShortTree := SN (some h442) t443 t444
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,F,F,T] t441 = true := checkShortTree_node_of h442_ok t443_ok t444_ok
private def t438 : ShortTree := SN (some h439) t440 t441
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,F,F] t438 = true := checkShortTree_node_of h439_ok t440_ok t441_ok
private def t445 : ShortTree := (PL 3 1)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,F,T] t445 = true := rfl
private def t436 : ShortTree := SN (some h437) t438 t445
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,F] t436 = true := checkShortTree_node_of h437_ok t438_ok t445_ok
private def t446 : ShortTree := (PL 3 1)
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T,T] t446 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t446
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [T] t434 = true := checkShortTree_node_of h435_ok t436_ok t446_ok
private def t432 : ShortTree := SN none t433 t434
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1824 2 T [] t432 = true := checkShortTree_node_of rfl t433_ok t434_ok
private theorem st_1824_ok : ∃ st mv, certSigmaS10Tbl.get 1824 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1824) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t432) rfl (checkSigmaMove_freeze_of rfl rfl t432_ok)

private def sl20 : List SigmaMove := [
  (MF 2 F (LS (SW 2523 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (SN none (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 8 1) (PR 6 0))) PF) (PR 2 2))) (PR 6 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1825 sl20 = true := rfl

private def st_1826 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1826 : SState := ⟨st_1826.frags, setBit4 st_1826.lmask 2⟩
private def d447_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d447_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1826 A0 0 T 2 d447_tl = true := rfl
private def d448 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d448_ok : checkDesubTree certSigmaS10Tbl lst_1826 (A0.setS 0 1) d448 = true := rfl
private def d447_l1 : List DesubTree := d448 :: d447_tl
private theorem d447_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1826 A0 0 T 1 d447_l1 = true := checkDesubChildren_cons_of d448_ok d447_tl_ok
private def d449 : DesubTree := (DL 0)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl lst_1826 (A0.setS 0 0) d449 = true := rfl
private def d447_l0 : List DesubTree := d449 :: d447_l1
private theorem d447_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1826 A0 0 T 0 d447_l0 = true := checkDesubChildren_cons_of d449_ok d447_l1_ok
private def d447 : DesubTree := BS 0 d447_l0
private theorem d447_ok : checkDesubTree certSigmaS10Tbl lst_1826 A0 d447 = true := checkDesubTree_branchS_of rfl d447_l0_ok
private def h452 : HereWit := (DF 7)
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_1826 2 [F] h452 = true := rfl
private def h454 : HereWit := (DF 6)
private theorem h454_ok : checkHereWit certSigmaS10Tbl st_1826 2 [F,F] h454 = true := rfl
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,F] t455 = true := rfl
private def h457 : HereWit := (DF 7)
private theorem h457_ok : checkHereWit certSigmaS10Tbl st_1826 2 [F,F,T] h457 = true := rfl
private def h459 : HereWit := (DF 7)
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_1826 2 [F,F,T,F] h459 = true := rfl
private def h461 : HereWit := (DF 6)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_1826 2 [F,F,T,F,F] h461 = true := rfl
private def t462 : ShortTree := PF
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,F,F,F] t462 = true := rfl
private def h464 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h464_ok : checkHereWit certSigmaS10Tbl st_1826 2 [F,F,T,F,F,T] h464 = true := rfl
private def t465 : ShortTree := (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SL (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF)))
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,F,F,T,F] t465 = true := rfl
private def t466 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 6)) PF) PF)) PF) PF)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,F,F,T,T] t466 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t466
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,F,F,T] t463 = true := checkShortTree_node_of h464_ok t465_ok t466_ok
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,F,F] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t467 : ShortTree := (PL 7 0)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,F,T] t467 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t467
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,F] t458 = true := checkShortTree_node_of h459_ok t460_ok t467_ok
private def t468 : ShortTree := (PL 7 0)
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T,T] t468 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t468
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F,T] t456 = true := checkShortTree_node_of h457_ok t458_ok t468_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,F] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t469 : ShortTree := (PL 7 0)
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F,T] t469 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t469
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [F] t451 = true := checkShortTree_node_of h452_ok t453_ok t469_ok
private def t470 : ShortTree := (PL 7 0)
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [T] t470 = true := rfl
private def t450 : ShortTree := SN none t451 t470
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_1826 2 T [] t450 = true := checkShortTree_node_of rfl t451_ok t470_ok
private theorem st_1826_ok : ∃ st mv, certSigmaS10Tbl.get 1826 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1826) (mv := MF 2 T (LD d447) t450) rfl (checkSigmaMove_freeze_of rfl d447_ok t450_ok)

private def st_1827 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t471 : ShortTree := (SN none (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (PR 8 1)) PF))) PF) (PR 2 2))) (PR 6 0))
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1827 2 F [] t471 = true := rfl
private theorem st_1827_ok : ∃ st mv, certSigmaS10Tbl.get 1827 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1827) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t471) rfl (checkSigmaMove_freeze_of rfl rfl t471_ok)

private def sl21 : List SigmaMove := [
  (MF 2 T (LS (SW 2524 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (SN none (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 6))) PF) PF))) (PL 6 0))) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 1828 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (PR 6 0))),
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (SN (some (DF 3)) (SN (some (DF 6)) (PR 7 0) (PR 6 2)) (PR 3 2))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 1829 sl22 = true := rfl

private def st_1831 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t472 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (PR 8 1)) PF))) PF) (PR 2 2))) (PR 6 0))
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_1831 2 F [] t472 = true := rfl
private theorem st_1831_ok : ∃ st mv, certSigmaS10Tbl.get 1831 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1831) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t472) rfl (checkSigmaMove_freeze_of rfl rfl t472_ok)

private def sl23 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (PR 6 0))),
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 6)) (PR 8 1) (PR 6 0)) (SN (some (DF 2)) (SN (some (DF 6)) (PR 6 0) (PR 8 1)) (PR 2 2))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 1832 sl23 = true := rfl

private def st_1834 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t473 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 6)) PF (SN (some (HS (SW 2526 0 1 0 0 [0,7,1,3,2,8,4,6,5]))) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 6)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_1834 2 T [] t473 = true := rfl
private theorem st_1834_ok : ∃ st mv, certSigmaS10Tbl.get 1834 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1834) (mv := MF 2 T (LS (SW 2525 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t473) rfl (checkSigmaMove_freeze_of rfl rfl t473_ok)

private def st_1835 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 3)
private def h476 : HereWit := (HS (SW 3646 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F] h476 = true := rfl
private def h478_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T] [T,F,F]),(SF [3] [] [T,F,F,T] [T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T]] [T] [])] 3)
private def d479_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d479_tl_ok : checkDesubChildren certSigmaS10Tbl h478_st A0 0 T 6 d479_tl = true := rfl
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl h478_st (A0.setS 0 5) d480 = true := rfl
private def d479_l5 : List DesubTree := d480 :: d479_tl
private theorem d479_l5_ok : checkDesubChildren certSigmaS10Tbl h478_st A0 0 T 5 d479_l5 = true := checkDesubChildren_cons_of d480_ok d479_tl_ok
private def d481 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d481_ok : checkDesubTree certSigmaS10Tbl h478_st (A0.setS 0 4) d481 = true := rfl
private def d479_l4 : List DesubTree := d481 :: d479_l5
private theorem d479_l4_ok : checkDesubChildren certSigmaS10Tbl h478_st A0 0 T 4 d479_l4 = true := checkDesubChildren_cons_of d481_ok d479_l5_ok
private def d482 : DesubTree := (DL 0)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl h478_st (A0.setS 0 3) d482 = true := rfl
private def d479_l3 : List DesubTree := d482 :: d479_l4
private theorem d479_l3_ok : checkDesubChildren certSigmaS10Tbl h478_st A0 0 T 3 d479_l3 = true := checkDesubChildren_cons_of d482_ok d479_l4_ok
private def d483 : DesubTree := (DL 0)
private theorem d483_ok : checkDesubTree certSigmaS10Tbl h478_st (A0.setS 0 2) d483 = true := rfl
private def d479_l2 : List DesubTree := d483 :: d479_l3
private theorem d479_l2_ok : checkDesubChildren certSigmaS10Tbl h478_st A0 0 T 2 d479_l2 = true := checkDesubChildren_cons_of d483_ok d479_l3_ok
private def d484 : DesubTree := (DL 6)
private theorem d484_ok : checkDesubTree certSigmaS10Tbl h478_st (A0.setS 0 1) d484 = true := rfl
private def d479_l1 : List DesubTree := d484 :: d479_l2
private theorem d479_l1_ok : checkDesubChildren certSigmaS10Tbl h478_st A0 0 T 1 d479_l1 = true := checkDesubChildren_cons_of d484_ok d479_l2_ok
private def d485_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d485_tl_ok : checkDesubChildren certSigmaS10Tbl h478_st (A0.setS 0 0) 1 F 4 d485_tl = true := rfl
private def d486 : DesubTree := (DG 0 1)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl h478_st ((A0.setS 0 0).setP 1 3) d486 = true := rfl
private def d485_l3 : List DesubTree := d486 :: d485_tl
private theorem d485_l3_ok : checkDesubChildren certSigmaS10Tbl h478_st (A0.setS 0 0) 1 F 3 d485_l3 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d487 : DesubTree := (DG 0 1)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl h478_st ((A0.setS 0 0).setP 1 2) d487 = true := rfl
private def d485_l2 : List DesubTree := d487 :: d485_l3
private theorem d485_l2_ok : checkDesubChildren certSigmaS10Tbl h478_st (A0.setS 0 0) 1 F 2 d485_l2 = true := checkDesubChildren_cons_of d487_ok d485_l3_ok
private def d488 : DesubTree := (DG 0 1)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl h478_st ((A0.setS 0 0).setP 1 1) d488 = true := rfl
private def d485_l1 : List DesubTree := d488 :: d485_l2
private theorem d485_l1_ok : checkDesubChildren certSigmaS10Tbl h478_st (A0.setS 0 0) 1 F 1 d485_l1 = true := checkDesubChildren_cons_of d488_ok d485_l2_ok
private def d489 : DesubTree := (DG 0 1)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl h478_st ((A0.setS 0 0).setP 1 0) d489 = true := rfl
private def d485_l0 : List DesubTree := d489 :: d485_l1
private theorem d485_l0_ok : checkDesubChildren certSigmaS10Tbl h478_st (A0.setS 0 0) 1 F 0 d485_l0 = true := checkDesubChildren_cons_of d489_ok d485_l1_ok
private def d485 : DesubTree := BP 1 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS10Tbl h478_st (A0.setS 0 0) d485 = true := checkDesubTree_branchP_of rfl d485_l0_ok
private def d479_l0 : List DesubTree := d485 :: d479_l1
private theorem d479_l0_ok : checkDesubChildren certSigmaS10Tbl h478_st A0 0 T 0 d479_l0 = true := checkDesubChildren_cons_of d485_ok d479_l1_ok
private def d479 : DesubTree := BS 0 d479_l0
private theorem d479_ok : checkDesubTree certSigmaS10Tbl h478_st A0 d479 = true := checkDesubTree_branchS_of rfl d479_l0_ok
private def h478 : HereWit := HD d479
private theorem h478_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F] h478 = true := checkHereWit_deadDesub_of (st' := h478_st) rfl d479_ok
private def t490 : ShortTree := PF
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,F] t490 = true := rfl
private def h492_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [3] [] [T,F,F,T,T] [T,F,F,T]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,T]] [T] [])] 3)
private def d493_tl : List DesubTree := [(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d493_tl_ok : checkDesubChildren certSigmaS10Tbl h492_st A0 0 T 2 d493_tl = true := rfl
private def d494 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d494_ok : checkDesubTree certSigmaS10Tbl h492_st (A0.setS 0 1) d494 = true := rfl
private def d493_l1 : List DesubTree := d494 :: d493_tl
private theorem d493_l1_ok : checkDesubChildren certSigmaS10Tbl h492_st A0 0 T 1 d493_l1 = true := checkDesubChildren_cons_of d494_ok d493_tl_ok
private def d495 : DesubTree := (DL 6)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl h492_st (A0.setS 0 0) d495 = true := rfl
private def d493_l0 : List DesubTree := d495 :: d493_l1
private theorem d493_l0_ok : checkDesubChildren certSigmaS10Tbl h492_st A0 0 T 0 d493_l0 = true := checkDesubChildren_cons_of d495_ok d493_l1_ok
private def d493 : DesubTree := BS 0 d493_l0
private theorem d493_ok : checkDesubTree certSigmaS10Tbl h492_st A0 d493 = true := checkDesubTree_branchS_of rfl d493_l0_ok
private def h492 : HereWit := HD d493
private theorem h492_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T] h492 = true := checkHereWit_deadDesub_of (st' := h492_st) rfl d493_ok
private def h497_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [3] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,F,T]] [T] [])] 3)
private def d498_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d498_tl_ok : checkDesubChildren certSigmaS10Tbl h497_st A0 0 T 6 d498_tl = true := rfl
private def d499 : DesubTree := (DL 0)
private theorem d499_ok : checkDesubTree certSigmaS10Tbl h497_st (A0.setS 0 5) d499 = true := rfl
private def d498_l5 : List DesubTree := d499 :: d498_tl
private theorem d498_l5_ok : checkDesubChildren certSigmaS10Tbl h497_st A0 0 T 5 d498_l5 = true := checkDesubChildren_cons_of d499_ok d498_tl_ok
private def d500 : DesubTree := (DL 6)
private theorem d500_ok : checkDesubTree certSigmaS10Tbl h497_st (A0.setS 0 4) d500 = true := rfl
private def d498_l4 : List DesubTree := d500 :: d498_l5
private theorem d498_l4_ok : checkDesubChildren certSigmaS10Tbl h497_st A0 0 T 4 d498_l4 = true := checkDesubChildren_cons_of d500_ok d498_l5_ok
private def d501 : DesubTree := (DL 0)
private theorem d501_ok : checkDesubTree certSigmaS10Tbl h497_st (A0.setS 0 3) d501 = true := rfl
private def d498_l3 : List DesubTree := d501 :: d498_l4
private theorem d498_l3_ok : checkDesubChildren certSigmaS10Tbl h497_st A0 0 T 3 d498_l3 = true := checkDesubChildren_cons_of d501_ok d498_l4_ok
private def d502 : DesubTree := (DL 0)
private theorem d502_ok : checkDesubTree certSigmaS10Tbl h497_st (A0.setS 0 2) d502 = true := rfl
private def d498_l2 : List DesubTree := d502 :: d498_l3
private theorem d498_l2_ok : checkDesubChildren certSigmaS10Tbl h497_st A0 0 T 2 d498_l2 = true := checkDesubChildren_cons_of d502_ok d498_l3_ok
private def d503 : DesubTree := (DL 6)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl h497_st (A0.setS 0 1) d503 = true := rfl
private def d498_l1 : List DesubTree := d503 :: d498_l2
private theorem d498_l1_ok : checkDesubChildren certSigmaS10Tbl h497_st A0 0 T 1 d498_l1 = true := checkDesubChildren_cons_of d503_ok d498_l2_ok
private def d504 : DesubTree := (DL 6)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl h497_st (A0.setS 0 0) d504 = true := rfl
private def d498_l0 : List DesubTree := d504 :: d498_l1
private theorem d498_l0_ok : checkDesubChildren certSigmaS10Tbl h497_st A0 0 T 0 d498_l0 = true := checkDesubChildren_cons_of d504_ok d498_l1_ok
private def d498 : DesubTree := BS 0 d498_l0
private theorem d498_ok : checkDesubTree certSigmaS10Tbl h497_st A0 d498 = true := checkDesubTree_branchS_of rfl d498_l0_ok
private def h497 : HereWit := HD d498
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F] h497 = true := checkHereWit_deadDesub_of (st' := h497_st) rfl d498_ok
private def h506_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [3] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,F,F,T]] [T] [])] 3)
private def d507_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d507_tl_ok : checkDesubChildren certSigmaS10Tbl h506_st A0 0 F 4 d507_tl = true := rfl
private def d508 : DesubTree := (BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d508_ok : checkDesubTree certSigmaS10Tbl h506_st (A0.setP 0 3) d508 = true := rfl
private def d507_l3 : List DesubTree := d508 :: d507_tl
private theorem d507_l3_ok : checkDesubChildren certSigmaS10Tbl h506_st A0 0 F 3 d507_l3 = true := checkDesubChildren_cons_of d508_ok d507_tl_ok
private def d509 : DesubTree := (DR 6)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl h506_st (A0.setP 0 2) d509 = true := rfl
private def d507_l2 : List DesubTree := d509 :: d507_l3
private theorem d507_l2_ok : checkDesubChildren certSigmaS10Tbl h506_st A0 0 F 2 d507_l2 = true := checkDesubChildren_cons_of d509_ok d507_l3_ok
private def d510 : DesubTree := (DR 6)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl h506_st (A0.setP 0 1) d510 = true := rfl
private def d507_l1 : List DesubTree := d510 :: d507_l2
private theorem d507_l1_ok : checkDesubChildren certSigmaS10Tbl h506_st A0 0 F 1 d507_l1 = true := checkDesubChildren_cons_of d510_ok d507_l2_ok
private def d511 : DesubTree := (DR 6)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl h506_st (A0.setP 0 0) d511 = true := rfl
private def d507_l0 : List DesubTree := d511 :: d507_l1
private theorem d507_l0_ok : checkDesubChildren certSigmaS10Tbl h506_st A0 0 F 0 d507_l0 = true := checkDesubChildren_cons_of d511_ok d507_l1_ok
private def d507 : DesubTree := BP 0 d507_l0
private theorem d507_ok : checkDesubTree certSigmaS10Tbl h506_st A0 d507 = true := checkDesubTree_branchP_of rfl d507_l0_ok
private def h506 : HereWit := HD d507
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F] h506 = true := checkHereWit_deadDesub_of (st' := h506_st) rfl d507_ok
private def t512 : ShortTree := PF
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,F] t512 = true := rfl
private def h514 : HereWit := (HS (SW 2528 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h514_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T] h514 = true := rfl
private def h516 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,F] h516 = true := rfl
private def t517 : ShortTree := PF
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,F] t517 = true := rfl
private def h519_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [3] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d520_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS10Tbl h519_st A0 0 T 1 d520_tl = true := rfl
private def d521_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d521_tl_ok : checkDesubChildren certSigmaS10Tbl h519_st (A0.setS 0 0) 1 F 4 d521_tl = true := rfl
private def d522 : DesubTree := (DG 0 1)
private theorem d522_ok : checkDesubTree certSigmaS10Tbl h519_st ((A0.setS 0 0).setP 1 3) d522 = true := rfl
private def d521_l3 : List DesubTree := d522 :: d521_tl
private theorem d521_l3_ok : checkDesubChildren certSigmaS10Tbl h519_st (A0.setS 0 0) 1 F 3 d521_l3 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d523 : DesubTree := (DG 0 1)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl h519_st ((A0.setS 0 0).setP 1 2) d523 = true := rfl
private def d521_l2 : List DesubTree := d523 :: d521_l3
private theorem d521_l2_ok : checkDesubChildren certSigmaS10Tbl h519_st (A0.setS 0 0) 1 F 2 d521_l2 = true := checkDesubChildren_cons_of d523_ok d521_l3_ok
private def d524 : DesubTree := (DG 0 1)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl h519_st ((A0.setS 0 0).setP 1 1) d524 = true := rfl
private def d521_l1 : List DesubTree := d524 :: d521_l2
private theorem d521_l1_ok : checkDesubChildren certSigmaS10Tbl h519_st (A0.setS 0 0) 1 F 1 d521_l1 = true := checkDesubChildren_cons_of d524_ok d521_l2_ok
private def d525 : DesubTree := (DG 0 1)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl h519_st ((A0.setS 0 0).setP 1 0) d525 = true := rfl
private def d521_l0 : List DesubTree := d525 :: d521_l1
private theorem d521_l0_ok : checkDesubChildren certSigmaS10Tbl h519_st (A0.setS 0 0) 1 F 0 d521_l0 = true := checkDesubChildren_cons_of d525_ok d521_l1_ok
private def d521 : DesubTree := BP 1 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS10Tbl h519_st (A0.setS 0 0) d521 = true := checkDesubTree_branchP_of rfl d521_l0_ok
private def d520_l0 : List DesubTree := d521 :: d520_tl
private theorem d520_l0_ok : checkDesubChildren certSigmaS10Tbl h519_st A0 0 T 0 d520_l0 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d520 : DesubTree := BS 0 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS10Tbl h519_st A0 d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def h519 : HereWit := HD d520
private theorem h519_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,F,T] h519 = true := checkHereWit_deadDesub_of (st' := h519_st) rfl d520_ok
private def t526 : ShortTree := PF
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,F] t526 = true := rfl
private def h528 : HereWit := (DF 1)
private theorem h528_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,F,T,T] h528 = true := rfl
private def h530 : HereWit := (DF 1)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,F,T,T,F] h530 = true := rfl
private def h532_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d533_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d533_tl_ok : checkDesubChildren certSigmaS10Tbl h532_st A0 0 F 4 d533_tl = true := rfl
private def d534 : DesubTree := (BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d534_ok : checkDesubTree certSigmaS10Tbl h532_st (A0.setP 0 3) d534 = true := rfl
private def d533_l3 : List DesubTree := d534 :: d533_tl
private theorem d533_l3_ok : checkDesubChildren certSigmaS10Tbl h532_st A0 0 F 3 d533_l3 = true := checkDesubChildren_cons_of d534_ok d533_tl_ok
private def d535 : DesubTree := (DR 6)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl h532_st (A0.setP 0 2) d535 = true := rfl
private def d533_l2 : List DesubTree := d535 :: d533_l3
private theorem d533_l2_ok : checkDesubChildren certSigmaS10Tbl h532_st A0 0 F 2 d533_l2 = true := checkDesubChildren_cons_of d535_ok d533_l3_ok
private def d536 : DesubTree := (DR 6)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl h532_st (A0.setP 0 1) d536 = true := rfl
private def d533_l1 : List DesubTree := d536 :: d533_l2
private theorem d533_l1_ok : checkDesubChildren certSigmaS10Tbl h532_st A0 0 F 1 d533_l1 = true := checkDesubChildren_cons_of d536_ok d533_l2_ok
private def d537 : DesubTree := (DR 6)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl h532_st (A0.setP 0 0) d537 = true := rfl
private def d533_l0 : List DesubTree := d537 :: d533_l1
private theorem d533_l0_ok : checkDesubChildren certSigmaS10Tbl h532_st A0 0 F 0 d533_l0 = true := checkDesubChildren_cons_of d537_ok d533_l1_ok
private def d533 : DesubTree := BP 0 d533_l0
private theorem d533_ok : checkDesubTree certSigmaS10Tbl h532_st A0 d533 = true := checkDesubTree_branchP_of rfl d533_l0_ok
private def h532 : HereWit := HD d533
private theorem h532_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,F,T,T,F,F] h532 = true := checkHereWit_deadDesub_of (st' := h532_st) rfl d533_ok
private def t538 : ShortTree := PF
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,T,F,F,F] t538 = true := rfl
private def t539 : ShortTree := (SL (HS (SW 2529 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,T,F,F,T] t539 = true := rfl
private def t531 : ShortTree := SN (some h532) t538 t539
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,T,F,F] t531 = true := checkShortTree_node_of h532_ok t538_ok t539_ok
private def t540 : ShortTree := PF
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,T,F,T] t540 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t540
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,T,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t540_ok
private def t541 : ShortTree := PF
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,T,T] t541 = true := rfl
private def t527 : ShortTree := SN (some h528) t529 t541
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T,T] t527 = true := checkShortTree_node_of h528_ok t529_ok t541_ok
private def t518 : ShortTree := SN (some h519) t526 t527
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F,T] t518 = true := checkShortTree_node_of h519_ok t526_ok t527_ok
private def t515 : ShortTree := SN (some h516) t517 t518
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,F] t515 = true := checkShortTree_node_of h516_ok t517_ok t518_ok
private def h543 : HereWit := (DF 1)
private theorem h543_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,T] h543 = true := rfl
private def h545 : HereWit := (DF 1)
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,T,F] h545 = true := rfl
private def h547_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d548_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d548_tl_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 0 T 1 d548_tl = true := rfl
private def d549_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d549_tl_ok : checkDesubChildren certSigmaS10Tbl h547_st (A0.setS 0 0) 1 F 4 d549_tl = true := rfl
private def d550 : DesubTree := (DG 0 1)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl h547_st ((A0.setS 0 0).setP 1 3) d550 = true := rfl
private def d549_l3 : List DesubTree := d550 :: d549_tl
private theorem d549_l3_ok : checkDesubChildren certSigmaS10Tbl h547_st (A0.setS 0 0) 1 F 3 d549_l3 = true := checkDesubChildren_cons_of d550_ok d549_tl_ok
private def d551 : DesubTree := (DG 0 1)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl h547_st ((A0.setS 0 0).setP 1 2) d551 = true := rfl
private def d549_l2 : List DesubTree := d551 :: d549_l3
private theorem d549_l2_ok : checkDesubChildren certSigmaS10Tbl h547_st (A0.setS 0 0) 1 F 2 d549_l2 = true := checkDesubChildren_cons_of d551_ok d549_l3_ok
private def d552 : DesubTree := (DG 0 1)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl h547_st ((A0.setS 0 0).setP 1 1) d552 = true := rfl
private def d549_l1 : List DesubTree := d552 :: d549_l2
private theorem d549_l1_ok : checkDesubChildren certSigmaS10Tbl h547_st (A0.setS 0 0) 1 F 1 d549_l1 = true := checkDesubChildren_cons_of d552_ok d549_l2_ok
private def d553 : DesubTree := (DG 0 1)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl h547_st ((A0.setS 0 0).setP 1 0) d553 = true := rfl
private def d549_l0 : List DesubTree := d553 :: d549_l1
private theorem d549_l0_ok : checkDesubChildren certSigmaS10Tbl h547_st (A0.setS 0 0) 1 F 0 d549_l0 = true := checkDesubChildren_cons_of d553_ok d549_l1_ok
private def d549 : DesubTree := BP 1 d549_l0
private theorem d549_ok : checkDesubTree certSigmaS10Tbl h547_st (A0.setS 0 0) d549 = true := checkDesubTree_branchP_of rfl d549_l0_ok
private def d548_l0 : List DesubTree := d549 :: d548_tl
private theorem d548_l0_ok : checkDesubChildren certSigmaS10Tbl h547_st A0 0 T 0 d548_l0 = true := checkDesubChildren_cons_of d549_ok d548_tl_ok
private def d548 : DesubTree := BS 0 d548_l0
private theorem d548_ok : checkDesubTree certSigmaS10Tbl h547_st A0 d548 = true := checkDesubTree_branchS_of rfl d548_l0_ok
private def h547 : HereWit := HD d548
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,T,F,F] h547 = true := checkHereWit_deadDesub_of (st' := h547_st) rfl d548_ok
private def t554 : ShortTree := PF
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,F,F] t554 = true := rfl
private def h556 : HereWit := (DF 1)
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,T,F,F,T] h556 = true := rfl
private def h558 : HereWit := (DF 1)
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,F,T,T,F,F,T,F] h558 = true := rfl
private def t559 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)])))
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,F,T,F,F] t559 = true := rfl
private def t560 : ShortTree := PF
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,F,T,F,T] t560 = true := rfl
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,F,T,F] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t561 : ShortTree := PF
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,F,T,T] t561 = true := rfl
private def t555 : ShortTree := SN (some h556) t557 t561
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,F,T] t555 = true := checkShortTree_node_of h556_ok t557_ok t561_ok
private def t546 : ShortTree := SN (some h547) t554 t555
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,F] t546 = true := checkShortTree_node_of h547_ok t554_ok t555_ok
private def t562 : ShortTree := PF
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F,T] t562 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t562
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,F] t544 = true := checkShortTree_node_of h545_ok t546_ok t562_ok
private def t563 : ShortTree := PF
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T,T] t563 = true := rfl
private def t542 : ShortTree := SN (some h543) t544 t563
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T,T] t542 = true := checkShortTree_node_of h543_ok t544_ok t563_ok
private def t513 : ShortTree := SN (some h514) t515 t542
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F,T] t513 = true := checkShortTree_node_of h514_ok t515_ok t542_ok
private def t505 : ShortTree := SN (some h506) t512 t513
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,F] t505 = true := checkShortTree_node_of h506_ok t512_ok t513_ok
private def h565 : HereWit := (HS (SW 2530 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,T] h565 = true := rfl
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,F] t566 = true := rfl
private def h568 : HereWit := (DF 1)
private theorem h568_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,T,T] h568 = true := rfl
private def h570 : HereWit := (DF 1)
private theorem h570_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,T,T,F] h570 = true := rfl
private def h572_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d573_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d573_tl_ok : checkDesubChildren certSigmaS10Tbl h572_st A0 0 T 6 d573_tl = true := rfl
private def d574 : DesubTree := (DL 0)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl h572_st (A0.setS 0 5) d574 = true := rfl
private def d573_l5 : List DesubTree := d574 :: d573_tl
private theorem d573_l5_ok : checkDesubChildren certSigmaS10Tbl h572_st A0 0 T 5 d573_l5 = true := checkDesubChildren_cons_of d574_ok d573_tl_ok
private def d575 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d575_ok : checkDesubTree certSigmaS10Tbl h572_st (A0.setS 0 4) d575 = true := rfl
private def d573_l4 : List DesubTree := d575 :: d573_l5
private theorem d573_l4_ok : checkDesubChildren certSigmaS10Tbl h572_st A0 0 T 4 d573_l4 = true := checkDesubChildren_cons_of d575_ok d573_l5_ok
private def d576 : DesubTree := (DL 0)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl h572_st (A0.setS 0 3) d576 = true := rfl
private def d573_l3 : List DesubTree := d576 :: d573_l4
private theorem d573_l3_ok : checkDesubChildren certSigmaS10Tbl h572_st A0 0 T 3 d573_l3 = true := checkDesubChildren_cons_of d576_ok d573_l4_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl h572_st (A0.setS 0 2) d577 = true := rfl
private def d573_l2 : List DesubTree := d577 :: d573_l3
private theorem d573_l2_ok : checkDesubChildren certSigmaS10Tbl h572_st A0 0 T 2 d573_l2 = true := checkDesubChildren_cons_of d577_ok d573_l3_ok
private def d578 : DesubTree := (DL 6)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl h572_st (A0.setS 0 1) d578 = true := rfl
private def d573_l1 : List DesubTree := d578 :: d573_l2
private theorem d573_l1_ok : checkDesubChildren certSigmaS10Tbl h572_st A0 0 T 1 d573_l1 = true := checkDesubChildren_cons_of d578_ok d573_l2_ok
private def d579 : DesubTree := (DL 6)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl h572_st (A0.setS 0 0) d579 = true := rfl
private def d573_l0 : List DesubTree := d579 :: d573_l1
private theorem d573_l0_ok : checkDesubChildren certSigmaS10Tbl h572_st A0 0 T 0 d573_l0 = true := checkDesubChildren_cons_of d579_ok d573_l1_ok
private def d573 : DesubTree := BS 0 d573_l0
private theorem d573_ok : checkDesubTree certSigmaS10Tbl h572_st A0 d573 = true := checkDesubTree_branchS_of rfl d573_l0_ok
private def h572 : HereWit := HD d573
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,T,T,F,F] h572 = true := checkHereWit_deadDesub_of (st' := h572_st) rfl d573_ok
private def t580 : ShortTree := PF
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,F,F] t580 = true := rfl
private def h582_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [3] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d583_tl : List DesubTree := [(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS10Tbl h582_st A0 0 T 2 d583_tl = true := rfl
private def d584 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d584_ok : checkDesubTree certSigmaS10Tbl h582_st (A0.setS 0 1) d584 = true := rfl
private def d583_l1 : List DesubTree := d584 :: d583_tl
private theorem d583_l1_ok : checkDesubChildren certSigmaS10Tbl h582_st A0 0 T 1 d583_l1 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d585 : DesubTree := (DL 6)
private theorem d585_ok : checkDesubTree certSigmaS10Tbl h582_st (A0.setS 0 0) d585 = true := rfl
private def d583_l0 : List DesubTree := d585 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS10Tbl h582_st A0 0 T 0 d583_l0 = true := checkDesubChildren_cons_of d585_ok d583_l1_ok
private def d583 : DesubTree := BS 0 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS10Tbl h582_st A0 d583 = true := checkDesubTree_branchS_of rfl d583_l0_ok
private def h582 : HereWit := HD d583
private theorem h582_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,T,T,F,F,T] h582 = true := checkHereWit_deadDesub_of (st' := h582_st) rfl d583_ok
private def h587 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h587_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,F,T,T,F,F,T,F] h587 = true := rfl
private def t588 : ShortTree := PF
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,F,T,F,F] t588 = true := rfl
private def t589 : ShortTree := (SN (some (HS (SW 2531 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SL (DF 1)))
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,F,T,F,T] t589 = true := rfl
private def t586 : ShortTree := SN (some h587) t588 t589
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,F,T,F] t586 = true := checkShortTree_node_of h587_ok t588_ok t589_ok
private def t590 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 2532 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) PF)
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,F,T,T] t590 = true := rfl
private def t581 : ShortTree := SN (some h582) t586 t590
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,F,T] t581 = true := checkShortTree_node_of h582_ok t586_ok t590_ok
private def t571 : ShortTree := SN (some h572) t580 t581
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,F] t571 = true := checkShortTree_node_of h572_ok t580_ok t581_ok
private def t591 : ShortTree := PF
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F,T] t591 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t591
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,F] t569 = true := checkShortTree_node_of h570_ok t571_ok t591_ok
private def t592 : ShortTree := PF
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T,T] t592 = true := rfl
private def t567 : ShortTree := SN (some h568) t569 t592
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t592_ok
private def t564 : ShortTree := SN (some h565) t566 t567
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F,T] t564 = true := checkShortTree_node_of h565_ok t566_ok t567_ok
private def t496 : ShortTree := SN (some h497) t505 t564
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,F] t496 = true := checkShortTree_node_of h497_ok t505_ok t564_ok
private def h594 : HereWit := (DF 1)
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T] h594 = true := rfl
private def h596 : HereWit := (DF 1)
private theorem h596_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T,F] h596 = true := rfl
private def h598 : HereWit := (HS (SW 2533 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T,F,F] h598 = true := rfl
private def t599 : ShortTree := PF
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,F] t599 = true := rfl
private def h601 : HereWit := (DF 1)
private theorem h601_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T,F,F,T] h601 = true := rfl
private def h603 : HereWit := (DF 1)
private theorem h603_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T,F,F,T,F] h603 = true := rfl
private def h605_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d606_tl : List DesubTree := [(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d606_tl_ok : checkDesubChildren certSigmaS10Tbl h605_st A0 0 T 5 d606_tl = true := rfl
private def d607 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d607_ok : checkDesubTree certSigmaS10Tbl h605_st (A0.setS 0 4) d607 = true := rfl
private def d606_l4 : List DesubTree := d607 :: d606_tl
private theorem d606_l4_ok : checkDesubChildren certSigmaS10Tbl h605_st A0 0 T 4 d606_l4 = true := checkDesubChildren_cons_of d607_ok d606_tl_ok
private def d608 : DesubTree := (DL 0)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl h605_st (A0.setS 0 3) d608 = true := rfl
private def d606_l3 : List DesubTree := d608 :: d606_l4
private theorem d606_l3_ok : checkDesubChildren certSigmaS10Tbl h605_st A0 0 T 3 d606_l3 = true := checkDesubChildren_cons_of d608_ok d606_l4_ok
private def d609 : DesubTree := (DL 0)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl h605_st (A0.setS 0 2) d609 = true := rfl
private def d606_l2 : List DesubTree := d609 :: d606_l3
private theorem d606_l2_ok : checkDesubChildren certSigmaS10Tbl h605_st A0 0 T 2 d606_l2 = true := checkDesubChildren_cons_of d609_ok d606_l3_ok
private def d610 : DesubTree := (DL 6)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl h605_st (A0.setS 0 1) d610 = true := rfl
private def d606_l1 : List DesubTree := d610 :: d606_l2
private theorem d606_l1_ok : checkDesubChildren certSigmaS10Tbl h605_st A0 0 T 1 d606_l1 = true := checkDesubChildren_cons_of d610_ok d606_l2_ok
private def d611 : DesubTree := (DL 6)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl h605_st (A0.setS 0 0) d611 = true := rfl
private def d606_l0 : List DesubTree := d611 :: d606_l1
private theorem d606_l0_ok : checkDesubChildren certSigmaS10Tbl h605_st A0 0 T 0 d606_l0 = true := checkDesubChildren_cons_of d611_ok d606_l1_ok
private def d606 : DesubTree := BS 0 d606_l0
private theorem d606_ok : checkDesubTree certSigmaS10Tbl h605_st A0 d606 = true := checkDesubTree_branchS_of rfl d606_l0_ok
private def h605 : HereWit := HD d606
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T,F,F,T,F,F] h605 = true := checkHereWit_deadDesub_of (st' := h605_st) rfl d606_ok
private def t612 : ShortTree := PF
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,F,F] t612 = true := rfl
private def h614 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T,F,F,T,F,F,T] h614 = true := rfl
private def h616_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d617_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS10Tbl h616_st A0 0 T 6 d617_tl = true := rfl
private def d618 : DesubTree := (DL 0)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl h616_st (A0.setS 0 5) d618 = true := rfl
private def d617_l5 : List DesubTree := d618 :: d617_tl
private theorem d617_l5_ok : checkDesubChildren certSigmaS10Tbl h616_st A0 0 T 5 d617_l5 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (DL 6)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl h616_st (A0.setS 0 4) d619 = true := rfl
private def d617_l4 : List DesubTree := d619 :: d617_l5
private theorem d617_l4_ok : checkDesubChildren certSigmaS10Tbl h616_st A0 0 T 4 d617_l4 = true := checkDesubChildren_cons_of d619_ok d617_l5_ok
private def d620 : DesubTree := (DL 0)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl h616_st (A0.setS 0 3) d620 = true := rfl
private def d617_l3 : List DesubTree := d620 :: d617_l4
private theorem d617_l3_ok : checkDesubChildren certSigmaS10Tbl h616_st A0 0 T 3 d617_l3 = true := checkDesubChildren_cons_of d620_ok d617_l4_ok
private def d621 : DesubTree := (DL 0)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl h616_st (A0.setS 0 2) d621 = true := rfl
private def d617_l2 : List DesubTree := d621 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS10Tbl h616_st A0 0 T 2 d617_l2 = true := checkDesubChildren_cons_of d621_ok d617_l3_ok
private def d622 : DesubTree := (DL 6)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl h616_st (A0.setS 0 1) d622 = true := rfl
private def d617_l1 : List DesubTree := d622 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS10Tbl h616_st A0 0 T 1 d617_l1 = true := checkDesubChildren_cons_of d622_ok d617_l2_ok
private def d623 : DesubTree := (DL 6)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl h616_st (A0.setS 0 0) d623 = true := rfl
private def d617_l0 : List DesubTree := d623 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS10Tbl h616_st A0 0 T 0 d617_l0 = true := checkDesubChildren_cons_of d623_ok d617_l1_ok
private def d617 : DesubTree := BS 0 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS10Tbl h616_st A0 d617 = true := checkDesubTree_branchS_of rfl d617_l0_ok
private def h616 : HereWit := HD d617
private theorem h616_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,F,T,T,F,F,T,F,F,T,F] h616 = true := checkHereWit_deadDesub_of (st' := h616_st) rfl d617_ok
private def t624 : ShortTree := PF
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,F,T,F,F] t624 = true := rfl
private def t625 : ShortTree := (SL (HS (SW 2534 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,F,T,F,T] t625 = true := rfl
private def t615 : ShortTree := SN (some h616) t624 t625
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,F,T,F] t615 = true := checkShortTree_node_of h616_ok t624_ok t625_ok
private def t626 : ShortTree := (SN (some (DF 1)) (SL (DF 1)) PF)
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,F,T,T] t626 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t626
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,F,T] t613 = true := checkShortTree_node_of h614_ok t615_ok t626_ok
private def t604 : ShortTree := SN (some h605) t612 t613
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,F] t604 = true := checkShortTree_node_of h605_ok t612_ok t613_ok
private def t627 : ShortTree := PF
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F,T] t627 = true := rfl
private def t602 : ShortTree := SN (some h603) t604 t627
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,F] t602 = true := checkShortTree_node_of h603_ok t604_ok t627_ok
private def t628 : ShortTree := PF
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T,T] t628 = true := rfl
private def t600 : ShortTree := SN (some h601) t602 t628
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F,T] t600 = true := checkShortTree_node_of h601_ok t602_ok t628_ok
private def t597 : ShortTree := SN (some h598) t599 t600
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,F] t597 = true := checkShortTree_node_of h598_ok t599_ok t600_ok
private def t629 : ShortTree := PF
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F,T] t629 = true := rfl
private def t595 : ShortTree := SN (some h596) t597 t629
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,F] t595 = true := checkShortTree_node_of h596_ok t597_ok t629_ok
private def t630 : ShortTree := PF
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T,T] t630 = true := rfl
private def t593 : ShortTree := SN (some h594) t595 t630
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T,T] t593 = true := checkShortTree_node_of h594_ok t595_ok t630_ok
private def t491 : ShortTree := SN (some h492) t496 t593
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F,T] t491 = true := checkShortTree_node_of h492_ok t496_ok t593_ok
private def t477 : ShortTree := SN (some h478) t490 t491
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,F] t477 = true := checkShortTree_node_of h478_ok t490_ok t491_ok
private def h632_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,T,T] [T,F,T]),(SF [3] [] [T,F,T,T] [T,F,T]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,T,T]] [T] [])] 3)
private def d633_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 1 d633_tl = true := rfl
private def d634_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d634_tl_ok : checkDesubChildren certSigmaS10Tbl h632_st (A0.setS 0 0) 1 F 4 d634_tl = true := rfl
private def d635 : DesubTree := (DG 0 1)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl h632_st ((A0.setS 0 0).setP 1 3) d635 = true := rfl
private def d634_l3 : List DesubTree := d635 :: d634_tl
private theorem d634_l3_ok : checkDesubChildren certSigmaS10Tbl h632_st (A0.setS 0 0) 1 F 3 d634_l3 = true := checkDesubChildren_cons_of d635_ok d634_tl_ok
private def d636 : DesubTree := (DG 0 1)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl h632_st ((A0.setS 0 0).setP 1 2) d636 = true := rfl
private def d634_l2 : List DesubTree := d636 :: d634_l3
private theorem d634_l2_ok : checkDesubChildren certSigmaS10Tbl h632_st (A0.setS 0 0) 1 F 2 d634_l2 = true := checkDesubChildren_cons_of d636_ok d634_l3_ok
private def d637 : DesubTree := (DG 0 1)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl h632_st ((A0.setS 0 0).setP 1 1) d637 = true := rfl
private def d634_l1 : List DesubTree := d637 :: d634_l2
private theorem d634_l1_ok : checkDesubChildren certSigmaS10Tbl h632_st (A0.setS 0 0) 1 F 1 d634_l1 = true := checkDesubChildren_cons_of d637_ok d634_l2_ok
private def d638 : DesubTree := (DG 0 1)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl h632_st ((A0.setS 0 0).setP 1 0) d638 = true := rfl
private def d634_l0 : List DesubTree := d638 :: d634_l1
private theorem d634_l0_ok : checkDesubChildren certSigmaS10Tbl h632_st (A0.setS 0 0) 1 F 0 d634_l0 = true := checkDesubChildren_cons_of d638_ok d634_l1_ok
private def d634 : DesubTree := BP 1 d634_l0
private theorem d634_ok : checkDesubTree certSigmaS10Tbl h632_st (A0.setS 0 0) d634 = true := checkDesubTree_branchP_of rfl d634_l0_ok
private def d633_l0 : List DesubTree := d634 :: d633_tl
private theorem d633_l0_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 0 d633_l0 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d633 : DesubTree := BS 0 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS10Tbl h632_st A0 d633 = true := checkDesubTree_branchS_of rfl d633_l0_ok
private def h632 : HereWit := HD d633
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T] h632 = true := checkHereWit_deadDesub_of (st' := h632_st) rfl d633_ok
private def t639 : ShortTree := (PL 1 1)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,F] t639 = true := rfl
private def h641 : HereWit := (DF 1)
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T] h641 = true := rfl
private def h643 : HereWit := (DF 1)
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F] h643 = true := rfl
private def h645 : HereWit := (HS (SW 2535 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h645_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F] h645 = true := rfl
private def t646 : ShortTree := PF
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,F] t646 = true := rfl
private def h648 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h648_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T] h648 = true := rfl
private def h650 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,F] h650 = true := rfl
private def t651 : ShortTree := (PL 1 1)
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,F] t651 = true := rfl
private def h653_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [3] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,T,T,F,F,T,F,T,T]] [T] [])] 3)
private def d654_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS10Tbl h653_st A0 0 T 1 d654_tl = true := rfl
private def d655_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d655_tl_ok : checkDesubChildren certSigmaS10Tbl h653_st (A0.setS 0 0) 1 F 4 d655_tl = true := rfl
private def d656 : DesubTree := (DG 0 1)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl h653_st ((A0.setS 0 0).setP 1 3) d656 = true := rfl
private def d655_l3 : List DesubTree := d656 :: d655_tl
private theorem d655_l3_ok : checkDesubChildren certSigmaS10Tbl h653_st (A0.setS 0 0) 1 F 3 d655_l3 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d657 : DesubTree := (DG 0 1)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl h653_st ((A0.setS 0 0).setP 1 2) d657 = true := rfl
private def d655_l2 : List DesubTree := d657 :: d655_l3
private theorem d655_l2_ok : checkDesubChildren certSigmaS10Tbl h653_st (A0.setS 0 0) 1 F 2 d655_l2 = true := checkDesubChildren_cons_of d657_ok d655_l3_ok
private def d658 : DesubTree := (DG 0 1)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl h653_st ((A0.setS 0 0).setP 1 1) d658 = true := rfl
private def d655_l1 : List DesubTree := d658 :: d655_l2
private theorem d655_l1_ok : checkDesubChildren certSigmaS10Tbl h653_st (A0.setS 0 0) 1 F 1 d655_l1 = true := checkDesubChildren_cons_of d658_ok d655_l2_ok
private def d659 : DesubTree := (DG 0 1)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl h653_st ((A0.setS 0 0).setP 1 0) d659 = true := rfl
private def d655_l0 : List DesubTree := d659 :: d655_l1
private theorem d655_l0_ok : checkDesubChildren certSigmaS10Tbl h653_st (A0.setS 0 0) 1 F 0 d655_l0 = true := checkDesubChildren_cons_of d659_ok d655_l1_ok
private def d655 : DesubTree := BP 1 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS10Tbl h653_st (A0.setS 0 0) d655 = true := checkDesubTree_branchP_of rfl d655_l0_ok
private def d654_l0 : List DesubTree := d655 :: d654_tl
private theorem d654_l0_ok : checkDesubChildren certSigmaS10Tbl h653_st A0 0 T 0 d654_l0 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d654 : DesubTree := BS 0 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS10Tbl h653_st A0 d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def h653 : HereWit := HD d654
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,F,T] h653 = true := checkHereWit_deadDesub_of (st' := h653_st) rfl d654_ok
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,F] t660 = true := rfl
private def h662 : HereWit := (DF 1)
private theorem h662_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,F,T,T] h662 = true := rfl
private def h664 : HereWit := (DF 1)
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,F,T,T,F] h664 = true := rfl
private def h666 : HereWit := (HS (SW 2536 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,F,T,T,F,F] h666 = true := rfl
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,T,F,F,F] t667 = true := rfl
private def t668 : ShortTree := (SL (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)])))
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,T,F,F,T] t668 = true := rfl
private def t665 : ShortTree := SN (some h666) t667 t668
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,T,F,F] t665 = true := checkShortTree_node_of h666_ok t667_ok t668_ok
private def t669 : ShortTree := PF
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,T,F,T] t669 = true := rfl
private def t663 : ShortTree := SN (some h664) t665 t669
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,T,F] t663 = true := checkShortTree_node_of h664_ok t665_ok t669_ok
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,T,T] t670 = true := rfl
private def t661 : ShortTree := SN (some h662) t663 t670
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T,T] t661 = true := checkShortTree_node_of h662_ok t663_ok t670_ok
private def t652 : ShortTree := SN (some h653) t660 t661
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F,T] t652 = true := checkShortTree_node_of h653_ok t660_ok t661_ok
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def h672 : HereWit := (DF 1)
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,T] h672 = true := rfl
private def h674 : HereWit := (DF 1)
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,T,F] h674 = true := rfl
private def h676_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [3] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d677_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d677_tl_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 1 d677_tl = true := rfl
private def d678_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d678_tl_ok : checkDesubChildren certSigmaS10Tbl h676_st (A0.setS 0 0) 1 F 4 d678_tl = true := rfl
private def d679 : DesubTree := (DG 0 1)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl h676_st ((A0.setS 0 0).setP 1 3) d679 = true := rfl
private def d678_l3 : List DesubTree := d679 :: d678_tl
private theorem d678_l3_ok : checkDesubChildren certSigmaS10Tbl h676_st (A0.setS 0 0) 1 F 3 d678_l3 = true := checkDesubChildren_cons_of d679_ok d678_tl_ok
private def d680 : DesubTree := (DG 0 1)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl h676_st ((A0.setS 0 0).setP 1 2) d680 = true := rfl
private def d678_l2 : List DesubTree := d680 :: d678_l3
private theorem d678_l2_ok : checkDesubChildren certSigmaS10Tbl h676_st (A0.setS 0 0) 1 F 2 d678_l2 = true := checkDesubChildren_cons_of d680_ok d678_l3_ok
private def d681 : DesubTree := (DG 0 1)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl h676_st ((A0.setS 0 0).setP 1 1) d681 = true := rfl
private def d678_l1 : List DesubTree := d681 :: d678_l2
private theorem d678_l1_ok : checkDesubChildren certSigmaS10Tbl h676_st (A0.setS 0 0) 1 F 1 d678_l1 = true := checkDesubChildren_cons_of d681_ok d678_l2_ok
private def d682 : DesubTree := (DG 0 1)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl h676_st ((A0.setS 0 0).setP 1 0) d682 = true := rfl
private def d678_l0 : List DesubTree := d682 :: d678_l1
private theorem d678_l0_ok : checkDesubChildren certSigmaS10Tbl h676_st (A0.setS 0 0) 1 F 0 d678_l0 = true := checkDesubChildren_cons_of d682_ok d678_l1_ok
private def d678 : DesubTree := BP 1 d678_l0
private theorem d678_ok : checkDesubTree certSigmaS10Tbl h676_st (A0.setS 0 0) d678 = true := checkDesubTree_branchP_of rfl d678_l0_ok
private def d677_l0 : List DesubTree := d678 :: d677_tl
private theorem d677_l0_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 0 d677_l0 = true := checkDesubChildren_cons_of d678_ok d677_tl_ok
private def d677 : DesubTree := BS 0 d677_l0
private theorem d677_ok : checkDesubTree certSigmaS10Tbl h676_st A0 d677 = true := checkDesubTree_branchS_of rfl d677_l0_ok
private def h676 : HereWit := HD d677
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_1835 2 [F,T,T,F,F,T,T,F,F] h676 = true := checkHereWit_deadDesub_of (st' := h676_st) rfl d677_ok
private def t683 : ShortTree := PF
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,T,F,F,F] t683 = true := rfl
private def t684 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 2537 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) PF)
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,T,F,F,T] t684 = true := rfl
private def t675 : ShortTree := SN (some h676) t683 t684
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,T,F,F] t675 = true := checkShortTree_node_of h676_ok t683_ok t684_ok
private def t685 : ShortTree := PF
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,T,F,T] t685 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t685
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,T,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t685_ok
private def t686 : ShortTree := PF
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,T,T] t686 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t686
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T,T] t671 = true := checkShortTree_node_of h672_ok t673_ok t686_ok
private def t647 : ShortTree := SN (some h648) t649 t671
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F,T] t647 = true := checkShortTree_node_of h648_ok t649_ok t671_ok
private def t644 : ShortTree := SN (some h645) t646 t647
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,F] t644 = true := checkShortTree_node_of h645_ok t646_ok t647_ok
private def t687 : ShortTree := PF
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F,T] t687 = true := rfl
private def t642 : ShortTree := SN (some h643) t644 t687
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,F] t642 = true := checkShortTree_node_of h643_ok t644_ok t687_ok
private def t688 : ShortTree := PF
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T,T] t688 = true := rfl
private def t640 : ShortTree := SN (some h641) t642 t688
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T,T] t640 = true := checkShortTree_node_of h641_ok t642_ok t688_ok
private def t631 : ShortTree := SN (some h632) t639 t640
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F,T] t631 = true := checkShortTree_node_of h632_ok t639_ok t640_ok
private def t475 : ShortTree := SN (some h476) t477 t631
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [F] t475 = true := checkShortTree_node_of h476_ok t477_ok t631_ok
private def h690 : HereWit := (DF 1)
private theorem h690_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T] h690 = true := rfl
private def h692 : HereWit := (DF 1)
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F] h692 = true := rfl
private def h694_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,T,F,F,T] [T,T,F,F]),(SF [3] [] [T,T,F,F,T] [T,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,T,F,F,T]] [T] [])] 3)
private def d695_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d695_tl_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 4 d695_tl = true := rfl
private def d696 : DesubTree := (DR 6)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 3) d696 = true := rfl
private def d695_l3 : List DesubTree := d696 :: d695_tl
private theorem d695_l3_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 3 d695_l3 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d697_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d697_tl_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 2) 1 T 5 d697_tl = true := rfl
private def d698 : DesubTree := (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d698_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 2).setS 1 4) d698 = true := rfl
private def d697_l4 : List DesubTree := d698 :: d697_tl
private theorem d697_l4_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 2) 1 T 4 d697_l4 = true := checkDesubChildren_cons_of d698_ok d697_tl_ok
private def d699 : DesubTree := (DG 0 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 2).setS 1 3) d699 = true := rfl
private def d697_l3 : List DesubTree := d699 :: d697_l4
private theorem d697_l3_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 2) 1 T 3 d697_l3 = true := checkDesubChildren_cons_of d699_ok d697_l4_ok
private def d700 : DesubTree := (DG 0 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 2).setS 1 2) d700 = true := rfl
private def d697_l2 : List DesubTree := d700 :: d697_l3
private theorem d697_l2_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 2) 1 T 2 d697_l2 = true := checkDesubChildren_cons_of d700_ok d697_l3_ok
private def d701 : DesubTree := (DG 0 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 2).setS 1 1) d701 = true := rfl
private def d697_l1 : List DesubTree := d701 :: d697_l2
private theorem d697_l1_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 2) 1 T 1 d697_l1 = true := checkDesubChildren_cons_of d701_ok d697_l2_ok
private def d702 : DesubTree := (DG 0 0)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 2).setS 1 0) d702 = true := rfl
private def d697_l0 : List DesubTree := d702 :: d697_l1
private theorem d697_l0_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 2) 1 T 0 d697_l0 = true := checkDesubChildren_cons_of d702_ok d697_l1_ok
private def d697 : DesubTree := BS 1 d697_l0
private theorem d697_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 2) d697 = true := checkDesubTree_branchS_of rfl d697_l0_ok
private def d695_l2 : List DesubTree := d697 :: d695_l3
private theorem d695_l2_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 2 d695_l2 = true := checkDesubChildren_cons_of d697_ok d695_l3_ok
private def d703 : DesubTree := (DR 6)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 1) d703 = true := rfl
private def d695_l1 : List DesubTree := d703 :: d695_l2
private theorem d695_l1_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 1 d695_l1 = true := checkDesubChildren_cons_of d703_ok d695_l2_ok
private def d704 : DesubTree := (DR 6)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 0) d704 = true := rfl
private def d695_l0 : List DesubTree := d704 :: d695_l1
private theorem d695_l0_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 0 d695_l0 = true := checkDesubChildren_cons_of d704_ok d695_l1_ok
private def d695 : DesubTree := BP 0 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS10Tbl h694_st A0 d695 = true := checkDesubTree_branchP_of rfl d695_l0_ok
private def h694 : HereWit := HD d695
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F] h694 = true := checkHereWit_deadDesub_of (st' := h694_st) rfl d695_ok
private def t705 : ShortTree := PF
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,F] t705 = true := rfl
private def h707 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T] h707 = true := rfl
private def h709 : HereWit := (HS (SW 2538 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F] h709 = true := rfl
private def h711 : HereWit := (HS (SW 2539 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h711_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,F] h711 = true := rfl
private def t712 : ShortTree := PF
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,F] t712 = true := rfl
private def h714 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,F,T] h714 = true := rfl
private def h716 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,F,T,F] h716 = true := rfl
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,F,F] t717 = true := rfl
private def h719_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [3] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d720_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d720_tl_ok : checkDesubChildren certSigmaS10Tbl h719_st A0 0 T 1 d720_tl = true := rfl
private def d721_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d721_tl_ok : checkDesubChildren certSigmaS10Tbl h719_st (A0.setS 0 0) 1 F 4 d721_tl = true := rfl
private def d722 : DesubTree := (DG 0 1)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl h719_st ((A0.setS 0 0).setP 1 3) d722 = true := rfl
private def d721_l3 : List DesubTree := d722 :: d721_tl
private theorem d721_l3_ok : checkDesubChildren certSigmaS10Tbl h719_st (A0.setS 0 0) 1 F 3 d721_l3 = true := checkDesubChildren_cons_of d722_ok d721_tl_ok
private def d723 : DesubTree := (DG 0 1)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl h719_st ((A0.setS 0 0).setP 1 2) d723 = true := rfl
private def d721_l2 : List DesubTree := d723 :: d721_l3
private theorem d721_l2_ok : checkDesubChildren certSigmaS10Tbl h719_st (A0.setS 0 0) 1 F 2 d721_l2 = true := checkDesubChildren_cons_of d723_ok d721_l3_ok
private def d724 : DesubTree := (DG 0 1)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl h719_st ((A0.setS 0 0).setP 1 1) d724 = true := rfl
private def d721_l1 : List DesubTree := d724 :: d721_l2
private theorem d721_l1_ok : checkDesubChildren certSigmaS10Tbl h719_st (A0.setS 0 0) 1 F 1 d721_l1 = true := checkDesubChildren_cons_of d724_ok d721_l2_ok
private def d725 : DesubTree := (DG 0 1)
private theorem d725_ok : checkDesubTree certSigmaS10Tbl h719_st ((A0.setS 0 0).setP 1 0) d725 = true := rfl
private def d721_l0 : List DesubTree := d725 :: d721_l1
private theorem d721_l0_ok : checkDesubChildren certSigmaS10Tbl h719_st (A0.setS 0 0) 1 F 0 d721_l0 = true := checkDesubChildren_cons_of d725_ok d721_l1_ok
private def d721 : DesubTree := BP 1 d721_l0
private theorem d721_ok : checkDesubTree certSigmaS10Tbl h719_st (A0.setS 0 0) d721 = true := checkDesubTree_branchP_of rfl d721_l0_ok
private def d720_l0 : List DesubTree := d721 :: d720_tl
private theorem d720_l0_ok : checkDesubChildren certSigmaS10Tbl h719_st A0 0 T 0 d720_l0 = true := checkDesubChildren_cons_of d721_ok d720_tl_ok
private def d720 : DesubTree := BS 0 d720_l0
private theorem d720_ok : checkDesubTree certSigmaS10Tbl h719_st A0 d720 = true := checkDesubTree_branchS_of rfl d720_l0_ok
private def h719 : HereWit := HD d720
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,F,T,F,T] h719 = true := checkHereWit_deadDesub_of (st' := h719_st) rfl d720_ok
private def t726 : ShortTree := PF
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,F,T,F] t726 = true := rfl
private def t727 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 2540 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) PF)
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,F,T,T] t727 = true := rfl
private def t718 : ShortTree := SN (some h719) t726 t727
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,F,T] t718 = true := checkShortTree_node_of h719_ok t726_ok t727_ok
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,F] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def h729 : HereWit := (DF 1)
private theorem h729_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,F,T,T] h729 = true := rfl
private def h731 : HereWit := (DF 1)
private theorem h731_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,F,T,T,F] h731 = true := rfl
private def h733_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [3] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d734_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d734_tl_ok : checkDesubChildren certSigmaS10Tbl h733_st A0 0 T 1 d734_tl = true := rfl
private def d735_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d735_tl_ok : checkDesubChildren certSigmaS10Tbl h733_st (A0.setS 0 0) 1 F 4 d735_tl = true := rfl
private def d736 : DesubTree := (DG 0 1)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl h733_st ((A0.setS 0 0).setP 1 3) d736 = true := rfl
private def d735_l3 : List DesubTree := d736 :: d735_tl
private theorem d735_l3_ok : checkDesubChildren certSigmaS10Tbl h733_st (A0.setS 0 0) 1 F 3 d735_l3 = true := checkDesubChildren_cons_of d736_ok d735_tl_ok
private def d737 : DesubTree := (DG 0 1)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl h733_st ((A0.setS 0 0).setP 1 2) d737 = true := rfl
private def d735_l2 : List DesubTree := d737 :: d735_l3
private theorem d735_l2_ok : checkDesubChildren certSigmaS10Tbl h733_st (A0.setS 0 0) 1 F 2 d735_l2 = true := checkDesubChildren_cons_of d737_ok d735_l3_ok
private def d738 : DesubTree := (DG 0 1)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl h733_st ((A0.setS 0 0).setP 1 1) d738 = true := rfl
private def d735_l1 : List DesubTree := d738 :: d735_l2
private theorem d735_l1_ok : checkDesubChildren certSigmaS10Tbl h733_st (A0.setS 0 0) 1 F 1 d735_l1 = true := checkDesubChildren_cons_of d738_ok d735_l2_ok
private def d739 : DesubTree := (DG 0 1)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl h733_st ((A0.setS 0 0).setP 1 0) d739 = true := rfl
private def d735_l0 : List DesubTree := d739 :: d735_l1
private theorem d735_l0_ok : checkDesubChildren certSigmaS10Tbl h733_st (A0.setS 0 0) 1 F 0 d735_l0 = true := checkDesubChildren_cons_of d739_ok d735_l1_ok
private def d735 : DesubTree := BP 1 d735_l0
private theorem d735_ok : checkDesubTree certSigmaS10Tbl h733_st (A0.setS 0 0) d735 = true := checkDesubTree_branchP_of rfl d735_l0_ok
private def d734_l0 : List DesubTree := d735 :: d734_tl
private theorem d734_l0_ok : checkDesubChildren certSigmaS10Tbl h733_st A0 0 T 0 d734_l0 = true := checkDesubChildren_cons_of d735_ok d734_tl_ok
private def d734 : DesubTree := BS 0 d734_l0
private theorem d734_ok : checkDesubTree certSigmaS10Tbl h733_st A0 d734 = true := checkDesubTree_branchS_of rfl d734_l0_ok
private def h733 : HereWit := HD d734
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,F,T,T,F,F] h733 = true := checkHereWit_deadDesub_of (st' := h733_st) rfl d734_ok
private def t740 : ShortTree := PF
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,T,F,F,F] t740 = true := rfl
private def t741 : ShortTree := (SN (some (DF 1)) (SL (DF 1)) PF)
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,T,F,F,T] t741 = true := rfl
private def t732 : ShortTree := SN (some h733) t740 t741
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,T,F,F] t732 = true := checkShortTree_node_of h733_ok t740_ok t741_ok
private def t742 : ShortTree := PF
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,T,F,T] t742 = true := rfl
private def t730 : ShortTree := SN (some h731) t732 t742
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,T,F] t730 = true := checkShortTree_node_of h731_ok t732_ok t742_ok
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,T,T] t743 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t743
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T,T] t728 = true := checkShortTree_node_of h729_ok t730_ok t743_ok
private def t713 : ShortTree := SN (some h714) t715 t728
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F,T] t713 = true := checkShortTree_node_of h714_ok t715_ok t728_ok
private def t710 : ShortTree := SN (some h711) t712 t713
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,F] t710 = true := checkShortTree_node_of h711_ok t712_ok t713_ok
private def h745_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [3] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,T,F,F,T,F,T,T]] [T] [])] 3)
private def d746_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS10Tbl h745_st A0 0 T 1 d746_tl = true := rfl
private def d747_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d747_tl_ok : checkDesubChildren certSigmaS10Tbl h745_st (A0.setS 0 0) 1 F 4 d747_tl = true := rfl
private def d748 : DesubTree := (DG 0 1)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl h745_st ((A0.setS 0 0).setP 1 3) d748 = true := rfl
private def d747_l3 : List DesubTree := d748 :: d747_tl
private theorem d747_l3_ok : checkDesubChildren certSigmaS10Tbl h745_st (A0.setS 0 0) 1 F 3 d747_l3 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d749 : DesubTree := (DG 0 1)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl h745_st ((A0.setS 0 0).setP 1 2) d749 = true := rfl
private def d747_l2 : List DesubTree := d749 :: d747_l3
private theorem d747_l2_ok : checkDesubChildren certSigmaS10Tbl h745_st (A0.setS 0 0) 1 F 2 d747_l2 = true := checkDesubChildren_cons_of d749_ok d747_l3_ok
private def d750 : DesubTree := (DG 0 1)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl h745_st ((A0.setS 0 0).setP 1 1) d750 = true := rfl
private def d747_l1 : List DesubTree := d750 :: d747_l2
private theorem d747_l1_ok : checkDesubChildren certSigmaS10Tbl h745_st (A0.setS 0 0) 1 F 1 d747_l1 = true := checkDesubChildren_cons_of d750_ok d747_l2_ok
private def d751 : DesubTree := (DG 0 1)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl h745_st ((A0.setS 0 0).setP 1 0) d751 = true := rfl
private def d747_l0 : List DesubTree := d751 :: d747_l1
private theorem d747_l0_ok : checkDesubChildren certSigmaS10Tbl h745_st (A0.setS 0 0) 1 F 0 d747_l0 = true := checkDesubChildren_cons_of d751_ok d747_l1_ok
private def d747 : DesubTree := BP 1 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS10Tbl h745_st (A0.setS 0 0) d747 = true := checkDesubTree_branchP_of rfl d747_l0_ok
private def d746_l0 : List DesubTree := d747 :: d746_tl
private theorem d746_l0_ok : checkDesubChildren certSigmaS10Tbl h745_st A0 0 T 0 d746_l0 = true := checkDesubChildren_cons_of d747_ok d746_tl_ok
private def d746 : DesubTree := BS 0 d746_l0
private theorem d746_ok : checkDesubTree certSigmaS10Tbl h745_st A0 d746 = true := checkDesubTree_branchS_of rfl d746_l0_ok
private def h745 : HereWit := HD d746
private theorem h745_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,T] h745 = true := checkHereWit_deadDesub_of (st' := h745_st) rfl d746_ok
private def t752 : ShortTree := PF
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,F] t752 = true := rfl
private def h754 : HereWit := (DF 1)
private theorem h754_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,T,T] h754 = true := rfl
private def h756 : HereWit := (DF 1)
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,T,T,F] h756 = true := rfl
private def h758 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]))
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,T,T,F,F] h758 = true := rfl
private def t759 : ShortTree := PF
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,F,F,F] t759 = true := rfl
private def h761 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,F,T,T,F,F,T] h761 = true := rfl
private def t762 : ShortTree := (PL 1 1)
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,F,F,T,F] t762 = true := rfl
private def t763 : ShortTree := (SN (some (DF 1)) (SL (DF 1)) PF)
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,F,F,T,T] t763 = true := rfl
private def t760 : ShortTree := SN (some h761) t762 t763
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,F,F,T] t760 = true := checkShortTree_node_of h761_ok t762_ok t763_ok
private def t757 : ShortTree := SN (some h758) t759 t760
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,F,F] t757 = true := checkShortTree_node_of h758_ok t759_ok t760_ok
private def t764 : ShortTree := PF
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,F,T] t764 = true := rfl
private def t755 : ShortTree := SN (some h756) t757 t764
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,F] t755 = true := checkShortTree_node_of h756_ok t757_ok t764_ok
private def t765 : ShortTree := PF
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T,T] t765 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t765
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T,T] t753 = true := checkShortTree_node_of h754_ok t755_ok t765_ok
private def t744 : ShortTree := SN (some h745) t752 t753
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F,T] t744 = true := checkShortTree_node_of h745_ok t752_ok t753_ok
private def t708 : ShortTree := SN (some h709) t710 t744
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,F] t708 = true := checkShortTree_node_of h709_ok t710_ok t744_ok
private def h767 : HereWit := (DF 1)
private theorem h767_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,T] h767 = true := rfl
private def h769 : HereWit := (DF 1)
private theorem h769_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,T,F] h769 = true := rfl
private def h771_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [3] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d772_tl : List DesubTree := [(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]
private theorem d772_tl_ok : checkDesubChildren certSigmaS10Tbl h771_st A0 0 T 1 d772_tl = true := rfl
private def d773_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d773_tl_ok : checkDesubChildren certSigmaS10Tbl h771_st (A0.setS 0 0) 1 F 4 d773_tl = true := rfl
private def d774 : DesubTree := (DG 0 1)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl h771_st ((A0.setS 0 0).setP 1 3) d774 = true := rfl
private def d773_l3 : List DesubTree := d774 :: d773_tl
private theorem d773_l3_ok : checkDesubChildren certSigmaS10Tbl h771_st (A0.setS 0 0) 1 F 3 d773_l3 = true := checkDesubChildren_cons_of d774_ok d773_tl_ok
private def d775 : DesubTree := (DG 0 1)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl h771_st ((A0.setS 0 0).setP 1 2) d775 = true := rfl
private def d773_l2 : List DesubTree := d775 :: d773_l3
private theorem d773_l2_ok : checkDesubChildren certSigmaS10Tbl h771_st (A0.setS 0 0) 1 F 2 d773_l2 = true := checkDesubChildren_cons_of d775_ok d773_l3_ok
private def d776 : DesubTree := (DG 0 1)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl h771_st ((A0.setS 0 0).setP 1 1) d776 = true := rfl
private def d773_l1 : List DesubTree := d776 :: d773_l2
private theorem d773_l1_ok : checkDesubChildren certSigmaS10Tbl h771_st (A0.setS 0 0) 1 F 1 d773_l1 = true := checkDesubChildren_cons_of d776_ok d773_l2_ok
private def d777 : DesubTree := (DG 0 1)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl h771_st ((A0.setS 0 0).setP 1 0) d777 = true := rfl
private def d773_l0 : List DesubTree := d777 :: d773_l1
private theorem d773_l0_ok : checkDesubChildren certSigmaS10Tbl h771_st (A0.setS 0 0) 1 F 0 d773_l0 = true := checkDesubChildren_cons_of d777_ok d773_l1_ok
private def d773 : DesubTree := BP 1 d773_l0
private theorem d773_ok : checkDesubTree certSigmaS10Tbl h771_st (A0.setS 0 0) d773 = true := checkDesubTree_branchP_of rfl d773_l0_ok
private def d772_l0 : List DesubTree := d773 :: d772_tl
private theorem d772_l0_ok : checkDesubChildren certSigmaS10Tbl h771_st A0 0 T 0 d772_l0 = true := checkDesubChildren_cons_of d773_ok d772_tl_ok
private def d772 : DesubTree := BS 0 d772_l0
private theorem d772_ok : checkDesubTree certSigmaS10Tbl h771_st A0 d772 = true := checkDesubTree_branchS_of rfl d772_l0_ok
private def h771 : HereWit := HD d772
private theorem h771_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,T,F,F] h771 = true := checkHereWit_deadDesub_of (st' := h771_st) rfl d772_ok
private def t778 : ShortTree := PF
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,F] t778 = true := rfl
private def h780 : HereWit := (DF 1)
private theorem h780_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,T,F,F,T] h780 = true := rfl
private def h782 : HereWit := (DF 1)
private theorem h782_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,T,F,F,T,F] h782 = true := rfl
private def h784_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d785_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS10Tbl h784_st A0 0 F 4 d785_tl = true := rfl
private def d786 : DesubTree := (DR 6)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl h784_st (A0.setP 0 3) d786 = true := rfl
private def d785_l3 : List DesubTree := d786 :: d785_tl
private theorem d785_l3_ok : checkDesubChildren certSigmaS10Tbl h784_st A0 0 F 3 d785_l3 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d787 : DesubTree := (DR 6)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl h784_st (A0.setP 0 2) d787 = true := rfl
private def d785_l2 : List DesubTree := d787 :: d785_l3
private theorem d785_l2_ok : checkDesubChildren certSigmaS10Tbl h784_st A0 0 F 2 d785_l2 = true := checkDesubChildren_cons_of d787_ok d785_l3_ok
private def d788 : DesubTree := (DR 6)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl h784_st (A0.setP 0 1) d788 = true := rfl
private def d785_l1 : List DesubTree := d788 :: d785_l2
private theorem d785_l1_ok : checkDesubChildren certSigmaS10Tbl h784_st A0 0 F 1 d785_l1 = true := checkDesubChildren_cons_of d788_ok d785_l2_ok
private def d789 : DesubTree := (DR 6)
private theorem d789_ok : checkDesubTree certSigmaS10Tbl h784_st (A0.setP 0 0) d789 = true := rfl
private def d785_l0 : List DesubTree := d789 :: d785_l1
private theorem d785_l0_ok : checkDesubChildren certSigmaS10Tbl h784_st A0 0 F 0 d785_l0 = true := checkDesubChildren_cons_of d789_ok d785_l1_ok
private def d785 : DesubTree := BP 0 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS10Tbl h784_st A0 d785 = true := checkDesubTree_branchP_of rfl d785_l0_ok
private def h784 : HereWit := HD d785
private theorem h784_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,T,F,F,T,F,F] h784 = true := checkHereWit_deadDesub_of (st' := h784_st) rfl d785_ok
private def t790 : ShortTree := PF
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,F,F,F] t790 = true := rfl
private def h792 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_1835 2 [T,F,F,T,T,F,F,T,F,F,T] h792 = true := rfl
private def t793 : ShortTree := (SL (HS (SW 2541 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,F,F,T,F] t793 = true := rfl
private def t794 : ShortTree := (SL (DF 1))
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,F,F,T,T] t794 = true := rfl
private def t791 : ShortTree := SN (some h792) t793 t794
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,F,F,T] t791 = true := checkShortTree_node_of h792_ok t793_ok t794_ok
private def t783 : ShortTree := SN (some h784) t790 t791
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,F,F] t783 = true := checkShortTree_node_of h784_ok t790_ok t791_ok
private def t795 : ShortTree := PF
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,F,T] t795 = true := rfl
private def t781 : ShortTree := SN (some h782) t783 t795
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,F] t781 = true := checkShortTree_node_of h782_ok t783_ok t795_ok
private def t796 : ShortTree := PF
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T,T] t796 = true := rfl
private def t779 : ShortTree := SN (some h780) t781 t796
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F,T] t779 = true := checkShortTree_node_of h780_ok t781_ok t796_ok
private def t770 : ShortTree := SN (some h771) t778 t779
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,F] t770 = true := checkShortTree_node_of h771_ok t778_ok t779_ok
private def t797 : ShortTree := PF
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F,T] t797 = true := rfl
private def t768 : ShortTree := SN (some h769) t770 t797
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,F] t768 = true := checkShortTree_node_of h769_ok t770_ok t797_ok
private def t798 : ShortTree := PF
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T,T] t798 = true := rfl
private def t766 : ShortTree := SN (some h767) t768 t798
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T,T] t766 = true := checkShortTree_node_of h767_ok t768_ok t798_ok
private def t706 : ShortTree := SN (some h707) t708 t766
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F,T] t706 = true := checkShortTree_node_of h707_ok t708_ok t766_ok
private def t693 : ShortTree := SN (some h694) t705 t706
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,F] t693 = true := checkShortTree_node_of h694_ok t705_ok t706_ok
private def t799 : ShortTree := (PL 1 1)
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F,T] t799 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t799
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,F] t691 = true := checkShortTree_node_of h692_ok t693_ok t799_ok
private def t800 : ShortTree := (PL 1 1)
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T,T] t800 = true := rfl
private def t689 : ShortTree := SN (some h690) t691 t800
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [T] t689 = true := checkShortTree_node_of h690_ok t691_ok t800_ok
private def t474 : ShortTree := SN none t475 t689
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_1835 2 T [] t474 = true := checkShortTree_node_of rfl t475_ok t689_ok
private theorem st_1835_ok : ∃ st mv, certSigmaS10Tbl.get 1835 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1835) (mv := MF 2 T (LS (SW 2527 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t474) rfl (checkSigmaMove_freeze_of rfl rfl t474_ok)

private def st_1836 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T] [T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 1)
private def t802 : ShortTree := (PL 7 0)
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [F] t802 = true := rfl
private def h804 : HereWit := (DF 3)
private theorem h804_ok : checkHereWit certSigmaS10Tbl st_1836 2 [T] h804 = true := rfl
private def h806 : HereWit := (DF 3)
private theorem h806_ok : checkHereWit certSigmaS10Tbl st_1836 2 [T,F] h806 = true := rfl
private def h808 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h808_ok : checkHereWit certSigmaS10Tbl st_1836 2 [T,F,F] h808 = true := rfl
private def t809 : ShortTree := PF
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,F,F] t809 = true := rfl
private def h811 : HereWit := (DF 9)
private theorem h811_ok : checkHereWit certSigmaS10Tbl st_1836 2 [T,F,F,T] h811 = true := rfl
private def t812 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,F,T,F] t812 = true := rfl
private def h814 : HereWit := (DF 3)
private theorem h814_ok : checkHereWit certSigmaS10Tbl st_1836 2 [T,F,F,T,T] h814 = true := rfl
private def t815 : ShortTree := (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 9)) (SL (DF 7)) (SL (DF 3)))) PF) PF)) PF)
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,F,T,T,F] t815 = true := rfl
private def t816 : ShortTree := PF
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,F,T,T,T] t816 = true := rfl
private def t813 : ShortTree := SN (some h814) t815 t816
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,F,T,T] t813 = true := checkShortTree_node_of h814_ok t815_ok t816_ok
private def t810 : ShortTree := SN (some h811) t812 t813
private theorem t810_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,F,T] t810 = true := checkShortTree_node_of h811_ok t812_ok t813_ok
private def t807 : ShortTree := SN (some h808) t809 t810
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,F] t807 = true := checkShortTree_node_of h808_ok t809_ok t810_ok
private def t817 : ShortTree := (PL 3 1)
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F,T] t817 = true := rfl
private def t805 : ShortTree := SN (some h806) t807 t817
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,F] t805 = true := checkShortTree_node_of h806_ok t807_ok t817_ok
private def t818 : ShortTree := (PL 3 1)
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T,T] t818 = true := rfl
private def t803 : ShortTree := SN (some h804) t805 t818
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [T] t803 = true := checkShortTree_node_of h804_ok t805_ok t818_ok
private def t801 : ShortTree := SN none t802 t803
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_1836 2 T [] t801 = true := checkShortTree_node_of rfl t802_ok t803_ok
private theorem st_1836_ok : ∃ st mv, certSigmaS10Tbl.get 1836 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1836) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t801) rfl (checkSigmaMove_freeze_of rfl rfl t801_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 1837 sl24 = true := rfl

private def st_1839 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F]),(SF [0,0] [[T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T] [T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T] [T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T]] [T] [])] 1)
private def lst_1839 : SState := ⟨st_1839.frags, setBit4 st_1839.lmask 2⟩
private def d819_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d819_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 8 d819_tl = true := rfl
private def d820_tl : List DesubTree := [(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d820_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 7) 0 F 4 d820_tl = true := rfl
private def d821 : DesubTree := (DG 1 0)
private theorem d821_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 7).setP 0 3) d821 = true := rfl
private def d820_l3 : List DesubTree := d821 :: d820_tl
private theorem d820_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 7) 0 F 3 d820_l3 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d822 : DesubTree := (DR 0)
private theorem d822_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 7).setP 0 2) d822 = true := rfl
private def d820_l2 : List DesubTree := d822 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 7) 0 F 2 d820_l2 = true := checkDesubChildren_cons_of d822_ok d820_l3_ok
private def d823 : DesubTree := (DR 0)
private theorem d823_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 7).setP 0 1) d823 = true := rfl
private def d820_l1 : List DesubTree := d823 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 7) 0 F 1 d820_l1 = true := checkDesubChildren_cons_of d823_ok d820_l2_ok
private def d824 : DesubTree := (DR 0)
private theorem d824_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 7).setP 0 0) d824 = true := rfl
private def d820_l0 : List DesubTree := d824 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 7) 0 F 0 d820_l0 = true := checkDesubChildren_cons_of d824_ok d820_l1_ok
private def d820 : DesubTree := BP 0 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 7) d820 = true := checkDesubTree_branchP_of rfl d820_l0_ok
private def d819_l7 : List DesubTree := d820 :: d819_tl
private theorem d819_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 7 d819_l7 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d825 : DesubTree := (DL 0)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 6) d825 = true := rfl
private def d819_l6 : List DesubTree := d825 :: d819_l7
private theorem d819_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 6 d819_l6 = true := checkDesubChildren_cons_of d825_ok d819_l7_ok
private def d826 : DesubTree := (DL 0)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 5) d826 = true := rfl
private def d819_l5 : List DesubTree := d826 :: d819_l6
private theorem d819_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 5 d819_l5 = true := checkDesubChildren_cons_of d826_ok d819_l6_ok
private def d827_tl : List DesubTree := [(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d827_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 4) 0 F 4 d827_tl = true := rfl
private def d828 : DesubTree := (DG 1 0)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 4).setP 0 3) d828 = true := rfl
private def d827_l3 : List DesubTree := d828 :: d827_tl
private theorem d827_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 4) 0 F 3 d827_l3 = true := checkDesubChildren_cons_of d828_ok d827_tl_ok
private def d829 : DesubTree := (DR 0)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 4).setP 0 2) d829 = true := rfl
private def d827_l2 : List DesubTree := d829 :: d827_l3
private theorem d827_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 4) 0 F 2 d827_l2 = true := checkDesubChildren_cons_of d829_ok d827_l3_ok
private def d830 : DesubTree := (DR 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 4).setP 0 1) d830 = true := rfl
private def d827_l1 : List DesubTree := d830 :: d827_l2
private theorem d827_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 4) 0 F 1 d827_l1 = true := checkDesubChildren_cons_of d830_ok d827_l2_ok
private def d831 : DesubTree := (DR 0)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl lst_1839 ((A0.setS 0 4).setP 0 0) d831 = true := rfl
private def d827_l0 : List DesubTree := d831 :: d827_l1
private theorem d827_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1839 (A0.setS 0 4) 0 F 0 d827_l0 = true := checkDesubChildren_cons_of d831_ok d827_l1_ok
private def d827 : DesubTree := BP 0 d827_l0
private theorem d827_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 4) d827 = true := checkDesubTree_branchP_of rfl d827_l0_ok
private def d819_l4 : List DesubTree := d827 :: d819_l5
private theorem d819_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 4 d819_l4 = true := checkDesubChildren_cons_of d827_ok d819_l5_ok
private def d832 : DesubTree := (DL 0)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 3) d832 = true := rfl
private def d819_l3 : List DesubTree := d832 :: d819_l4
private theorem d819_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 3 d819_l3 = true := checkDesubChildren_cons_of d832_ok d819_l4_ok
private def d833 : DesubTree := (DL 0)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 2) d833 = true := rfl
private def d819_l2 : List DesubTree := d833 :: d819_l3
private theorem d819_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 2 d819_l2 = true := checkDesubChildren_cons_of d833_ok d819_l3_ok
private def d834 : DesubTree := (DL 0)
private theorem d834_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 1) d834 = true := rfl
private def d819_l1 : List DesubTree := d834 :: d819_l2
private theorem d819_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 1 d819_l1 = true := checkDesubChildren_cons_of d834_ok d819_l2_ok
private def d835 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d835_ok : checkDesubTree certSigmaS10Tbl lst_1839 (A0.setS 0 0) d835 = true := rfl
private def d819_l0 : List DesubTree := d835 :: d819_l1
private theorem d819_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1839 A0 0 T 0 d819_l0 = true := checkDesubChildren_cons_of d835_ok d819_l1_ok
private def d819 : DesubTree := BS 0 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS10Tbl lst_1839 A0 d819 = true := checkDesubTree_branchS_of rfl d819_l0_ok
private def h838 : HereWit := (DF 7)
private theorem h838_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F] h838 = true := rfl
private def h840 : HereWit := (DF 7)
private theorem h840_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,F] h840 = true := rfl
private def t841 : ShortTree := PF
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,F] t841 = true := rfl
private def h843 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h843_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T,F,F] h843 = true := rfl
private def t844 : ShortTree := (PR 7 0)
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T,F,F] t844 = true := rfl
private def h846 : HereWit := (DF 3)
private theorem h846_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T,T,F,F] h846 = true := rfl
private def h848 : HereWit := (DF 7)
private theorem h848_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,T,T,F,F] h848 = true := rfl
private def h850 : HereWit := (DF 9)
private theorem h850_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,F,T,T,F,F] h850 = true := rfl
private def t851 : ShortTree := PF
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,F,T,T,F,F] t851 = true := rfl
private def h853 : HereWit := (DF 7)
private theorem h853_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T,F,F,T,T,F,F] h853 = true := rfl
private def t854 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SL (DF 3)) PF))) PF)
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T,F,F,T,T,F,F] t854 = true := rfl
private def h856 : HereWit := (DF 3)
private theorem h856_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T,T,F,F,T,T,F,F] h856 = true := rfl
private def h858 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h858_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,T,T,F,F,T,T,F,F] h858 = true := rfl
private def t859 : ShortTree := PF
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,T,T,F,F,T,T,F,F] t859 = true := rfl
private def t860 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF)
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,T,T,F,F,T,T,F,F] t860 = true := rfl
private def t857 : ShortTree := SN (some h858) t859 t860
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T,T,F,F,T,T,F,F] t857 = true := checkShortTree_node_of h858_ok t859_ok t860_ok
private def t861 : ShortTree := PF
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T,T,F,F,T,T,F,F] t861 = true := rfl
private def t855 : ShortTree := SN (some h856) t857 t861
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T,F,F,T,T,F,F] t855 = true := checkShortTree_node_of h856_ok t857_ok t861_ok
private def t852 : ShortTree := SN (some h853) t854 t855
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,F,T,T,F,F] t852 = true := checkShortTree_node_of h853_ok t854_ok t855_ok
private def t849 : ShortTree := SN (some h850) t851 t852
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,T,T,F,F] t849 = true := checkShortTree_node_of h850_ok t851_ok t852_ok
private def t862 : ShortTree := (PR 7 0)
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,T,T,F,F] t862 = true := rfl
private def t847 : ShortTree := SN (some h848) t849 t862
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T,T,F,F] t847 = true := checkShortTree_node_of h848_ok t849_ok t862_ok
private def t863 : ShortTree := PF
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T,T,F,F] t863 = true := rfl
private def t845 : ShortTree := SN (some h846) t847 t863
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T,F,F] t845 = true := checkShortTree_node_of h846_ok t847_ok t863_ok
private def t842 : ShortTree := SN (some h843) t844 t845
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,F] t842 = true := checkShortTree_node_of h843_ok t844_ok t845_ok
private def t839 : ShortTree := SN (some h840) t841 t842
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F] t839 = true := checkShortTree_node_of h840_ok t841_ok t842_ok
private def t864 : ShortTree := (PR 7 0)
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F] t864 = true := rfl
private def t837 : ShortTree := SN (some h838) t839 t864
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F] t837 = true := checkShortTree_node_of h838_ok t839_ok t864_ok
private def h866 : HereWit := (DF 3)
private theorem h866_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T] h866 = true := rfl
private def h868 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h868_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,T] h868 = true := rfl
private def h870 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h870_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,F,T] h870 = true := rfl
private def t871 : ShortTree := PF
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,F,T] t871 = true := rfl
private def h873 : HereWit := (DF 7)
private theorem h873_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T,F,F,T] h873 = true := rfl
private def t874 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t874_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T,F,F,T] t874 = true := rfl
private def h876 : HereWit := (DF 3)
private theorem h876_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T,T,F,F,T] h876 = true := rfl
private def h878 : HereWit := (DF 9)
private theorem h878_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,T,T,F,F,T] h878 = true := rfl
private def t879 : ShortTree := (PR 3 2)
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,T,T,F,F,T] t879 = true := rfl
private def h881 : HereWit := (DF 3)
private theorem h881_ok : checkHereWit certSigmaS10Tbl st_1839 2 [T,F,T,T,F,F,T] h881 = true := rfl
private def h883 : HereWit := (DF 3)
private theorem h883_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,T,F,T,T,F,F,T] h883 = true := rfl
private def h885 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h885_ok : checkHereWit certSigmaS10Tbl st_1839 2 [F,F,T,F,T,T,F,F,T] h885 = true := rfl
private def t886 : ShortTree := PF
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,F,T,F,T,T,F,F,T] t886 = true := rfl
private def t887 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (DF 9)) PF))
private theorem t887_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,F,T,F,T,T,F,F,T] t887 = true := rfl
private def t884 : ShortTree := SN (some h885) t886 t887
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,T,F,T,T,F,F,T] t884 = true := checkShortTree_node_of h885_ok t886_ok t887_ok
private def t888 : ShortTree := PF
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,T,F,T,T,F,F,T] t888 = true := rfl
private def t882 : ShortTree := SN (some h883) t884 t888
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T,F,T,T,F,F,T] t882 = true := checkShortTree_node_of h883_ok t884_ok t888_ok
private def t889 : ShortTree := PF
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T,F,T,T,F,F,T] t889 = true := rfl
private def t880 : ShortTree := SN (some h881) t882 t889
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,T,T,F,F,T] t880 = true := checkShortTree_node_of h881_ok t882_ok t889_ok
private def t877 : ShortTree := SN (some h878) t879 t880
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T,T,F,F,T] t877 = true := checkShortTree_node_of h878_ok t879_ok t880_ok
private def t890 : ShortTree := PF
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T,T,F,F,T] t890 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t890
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T,F,F,T] t875 = true := checkShortTree_node_of h876_ok t877_ok t890_ok
private def t872 : ShortTree := SN (some h873) t874 t875
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,F,T] t872 = true := checkShortTree_node_of h873_ok t874_ok t875_ok
private def t869 : ShortTree := SN (some h870) t871 t872
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,F,T] t869 = true := checkShortTree_node_of h870_ok t871_ok t872_ok
private def t891 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 3))) PF) PF)) PF))) PF) PF)
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,F,T] t891 = true := rfl
private def t867 : ShortTree := SN (some h868) t869 t891
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [F,T] t867 = true := checkShortTree_node_of h868_ok t869_ok t891_ok
private def t892 : ShortTree := (PR 3 2)
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T,T] t892 = true := rfl
private def t865 : ShortTree := SN (some h866) t867 t892
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [T] t865 = true := checkShortTree_node_of h866_ok t867_ok t892_ok
private def t836 : ShortTree := SN none t837 t865
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_1839 2 F [] t836 = true := checkShortTree_node_of rfl t837_ok t865_ok
private theorem st_1839_ok : ∃ st mv, certSigmaS10Tbl.get 1839 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1839) (mv := MF 2 F (LD d819) t836) rfl (checkSigmaMove_freeze_of rfl d819_ok t836_ok)

private def sl25 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 1840 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 1842 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 1844 sl27 = true := rfl

private def st_1845 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T]] [T] [])] 1)
private def h895 : HereWit := (DF 7)
private theorem h895_ok : checkHereWit certSigmaS10Tbl st_1845 2 [F] h895 = true := rfl
private def h897 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h897_ok : checkHereWit certSigmaS10Tbl st_1845 2 [F,F] h897 = true := rfl
private def t898 : ShortTree := PF
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_1845 2 T [F,F,F] t898 = true := rfl
private def t899 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_1845 2 T [F,F,T] t899 = true := rfl
private def t896 : ShortTree := SN (some h897) t898 t899
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_1845 2 T [F,F] t896 = true := checkShortTree_node_of h897_ok t898_ok t899_ok
private def t900 : ShortTree := (PL 7 0)
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_1845 2 T [F,T] t900 = true := rfl
private def t894 : ShortTree := SN (some h895) t896 t900
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_1845 2 T [F] t894 = true := checkShortTree_node_of h895_ok t896_ok t900_ok
private def t901 : ShortTree := (PL 7 0)
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_1845 2 T [T] t901 = true := rfl
private def t893 : ShortTree := SN none t894 t901
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_1845 2 T [] t893 = true := checkShortTree_node_of rfl t894_ok t901_ok
private theorem st_1845_ok : ∃ st mv, certSigmaS10Tbl.get 1845 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1845) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t893) rfl (checkSigmaMove_freeze_of rfl rfl t893_ok)

private def st_1846 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T]] [T] [])] 1)
private def t903 : ShortTree := (PL 7 0)
private theorem t903_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [F] t903 = true := rfl
private def h905 : HereWit := (DF 3)
private theorem h905_ok : checkHereWit certSigmaS10Tbl st_1846 2 [T] h905 = true := rfl
private def h907 : HereWit := (DF 3)
private theorem h907_ok : checkHereWit certSigmaS10Tbl st_1846 2 [T,F] h907 = true := rfl
private def h909 : HereWit := (DF 7)
private theorem h909_ok : checkHereWit certSigmaS10Tbl st_1846 2 [T,F,F] h909 = true := rfl
private def t910 : ShortTree := PF
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,F,F] t910 = true := rfl
private def h912 : HereWit := (DF 9)
private theorem h912_ok : checkHereWit certSigmaS10Tbl st_1846 2 [T,F,F,T] h912 = true := rfl
private def t913 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,F,T,F] t913 = true := rfl
private def h915 : HereWit := (DF 3)
private theorem h915_ok : checkHereWit certSigmaS10Tbl st_1846 2 [T,F,F,T,T] h915 = true := rfl
private def t916 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SL (DF 7)) (SL (DF 3)))) PF) PF)) PF)
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,F,T,T,F] t916 = true := rfl
private def t917 : ShortTree := PF
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,F,T,T,T] t917 = true := rfl
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,F,T,T] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def t911 : ShortTree := SN (some h912) t913 t914
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,F,T] t911 = true := checkShortTree_node_of h912_ok t913_ok t914_ok
private def t908 : ShortTree := SN (some h909) t910 t911
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,F] t908 = true := checkShortTree_node_of h909_ok t910_ok t911_ok
private def t918 : ShortTree := (PL 3 1)
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F,T] t918 = true := rfl
private def t906 : ShortTree := SN (some h907) t908 t918
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,F] t906 = true := checkShortTree_node_of h907_ok t908_ok t918_ok
private def t919 : ShortTree := (PL 3 1)
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T,T] t919 = true := rfl
private def t904 : ShortTree := SN (some h905) t906 t919
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [T] t904 = true := checkShortTree_node_of h905_ok t906_ok t919_ok
private def t902 : ShortTree := SN none t903 t904
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_1846 2 T [] t902 = true := checkShortTree_node_of rfl t903_ok t904_ok
private theorem st_1846_ok : ∃ st mv, certSigmaS10Tbl.get 1846 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1846) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t902) rfl (checkSigmaMove_freeze_of rfl rfl t902_ok)

theorem sigmaS10P19_ok :
    ∀ i, 1760 ≤ i → i < 1847 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1801
  · 
    by_cases h1 : i < 1779
    · 
      by_cases h2 : i < 1769
      · 
        by_cases h3 : i < 1764
        · 
          by_cases h4 : i < 1762
          · 
            by_cases h5 : i < 1761
            · exact (by omega : 1760 = i) ▸ st_1760_ok
            · exact (by omega : 1761 = i) ▸ st_1761_ok
          · 
            by_cases h6 : i < 1763
            · exact (by omega : 1762 = i) ▸ st_1762_ok
            · exact (by omega : 1763 = i) ▸ st_1763_ok
        · 
          by_cases h7 : i < 1766
          · 
            by_cases h8 : i < 1765
            · exact (by omega : 1764 = i) ▸ st_1764_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1766; omega)
          · 
            by_cases h9 : i < 1767
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1767; omega)
            · 
              by_cases h10 : i < 1768
              · exact (by omega : 1767 = i) ▸ st_1767_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1769; omega)
      · 
        by_cases h11 : i < 1774
        · 
          by_cases h12 : i < 1771
          · 
            by_cases h13 : i < 1770
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1770; omega)
            · exact (by omega : 1770 = i) ▸ st_1770_ok
          · 
            by_cases h14 : i < 1772
            · exact (by omega : 1771 = i) ▸ st_1771_ok
            · 
              by_cases h15 : i < 1773
              · exact (by omega : 1772 = i) ▸ st_1772_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1774; omega)
        · 
          by_cases h16 : i < 1776
          · 
            by_cases h17 : i < 1775
            · exact (by omega : 1774 = i) ▸ st_1774_ok
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1776; omega)
          · 
            by_cases h18 : i < 1777
            · exact (by omega : 1776 = i) ▸ st_1776_ok
            · 
              by_cases h19 : i < 1778
              · exact (by omega : 1777 = i) ▸ st_1777_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1779; omega)
    · 
      by_cases h20 : i < 1789
      · 
        by_cases h21 : i < 1784
        · 
          by_cases h22 : i < 1781
          · 
            by_cases h23 : i < 1780
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1780; omega)
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1781; omega)
          · 
            by_cases h24 : i < 1782
            · exact (by omega : 1781 = i) ▸ st_1781_ok
            · 
              by_cases h25 : i < 1783
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1783; omega)
              · exact (by omega : 1783 = i) ▸ st_1783_ok
        · 
          by_cases h26 : i < 1786
          · 
            by_cases h27 : i < 1785
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1785; omega)
            · exact (by omega : 1785 = i) ▸ st_1785_ok
          · 
            by_cases h28 : i < 1787
            · exact (by omega : 1786 = i) ▸ st_1786_ok
            · 
              by_cases h29 : i < 1788
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1788; omega)
              · exact (by omega : 1788 = i) ▸ st_1788_ok
      · 
        by_cases h30 : i < 1796
        · 
          by_cases h31 : i < 1791
          · 
            by_cases h32 : i < 1790
            · exact (by omega : 1789 = i) ▸ st_1789_ok
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1791; omega)
          · 
            by_cases h33 : i < 1793
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1793; omega)
            · 
              by_cases h34 : i < 1794
              · exact (by omega : 1793 = i) ▸ st_1793_ok
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1796; omega)
        · 
          by_cases h35 : i < 1798
          · 
            by_cases h36 : i < 1797
            · exact (by omega : 1796 = i) ▸ st_1796_ok
            · exact (by omega : 1797 = i) ▸ st_1797_ok
          · 
            by_cases h37 : i < 1799
            · exact (by omega : 1798 = i) ▸ st_1798_ok
            · 
              by_cases h38 : i < 1800
              · exact (by omega : 1799 = i) ▸ st_1799_ok
              · exact (by omega : 1800 = i) ▸ st_1800_ok
  · 
    by_cases h39 : i < 1822
    · 
      by_cases h40 : i < 1812
      · 
        by_cases h41 : i < 1806
        · 
          by_cases h42 : i < 1803
          · 
            by_cases h43 : i < 1802
            · exact (by omega : 1801 = i) ▸ st_1801_ok
            · exact (by omega : 1802 = i) ▸ st_1802_ok
          · 
            by_cases h44 : i < 1804
            · exact (by omega : 1803 = i) ▸ st_1803_ok
            · 
              by_cases h45 : i < 1805
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1805; omega)
              · exact (by omega : 1805 = i) ▸ st_1805_ok
        · 
          by_cases h46 : i < 1809
          · 
            by_cases h47 : i < 1807
            · exact (by omega : 1806 = i) ▸ st_1806_ok
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1809; omega)
          · 
            by_cases h48 : i < 1810
            · exact (by omega : 1809 = i) ▸ st_1809_ok
            · 
              by_cases h49 : i < 1811
              · exact (by omega : 1810 = i) ▸ st_1810_ok
              · exact (by omega : 1811 = i) ▸ st_1811_ok
      · 
        by_cases h50 : i < 1817
        · 
          by_cases h51 : i < 1814
          · 
            by_cases h52 : i < 1813
            · exact (by omega : 1812 = i) ▸ st_1812_ok
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1814; omega)
          · 
            by_cases h53 : i < 1815
            · exact (by omega : 1814 = i) ▸ st_1814_ok
            · 
              by_cases h54 : i < 1816
              · exact (by omega : 1815 = i) ▸ st_1815_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1817; omega)
        · 
          by_cases h55 : i < 1819
          · 
            by_cases h56 : i < 1818
            · exact (by omega : 1817 = i) ▸ st_1817_ok
            · exact (by omega : 1818 = i) ▸ st_1818_ok
          · 
            by_cases h57 : i < 1820
            · exact (by omega : 1819 = i) ▸ st_1819_ok
            · 
              by_cases h58 : i < 1821
              · exact (by omega : 1820 = i) ▸ st_1820_ok
              · exact (by omega : 1821 = i) ▸ st_1821_ok
    · 
      by_cases h59 : i < 1834
      · 
        by_cases h60 : i < 1827
        · 
          by_cases h61 : i < 1824
          · 
            by_cases h62 : i < 1823
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1823; omega)
            · exact (by omega : 1823 = i) ▸ st_1823_ok
          · 
            by_cases h63 : i < 1825
            · exact (by omega : 1824 = i) ▸ st_1824_ok
            · 
              by_cases h64 : i < 1826
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1826; omega)
              · exact (by omega : 1826 = i) ▸ st_1826_ok
        · 
          by_cases h65 : i < 1829
          · 
            by_cases h66 : i < 1828
            · exact (by omega : 1827 = i) ▸ st_1827_ok
            · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1829; omega)
          · 
            by_cases h67 : i < 1831
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1831; omega)
            · 
              by_cases h68 : i < 1832
              · exact (by omega : 1831 = i) ▸ st_1831_ok
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1834; omega)
      · 
        by_cases h69 : i < 1840
        · 
          by_cases h70 : i < 1836
          · 
            by_cases h71 : i < 1835
            · exact (by omega : 1834 = i) ▸ st_1834_ok
            · exact (by omega : 1835 = i) ▸ st_1835_ok
          · 
            by_cases h72 : i < 1837
            · exact (by omega : 1836 = i) ▸ st_1836_ok
            · 
              by_cases h73 : i < 1839
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1839; omega)
              · exact (by omega : 1839 = i) ▸ st_1839_ok
        · 
          by_cases h74 : i < 1844
          · 
            by_cases h75 : i < 1842
            · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1842; omega)
            · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1844; omega)
          · 
            by_cases h76 : i < 1845
            · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1845; omega)
            · 
              by_cases h77 : i < 1846
              · exact (by omega : 1845 = i) ▸ st_1845_ok
              · exact (by omega : 1846 = i) ▸ st_1846_ok

end SigmaS10P19

end XYXAvoid
