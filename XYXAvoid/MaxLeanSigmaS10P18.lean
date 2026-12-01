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
# Pure-Kernel `W_sigma` Verification Part 18 for `S10` (states 1663..1759)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P18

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

private def st_1663 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t1 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1)))
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_1663 1 F [F] t1 = true := rfl
private def t2 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 6 1) (SL (HS (SW 2443 0 2 0 0 [0,1,2,3,5,4,6,7]))))) PF) PF))) PF) (PR 5 1))) (PR 2 2)) (PR 4 0))
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_1663 1 F [T] t2 = true := rfl
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_1663 1 F [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_1663_ok : ∃ st mv, certSigmaS10Tbl.get 1663 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1663) (mv := MF 1 F (LS (SW 2442 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 2444 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1664 sl0 = true := rfl

private def st_1665 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t3 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 5 1))) (PR 4 0))
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_1665 1 F [] t3 = true := rfl
private theorem st_1665_ok : ∃ st mv, certSigmaS10Tbl.get 1665 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1665) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t3) rfl (checkSigmaMove_freeze_of rfl rfl t3_ok)

private def st_1666 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t4 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 5 1)))
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_1666 1 F [] t4 = true := rfl
private theorem st_1666_ok : ∃ st mv, certSigmaS10Tbl.get 1666 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1666) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t4) rfl (checkSigmaMove_freeze_of rfl rfl t4_ok)

private def sl1 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 6 1))) (PR 4 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1667 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 6 1))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1668 sl2 = true := rfl

private def st_1669 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 3)
private def h7 : HereWit := (DF 1)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F] h7 = true := rfl
private def t8 : ShortTree := (PR 1 2)
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F] t8 = true := rfl
private def h10_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [3] [] [F,T,F,T] [F,T,F]),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,T,F,T]] [T] [])] 3)
private def d11_tl : List DesubTree := [(DL 5),(BP 0 [(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 1 0),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d11_tl_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 9 d11_tl = true := rfl
private def d12 : DesubTree := (BP 0 [(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 1 0),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d12_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 8) d12 = true := rfl
private def d11_l8 : List DesubTree := d12 :: d11_tl
private theorem d11_l8_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 8 d11_l8 = true := checkDesubChildren_cons_of d12_ok d11_tl_ok
private def d13 : DesubTree := (DL 3)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 7) d13 = true := rfl
private def d11_l7 : List DesubTree := d13 :: d11_l8
private theorem d11_l7_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 7 d11_l7 = true := checkDesubChildren_cons_of d13_ok d11_l8_ok
private def d14 : DesubTree := (DL 5)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 6) d14 = true := rfl
private def d11_l6 : List DesubTree := d14 :: d11_l7
private theorem d11_l6_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 6 d11_l6 = true := checkDesubChildren_cons_of d14_ok d11_l7_ok
private def d15 : DesubTree := (DL 5)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 5) d15 = true := rfl
private def d11_l5 : List DesubTree := d15 :: d11_l6
private theorem d11_l5_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 5 d11_l5 = true := checkDesubChildren_cons_of d15_ok d11_l6_ok
private def d16 : DesubTree := (DL 3)
private theorem d16_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 4) d16 = true := rfl
private def d11_l4 : List DesubTree := d16 :: d11_l5
private theorem d11_l4_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 4 d11_l4 = true := checkDesubChildren_cons_of d16_ok d11_l5_ok
private def d17 : DesubTree := (DL 5)
private theorem d17_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 3) d17 = true := rfl
private def d11_l3 : List DesubTree := d17 :: d11_l4
private theorem d11_l3_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 3 d11_l3 = true := checkDesubChildren_cons_of d17_ok d11_l4_ok
private def d18 : DesubTree := (DL 5)
private theorem d18_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 2) d18 = true := rfl
private def d11_l2 : List DesubTree := d18 :: d11_l3
private theorem d11_l2_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 2 d11_l2 = true := checkDesubChildren_cons_of d18_ok d11_l3_ok
private def d19 : DesubTree := (DL 3)
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 1) d19 = true := rfl
private def d11_l1 : List DesubTree := d19 :: d11_l2
private theorem d11_l1_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 1 d11_l1 = true := checkDesubChildren_cons_of d19_ok d11_l2_ok
private def d20 : DesubTree := (DL 3)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h10_st (A0.setS 1 0) d20 = true := rfl
private def d11_l0 : List DesubTree := d20 :: d11_l1
private theorem d11_l0_ok : checkDesubChildren certSigmaS10Tbl h10_st A0 1 T 0 d11_l0 = true := checkDesubChildren_cons_of d20_ok d11_l1_ok
private def d11 : DesubTree := BS 1 d11_l0
private theorem d11_ok : checkDesubTree certSigmaS10Tbl h10_st A0 d11 = true := checkDesubTree_branchS_of rfl d11_l0_ok
private def h10 : HereWit := HD d11
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T,F] h10 = true := checkHereWit_deadDesub_of (st' := h10_st) rfl d11_ok
private def h22_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [3] [] [F,F,T,F,T] [F,F,T,F]),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,F,T]] [T] [])] 3)
private def d23_tl : List DesubTree := [(DL 5),(BP 0 [(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d23_tl_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 9 d23_tl = true := rfl
private def d24 : DesubTree := (BP 0 [(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d24_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 8) d24 = true := rfl
private def d23_l8 : List DesubTree := d24 :: d23_tl
private theorem d23_l8_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 8 d23_l8 = true := checkDesubChildren_cons_of d24_ok d23_tl_ok
private def d25 : DesubTree := (DL 3)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 7) d25 = true := rfl
private def d23_l7 : List DesubTree := d25 :: d23_l8
private theorem d23_l7_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 7 d23_l7 = true := checkDesubChildren_cons_of d25_ok d23_l8_ok
private def d26 : DesubTree := (DL 5)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 6) d26 = true := rfl
private def d23_l6 : List DesubTree := d26 :: d23_l7
private theorem d23_l6_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 6 d23_l6 = true := checkDesubChildren_cons_of d26_ok d23_l7_ok
private def d27 : DesubTree := (DL 5)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 5) d27 = true := rfl
private def d23_l5 : List DesubTree := d27 :: d23_l6
private theorem d23_l5_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 5 d23_l5 = true := checkDesubChildren_cons_of d27_ok d23_l6_ok
private def d28 : DesubTree := (DL 3)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 4) d28 = true := rfl
private def d23_l4 : List DesubTree := d28 :: d23_l5
private theorem d23_l4_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 4 d23_l4 = true := checkDesubChildren_cons_of d28_ok d23_l5_ok
private def d29 : DesubTree := (DL 5)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 3) d29 = true := rfl
private def d23_l3 : List DesubTree := d29 :: d23_l4
private theorem d23_l3_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 3 d23_l3 = true := checkDesubChildren_cons_of d29_ok d23_l4_ok
private def d30 : DesubTree := (DL 5)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 2) d30 = true := rfl
private def d23_l2 : List DesubTree := d30 :: d23_l3
private theorem d23_l2_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 2 d23_l2 = true := checkDesubChildren_cons_of d30_ok d23_l3_ok
private def d31 : DesubTree := (DL 3)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 1) d31 = true := rfl
private def d23_l1 : List DesubTree := d31 :: d23_l2
private theorem d23_l1_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 1 d23_l1 = true := checkDesubChildren_cons_of d31_ok d23_l2_ok
private def d32 : DesubTree := (DL 3)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl h22_st (A0.setS 1 0) d32 = true := rfl
private def d23_l0 : List DesubTree := d32 :: d23_l1
private theorem d23_l0_ok : checkDesubChildren certSigmaS10Tbl h22_st A0 1 T 0 d23_l0 = true := checkDesubChildren_cons_of d32_ok d23_l1_ok
private def d23 : DesubTree := BS 1 d23_l0
private theorem d23_ok : checkDesubTree certSigmaS10Tbl h22_st A0 d23 = true := checkDesubTree_branchS_of rfl d23_l0_ok
private def h22 : HereWit := HD d23
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,T,F] h22 = true := checkHereWit_deadDesub_of (st' := h22_st) rfl d23_ok
private def t33 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SN (some (HS (SW 2446 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SN (some (DF 6)) (PR 6 1) (PR 1 2)) PF)))
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,T,F] t33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,T,F] t34 = true := rfl
private def t21 : ShortTree := SN (some h22) t33 t34
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T,F] t21 = true := checkShortTree_node_of h22_ok t33_ok t34_ok
private def t35 : ShortTree := (PR 6 1)
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T,F] t35 = true := rfl
private def t9 : ShortTree := SN (some h10) t21 t35
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F] t9 = true := checkShortTree_node_of h10_ok t21_ok t35_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def h37 : HereWit := (HS (SW 3626 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T] h37 = true := rfl
private def h39_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [3] [] [F,F,T,T] [F,F,T]),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,T]] [T] [])] 3)
private def d40_tl : List DesubTree := [(DR 5),(DR 5),(BS 0 [(DL 0),(DL 0),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 5),(DR 5)]
private theorem d40_tl_ok : checkDesubChildren certSigmaS10Tbl h39_st A0 1 F 4 d40_tl = true := rfl
private def d41 : DesubTree := (DR 5)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl h39_st (A0.setP 1 3) d41 = true := rfl
private def d40_l3 : List DesubTree := d41 :: d40_tl
private theorem d40_l3_ok : checkDesubChildren certSigmaS10Tbl h39_st A0 1 F 3 d40_l3 = true := checkDesubChildren_cons_of d41_ok d40_tl_ok
private def d42 : DesubTree := (DR 5)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl h39_st (A0.setP 1 2) d42 = true := rfl
private def d40_l2 : List DesubTree := d42 :: d40_l3
private theorem d40_l2_ok : checkDesubChildren certSigmaS10Tbl h39_st A0 1 F 2 d40_l2 = true := checkDesubChildren_cons_of d42_ok d40_l3_ok
private def d43 : DesubTree := (DR 5)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl h39_st (A0.setP 1 1) d43 = true := rfl
private def d40_l1 : List DesubTree := d43 :: d40_l2
private theorem d40_l1_ok : checkDesubChildren certSigmaS10Tbl h39_st A0 1 F 1 d40_l1 = true := checkDesubChildren_cons_of d43_ok d40_l2_ok
private def d44_tl : List DesubTree := [(DL 0),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d44_tl_ok : checkDesubChildren certSigmaS10Tbl h39_st (A0.setP 1 0) 0 T 4 d44_tl = true := rfl
private def d45 : DesubTree := (BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)])
private theorem d45_ok : checkDesubTree certSigmaS10Tbl h39_st ((A0.setP 1 0).setS 0 3) d45 = true := rfl
private def d44_l3 : List DesubTree := d45 :: d44_tl
private theorem d44_l3_ok : checkDesubChildren certSigmaS10Tbl h39_st (A0.setP 1 0) 0 T 3 d44_l3 = true := checkDesubChildren_cons_of d45_ok d44_tl_ok
private def d46 : DesubTree := (DG 0 1)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl h39_st ((A0.setP 1 0).setS 0 2) d46 = true := rfl
private def d44_l2 : List DesubTree := d46 :: d44_l3
private theorem d44_l2_ok : checkDesubChildren certSigmaS10Tbl h39_st (A0.setP 1 0) 0 T 2 d44_l2 = true := checkDesubChildren_cons_of d46_ok d44_l3_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl h39_st ((A0.setP 1 0).setS 0 1) d47 = true := rfl
private def d44_l1 : List DesubTree := d47 :: d44_l2
private theorem d44_l1_ok : checkDesubChildren certSigmaS10Tbl h39_st (A0.setP 1 0) 0 T 1 d44_l1 = true := checkDesubChildren_cons_of d47_ok d44_l2_ok
private def d48 : DesubTree := (DL 0)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl h39_st ((A0.setP 1 0).setS 0 0) d48 = true := rfl
private def d44_l0 : List DesubTree := d48 :: d44_l1
private theorem d44_l0_ok : checkDesubChildren certSigmaS10Tbl h39_st (A0.setP 1 0) 0 T 0 d44_l0 = true := checkDesubChildren_cons_of d48_ok d44_l1_ok
private def d44 : DesubTree := BS 0 d44_l0
private theorem d44_ok : checkDesubTree certSigmaS10Tbl h39_st (A0.setP 1 0) d44 = true := checkDesubTree_branchS_of rfl d44_l0_ok
private def d40_l0 : List DesubTree := d44 :: d40_l1
private theorem d40_l0_ok : checkDesubChildren certSigmaS10Tbl h39_st A0 1 F 0 d40_l0 = true := checkDesubChildren_cons_of d44_ok d40_l1_ok
private def d40 : DesubTree := BP 1 d40_l0
private theorem d40_ok : checkDesubTree certSigmaS10Tbl h39_st A0 d40 = true := checkDesubTree_branchP_of rfl d40_l0_ok
private def h39 : HereWit := HD d40
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,T] h39 = true := checkHereWit_deadDesub_of (st' := h39_st) rfl d40_ok
private def h50 : HereWit := (DF 1)
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,F,T] h50 = true := rfl
private def t51 : ShortTree := PF
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,F,T] t51 = true := rfl
private def h53 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 1 0),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h53_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T,F,F,T] h53 = true := rfl
private def h55 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h55_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,T,F,F,T] h55 = true := rfl
private def h57 : HereWit := (DF 1)
private theorem h57_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,F,T,F,F,T] h57 = true := rfl
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,F,T,F,F,T] t58 = true := rfl
private def h60 : HereWit := (DF 1)
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T,F,F,T,F,F,T] h60 = true := rfl
private def t61 : ShortTree := PF
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T,F,F,T,F,F,T] t61 = true := rfl
private def h63 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 1 0),(DG 0 1),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T,T,F,F,T,F,F,T] h63 = true := rfl
private def h65 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 1 0),(DL 0),(DG 1 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h65_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,T,T,F,F,T,F,F,T] h65 = true := rfl
private def t66 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 6)) (PR 6 1) (SL (HS (SW 2447 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])))))
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,T,T,F,F,T,F,F,T] t66 = true := rfl
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,T,T,F,F,T,F,F,T] t67 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t67
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T,T,F,F,T,F,F,T] t64 = true := checkShortTree_node_of h65_ok t66_ok t67_ok
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T,T,F,F,T,F,F,T] t68 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t68
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T,F,F,T,F,F,T] t62 = true := checkShortTree_node_of h63_ok t64_ok t68_ok
private def t59 : ShortTree := SN (some h60) t61 t62
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,F,T,F,F,T] t59 = true := checkShortTree_node_of h60_ok t61_ok t62_ok
private def t56 : ShortTree := SN (some h57) t58 t59
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,T,F,F,T] t56 = true := checkShortTree_node_of h57_ok t58_ok t59_ok
private def t69 : ShortTree := PF
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,T,F,F,T] t69 = true := rfl
private def t54 : ShortTree := SN (some h55) t56 t69
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T,F,F,T] t54 = true := checkShortTree_node_of h55_ok t56_ok t69_ok
private def h71 : HereWit := (HS (SW 2448 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h71_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T,T,F,F,T] h71 = true := rfl
private def h73 : HereWit := (DF 6)
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,T,T,F,F,T] h73 = true := rfl
private def t74 : ShortTree := (PR 6 1)
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,T,T,F,F,T] t74 = true := rfl
private def h76 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 1 0),(DG 0 1),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T,F,T,T,F,F,T] h76 = true := rfl
private def h78 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 1 0),(DL 0),(DG 1 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,T,F,T,T,F,F,T] h78 = true := rfl
private def h80 : HereWit := (DF 1)
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,F,T,F,T,T,F,F,T] h80 = true := rfl
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,F,T,F,T,T,F,F,T] t81 = true := rfl
private def h83 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 1 0),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h83_ok : checkHereWit certSigmaS10Tbl st_1669 2 [T,F,F,T,F,T,T,F,F,T] h83 = true := rfl
private def h85 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5)]))
private theorem h85_ok : checkHereWit certSigmaS10Tbl st_1669 2 [F,T,F,F,T,F,T,T,F,F,T] h85 = true := rfl
private def t86 : ShortTree := (SL (DF 1))
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,T,F,F,T,F,T,T,F,F,T] t86 = true := rfl
private def t87 : ShortTree := PF
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,T,F,F,T,F,T,T,F,F,T] t87 = true := rfl
private def t84 : ShortTree := SN (some h85) t86 t87
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T,F,F,T,F,T,T,F,F,T] t84 = true := checkShortTree_node_of h85_ok t86_ok t87_ok
private def t88 : ShortTree := (PR 1 2)
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T,F,F,T,F,T,T,F,F,T] t88 = true := rfl
private def t82 : ShortTree := SN (some h83) t84 t88
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,F,T,F,T,T,F,F,T] t82 = true := checkShortTree_node_of h83_ok t84_ok t88_ok
private def t79 : ShortTree := SN (some h80) t81 t82
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,T,F,T,T,F,F,T] t79 = true := checkShortTree_node_of h80_ok t81_ok t82_ok
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,T,F,T,T,F,F,T] t89 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t89
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T,F,T,T,F,F,T] t77 = true := checkShortTree_node_of h78_ok t79_ok t89_ok
private def t90 : ShortTree := PF
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T,F,T,T,F,F,T] t90 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t90
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,T,T,F,F,T] t75 = true := checkShortTree_node_of h76_ok t77_ok t90_ok
private def t72 : ShortTree := SN (some h73) t74 t75
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T,T,F,F,T] t72 = true := checkShortTree_node_of h73_ok t74_ok t75_ok
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T,T,F,F,T] t91 = true := rfl
private def t70 : ShortTree := SN (some h71) t72 t91
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T,F,F,T] t70 = true := checkShortTree_node_of h71_ok t72_ok t91_ok
private def t52 : ShortTree := SN (some h53) t54 t70
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,F,T] t52 = true := checkShortTree_node_of h53_ok t54_ok t70_ok
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,F,T] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def t92 : ShortTree := (PR 1 2)
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,F,T] t92 = true := rfl
private def t38 : ShortTree := SN (some h39) t49 t92
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [F,T] t38 = true := checkShortTree_node_of h39_ok t49_ok t92_ok
private def t93 : ShortTree := (PR 6 1)
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T,T] t93 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t93
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [T] t36 = true := checkShortTree_node_of h37_ok t38_ok t93_ok
private def t5 : ShortTree := SN none t6 t36
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_1669 2 F [] t5 = true := checkShortTree_node_of rfl t6_ok t36_ok
private theorem st_1669_ok : ∃ st mv, certSigmaS10Tbl.get 1669 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1669) (mv := MF 2 F (LS (SW 2445 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t5) rfl (checkSigmaMove_freeze_of rfl rfl t5_ok)

private def st_1670 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T]] [T] [])] 1)
private def lst_1670 : SState := ⟨st_1670.frags, setBit4 st_1670.lmask 1⟩
private def d94_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])]
private theorem d94_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1670 A0 0 T 6 d94_tl = true := rfl
private def d95 : DesubTree := (DL 0)
private theorem d95_ok : checkDesubTree certSigmaS10Tbl lst_1670 (A0.setS 0 5) d95 = true := rfl
private def d94_l5 : List DesubTree := d95 :: d94_tl
private theorem d94_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1670 A0 0 T 5 d94_l5 = true := checkDesubChildren_cons_of d95_ok d94_tl_ok
private def d96 : DesubTree := (DL 0)
private theorem d96_ok : checkDesubTree certSigmaS10Tbl lst_1670 (A0.setS 0 4) d96 = true := rfl
private def d94_l4 : List DesubTree := d96 :: d94_l5
private theorem d94_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1670 A0 0 T 4 d94_l4 = true := checkDesubChildren_cons_of d96_ok d94_l5_ok
private def d97 : DesubTree := (DL 0)
private theorem d97_ok : checkDesubTree certSigmaS10Tbl lst_1670 (A0.setS 0 3) d97 = true := rfl
private def d94_l3 : List DesubTree := d97 :: d94_l4
private theorem d94_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1670 A0 0 T 3 d94_l3 = true := checkDesubChildren_cons_of d97_ok d94_l4_ok
private def d98 : DesubTree := (DL 0)
private theorem d98_ok : checkDesubTree certSigmaS10Tbl lst_1670 (A0.setS 0 2) d98 = true := rfl
private def d94_l2 : List DesubTree := d98 :: d94_l3
private theorem d94_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1670 A0 0 T 2 d94_l2 = true := checkDesubChildren_cons_of d98_ok d94_l3_ok
private def d99 : DesubTree := (DL 0)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl lst_1670 (A0.setS 0 1) d99 = true := rfl
private def d94_l1 : List DesubTree := d99 :: d94_l2
private theorem d94_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1670 A0 0 T 1 d94_l1 = true := checkDesubChildren_cons_of d99_ok d94_l2_ok
private def d100 : DesubTree := (DL 0)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl lst_1670 (A0.setS 0 0) d100 = true := rfl
private def d94_l0 : List DesubTree := d100 :: d94_l1
private theorem d94_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1670 A0 0 T 0 d94_l0 = true := checkDesubChildren_cons_of d100_ok d94_l1_ok
private def d94 : DesubTree := BS 0 d94_l0
private theorem d94_ok : checkDesubTree certSigmaS10Tbl lst_1670 A0 d94 = true := checkDesubTree_branchS_of rfl d94_l0_ok
private def t101 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 5 1) (PR 6 1))) (PR 4 0))
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1670 1 F [] t101 = true := rfl
private theorem st_1670_ok : ∃ st mv, certSigmaS10Tbl.get 1670 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1670) (mv := MF 1 F (LD d94) t101) rfl (checkSigmaMove_freeze_of rfl d94_ok t101_ok)

private def st_1671 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T]] [T] [])] 1)
private def lst_1671 : SState := ⟨st_1671.frags, setBit4 st_1671.lmask 1⟩
private def d102_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])]
private theorem d102_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1671 A0 0 T 6 d102_tl = true := rfl
private def d103 : DesubTree := (DL 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl lst_1671 (A0.setS 0 5) d103 = true := rfl
private def d102_l5 : List DesubTree := d103 :: d102_tl
private theorem d102_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1671 A0 0 T 5 d102_l5 = true := checkDesubChildren_cons_of d103_ok d102_tl_ok
private def d104 : DesubTree := (DL 0)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl lst_1671 (A0.setS 0 4) d104 = true := rfl
private def d102_l4 : List DesubTree := d104 :: d102_l5
private theorem d102_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1671 A0 0 T 4 d102_l4 = true := checkDesubChildren_cons_of d104_ok d102_l5_ok
private def d105 : DesubTree := (DL 0)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl lst_1671 (A0.setS 0 3) d105 = true := rfl
private def d102_l3 : List DesubTree := d105 :: d102_l4
private theorem d102_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1671 A0 0 T 3 d102_l3 = true := checkDesubChildren_cons_of d105_ok d102_l4_ok
private def d106 : DesubTree := (DL 0)
private theorem d106_ok : checkDesubTree certSigmaS10Tbl lst_1671 (A0.setS 0 2) d106 = true := rfl
private def d102_l2 : List DesubTree := d106 :: d102_l3
private theorem d102_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1671 A0 0 T 2 d102_l2 = true := checkDesubChildren_cons_of d106_ok d102_l3_ok
private def d107 : DesubTree := (DL 0)
private theorem d107_ok : checkDesubTree certSigmaS10Tbl lst_1671 (A0.setS 0 1) d107 = true := rfl
private def d102_l1 : List DesubTree := d107 :: d102_l2
private theorem d102_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1671 A0 0 T 1 d102_l1 = true := checkDesubChildren_cons_of d107_ok d102_l2_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS10Tbl lst_1671 (A0.setS 0 0) d108 = true := rfl
private def d102_l0 : List DesubTree := d108 :: d102_l1
private theorem d102_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1671 A0 0 T 0 d102_l0 = true := checkDesubChildren_cons_of d108_ok d102_l1_ok
private def d102 : DesubTree := BS 0 d102_l0
private theorem d102_ok : checkDesubTree certSigmaS10Tbl lst_1671 A0 d102 = true := checkDesubTree_branchS_of rfl d102_l0_ok
private def t109 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (PR 5 1) (PR 6 1)))
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1671 1 F [] t109 = true := rfl
private theorem st_1671_ok : ∃ st mv, certSigmaS10Tbl.get 1671 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1671) (mv := MF 1 F (LD d102) t109) rfl (checkSigmaMove_freeze_of rfl d102_ok t109_ok)

private def sl3 : List SigmaMove := [
  (MF 1 F (LS (SW 2449 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 5 1)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1672 sl3 = true := rfl

private def st_1673 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_1673 : SState := ⟨st_1673.frags, setBit4 st_1673.lmask 1⟩
private def d110_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]
private theorem d110_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1673 A0 0 T 6 d110_tl = true := rfl
private def d111 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])
private theorem d111_ok : checkDesubTree certSigmaS10Tbl lst_1673 (A0.setS 0 5) d111 = true := rfl
private def d110_l5 : List DesubTree := d111 :: d110_tl
private theorem d110_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1673 A0 0 T 5 d110_l5 = true := checkDesubChildren_cons_of d111_ok d110_tl_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl lst_1673 (A0.setS 0 4) d112 = true := rfl
private def d110_l4 : List DesubTree := d112 :: d110_l5
private theorem d110_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1673 A0 0 T 4 d110_l4 = true := checkDesubChildren_cons_of d112_ok d110_l5_ok
private def d113 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])
private theorem d113_ok : checkDesubTree certSigmaS10Tbl lst_1673 (A0.setS 0 3) d113 = true := rfl
private def d110_l3 : List DesubTree := d113 :: d110_l4
private theorem d110_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1673 A0 0 T 3 d110_l3 = true := checkDesubChildren_cons_of d113_ok d110_l4_ok
private def d114 : DesubTree := (DL 0)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl lst_1673 (A0.setS 0 2) d114 = true := rfl
private def d110_l2 : List DesubTree := d114 :: d110_l3
private theorem d110_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1673 A0 0 T 2 d110_l2 = true := checkDesubChildren_cons_of d114_ok d110_l3_ok
private def d115 : DesubTree := (DL 0)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl lst_1673 (A0.setS 0 1) d115 = true := rfl
private def d110_l1 : List DesubTree := d115 :: d110_l2
private theorem d110_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1673 A0 0 T 1 d110_l1 = true := checkDesubChildren_cons_of d115_ok d110_l2_ok
private def d116 : DesubTree := (DL 0)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl lst_1673 (A0.setS 0 0) d116 = true := rfl
private def d110_l0 : List DesubTree := d116 :: d110_l1
private theorem d110_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1673 A0 0 T 0 d110_l0 = true := checkDesubChildren_cons_of d116_ok d110_l1_ok
private def d110 : DesubTree := BS 0 d110_l0
private theorem d110_ok : checkDesubTree certSigmaS10Tbl lst_1673 A0 d110 = true := checkDesubTree_branchS_of rfl d110_l0_ok
private def t117 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 5)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 5 1))
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_1673 1 F [] t117 = true := rfl
private theorem st_1673_ok : ∃ st mv, certSigmaS10Tbl.get 1673 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1673) (mv := MF 1 F (LD d110) t117) rfl (checkSigmaMove_freeze_of rfl d110_ok t117_ok)

private def st_1674 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T]] [T] [])] 1)
private def lst_1674 : SState := ⟨st_1674.frags, setBit4 st_1674.lmask 1⟩
private def d118_tl : List DesubTree := [(DR 0),(DR 0)]
private theorem d118_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 7 d118_tl = true := rfl
private def d119_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d119_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1674 (A0.setP 0 6) 0 T 4 d119_tl = true := rfl
private def d120 : DesubTree := (BP 1 [(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d120_ok : checkDesubTree certSigmaS10Tbl lst_1674 ((A0.setP 0 6).setS 0 3) d120 = true := rfl
private def d119_l3 : List DesubTree := d120 :: d119_tl
private theorem d119_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1674 (A0.setP 0 6) 0 T 3 d119_l3 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d121 : DesubTree := (DL 0)
private theorem d121_ok : checkDesubTree certSigmaS10Tbl lst_1674 ((A0.setP 0 6).setS 0 2) d121 = true := rfl
private def d119_l2 : List DesubTree := d121 :: d119_l3
private theorem d119_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1674 (A0.setP 0 6) 0 T 2 d119_l2 = true := checkDesubChildren_cons_of d121_ok d119_l3_ok
private def d122 : DesubTree := (DL 0)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl lst_1674 ((A0.setP 0 6).setS 0 1) d122 = true := rfl
private def d119_l1 : List DesubTree := d122 :: d119_l2
private theorem d119_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1674 (A0.setP 0 6) 0 T 1 d119_l1 = true := checkDesubChildren_cons_of d122_ok d119_l2_ok
private def d123 : DesubTree := (DL 0)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl lst_1674 ((A0.setP 0 6).setS 0 0) d123 = true := rfl
private def d119_l0 : List DesubTree := d123 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1674 (A0.setP 0 6) 0 T 0 d119_l0 = true := checkDesubChildren_cons_of d123_ok d119_l1_ok
private def d119 : DesubTree := BS 0 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS10Tbl lst_1674 (A0.setP 0 6) d119 = true := checkDesubTree_branchS_of rfl d119_l0_ok
private def d118_l6 : List DesubTree := d119 :: d118_tl
private theorem d118_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 6 d118_l6 = true := checkDesubChildren_cons_of d119_ok d118_tl_ok
private def d124 : DesubTree := (DR 0)
private theorem d124_ok : checkDesubTree certSigmaS10Tbl lst_1674 (A0.setP 0 5) d124 = true := rfl
private def d118_l5 : List DesubTree := d124 :: d118_l6
private theorem d118_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 5 d118_l5 = true := checkDesubChildren_cons_of d124_ok d118_l6_ok
private def d125 : DesubTree := (DR 0)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl lst_1674 (A0.setP 0 4) d125 = true := rfl
private def d118_l4 : List DesubTree := d125 :: d118_l5
private theorem d118_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 4 d118_l4 = true := checkDesubChildren_cons_of d125_ok d118_l5_ok
private def d126 : DesubTree := (DR 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl lst_1674 (A0.setP 0 3) d126 = true := rfl
private def d118_l3 : List DesubTree := d126 :: d118_l4
private theorem d118_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 3 d118_l3 = true := checkDesubChildren_cons_of d126_ok d118_l4_ok
private def d127 : DesubTree := (DR 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl lst_1674 (A0.setP 0 2) d127 = true := rfl
private def d118_l2 : List DesubTree := d127 :: d118_l3
private theorem d118_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 2 d118_l2 = true := checkDesubChildren_cons_of d127_ok d118_l3_ok
private def d128 : DesubTree := (DR 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl lst_1674 (A0.setP 0 1) d128 = true := rfl
private def d118_l1 : List DesubTree := d128 :: d118_l2
private theorem d118_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 1 d118_l1 = true := checkDesubChildren_cons_of d128_ok d118_l2_ok
private def d129 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d129_ok : checkDesubTree certSigmaS10Tbl lst_1674 (A0.setP 0 0) d129 = true := rfl
private def d118_l0 : List DesubTree := d129 :: d118_l1
private theorem d118_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1674 A0 0 F 0 d118_l0 = true := checkDesubChildren_cons_of d129_ok d118_l1_ok
private def d118 : DesubTree := BP 0 d118_l0
private theorem d118_ok : checkDesubTree certSigmaS10Tbl lst_1674 A0 d118 = true := checkDesubTree_branchP_of rfl d118_l0_ok
private def t130 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1)))
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_1674 1 F [] t130 = true := rfl
private theorem st_1674_ok : ∃ st mv, certSigmaS10Tbl.get 1674 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1674) (mv := MF 1 F (LD d118) t130) rfl (checkSigmaMove_freeze_of rfl d118_ok t130_ok)

private def sl4 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 6 1))) (PR 4 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1675 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 6 1))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1676 sl5 = true := rfl

private def st_1677 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t131 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 4 0))
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_1677 1 F [] t131 = true := rfl
private theorem st_1677_ok : ∃ st mv, certSigmaS10Tbl.get 1677 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1677) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t131) rfl (checkSigmaMove_freeze_of rfl rfl t131_ok)

private def st_1678 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t132 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1)))
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_1678 1 F [] t132 = true := rfl
private theorem st_1678_ok : ∃ st mv, certSigmaS10Tbl.get 1678 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1678) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t132) rfl (checkSigmaMove_freeze_of rfl rfl t132_ok)

private def st_1679 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t133 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 5 1) (SN (some (HS (SW 2451 0 2 0 0 [0,2,1,3,4,5,6,7]))) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF))) (PR 2 2)) (PR 4 0)))
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1679 1 F [] t133 = true := rfl
private theorem st_1679_ok : ∃ st mv, certSigmaS10Tbl.get 1679 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1679) (mv := MF 1 F (LS (SW 2450 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t133) rfl (checkSigmaMove_freeze_of rfl rfl t133_ok)

private def st_1680 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 1)
private def t135 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1)))
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_1680 1 F [F] t135 = true := rfl
private def t136 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 6 1) (SL (HS (SW 2453 0 2 0 0 [0,1,2,3,4,5,7,6]))))) PF) PF))) PF) (PR 5 1))) (PR 2 2)) (PR 4 0))
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1680 1 F [T] t136 = true := rfl
private def t134 : ShortTree := SN none t135 t136
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_1680 1 F [] t134 = true := checkShortTree_node_of rfl t135_ok t136_ok
private theorem st_1680_ok : ∃ st mv, certSigmaS10Tbl.get 1680 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1680) (mv := MF 1 F (LS (SW 2452 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t134) rfl (checkSigmaMove_freeze_of rfl rfl t134_ok)

private def st_1681 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t137 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 5 1))) (PR 4 0))
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1681 1 F [] t137 = true := rfl
private theorem st_1681_ok : ∃ st mv, certSigmaS10Tbl.get 1681 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1681) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t137) rfl (checkSigmaMove_freeze_of rfl rfl t137_ok)

private def st_1682 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t138 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 5 1)))
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_1682 1 F [] t138 = true := rfl
private theorem st_1682_ok : ∃ st mv, certSigmaS10Tbl.get 1682 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1682) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t138) rfl (checkSigmaMove_freeze_of rfl rfl t138_ok)

private def sl6 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 6 1))) (PR 4 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1683 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 6 1))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1684 sl7 = true := rfl

private def st_1685 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T] [F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T]] [T] [])] 1)
private def lst_1685 : SState := ⟨st_1685.frags, setBit4 st_1685.lmask 1⟩
private def d139_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d139_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 9 d139_tl = true := rfl
private def d140 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d140_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 8) d140 = true := rfl
private def d139_l8 : List DesubTree := d140 :: d139_tl
private theorem d139_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 8 d139_l8 = true := checkDesubChildren_cons_of d140_ok d139_tl_ok
private def d141 : DesubTree := (DL 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 7) d141 = true := rfl
private def d139_l7 : List DesubTree := d141 :: d139_l8
private theorem d139_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 7 d139_l7 = true := checkDesubChildren_cons_of d141_ok d139_l8_ok
private def d142 : DesubTree := (DL 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 6) d142 = true := rfl
private def d139_l6 : List DesubTree := d142 :: d139_l7
private theorem d139_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 6 d139_l6 = true := checkDesubChildren_cons_of d142_ok d139_l7_ok
private def d143 : DesubTree := (DL 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 5) d143 = true := rfl
private def d139_l5 : List DesubTree := d143 :: d139_l6
private theorem d139_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 5 d139_l5 = true := checkDesubChildren_cons_of d143_ok d139_l6_ok
private def d144 : DesubTree := (DL 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 4) d144 = true := rfl
private def d139_l4 : List DesubTree := d144 :: d139_l5
private theorem d139_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 4 d139_l4 = true := checkDesubChildren_cons_of d144_ok d139_l5_ok
private def d145 : DesubTree := (DL 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 3) d145 = true := rfl
private def d139_l3 : List DesubTree := d145 :: d139_l4
private theorem d139_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 3 d139_l3 = true := checkDesubChildren_cons_of d145_ok d139_l4_ok
private def d146 : DesubTree := (DL 0)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 2) d146 = true := rfl
private def d139_l2 : List DesubTree := d146 :: d139_l3
private theorem d139_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 2 d139_l2 = true := checkDesubChildren_cons_of d146_ok d139_l3_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 1) d147 = true := rfl
private def d139_l1 : List DesubTree := d147 :: d139_l2
private theorem d139_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 1 d139_l1 = true := checkDesubChildren_cons_of d147_ok d139_l2_ok
private def d148 : DesubTree := (DL 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl lst_1685 (A0.setS 0 0) d148 = true := rfl
private def d139_l0 : List DesubTree := d148 :: d139_l1
private theorem d139_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1685 A0 0 T 0 d139_l0 = true := checkDesubChildren_cons_of d148_ok d139_l1_ok
private def d139 : DesubTree := BS 0 d139_l0
private theorem d139_ok : checkDesubTree certSigmaS10Tbl lst_1685 A0 d139 = true := checkDesubTree_branchS_of rfl d139_l0_ok
private def t150 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0)]))) (SN (some (DF 3)) (PR 5 1) (PR 2 2)) PF))) PF) (PR 5 1)))
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_1685 1 F [F] t150 = true := rfl
private def t151 : ShortTree := (PR 3 0)
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1685 1 F [T] t151 = true := rfl
private def t149 : ShortTree := SN none t150 t151
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1685 1 F [] t149 = true := checkShortTree_node_of rfl t150_ok t151_ok
private theorem st_1685_ok : ∃ st mv, certSigmaS10Tbl.get 1685 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1685) (mv := MF 1 F (LD d139) t149) rfl (checkSigmaMove_freeze_of rfl d139_ok t149_ok)

private def st_1686 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,F,T] [F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T]] [T] [])] 1)
private def t152 : ShortTree := (SN none (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 3 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3)]))) (SN (some (DF 3)) (PR 5 1) (PR 3 0)) PF))) (PR 2 2)) (PR 5 1)))
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_1686 1 F [] t152 = true := rfl
private theorem st_1686_ok : ∃ st mv, certSigmaS10Tbl.get 1686 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1686) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t152) rfl (checkSigmaMove_freeze_of rfl rfl t152_ok)

private def st_1687 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 1)
private def t154 : ShortTree := (PL 6 0)
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_1687 2 T [F] t154 = true := rfl
private def h156 : HereWit := (DF 6)
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_1687 2 [T] h156 = true := rfl
private def h158 : HereWit := (DF 9)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_1687 2 [T,F] h158 = true := rfl
private def t159 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6)]))) (SL (DF 5)) (SL (DF 6)))) PF) PF)) PF) PF)))
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1687 2 T [T,F,F] t159 = true := rfl
private def t160 : ShortTree := (PL 5 1)
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_1687 2 T [T,F,T] t160 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_1687 2 T [T,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def t161 : ShortTree := (PL 5 1)
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_1687 2 T [T,T] t161 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t161
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_1687 2 T [T] t155 = true := checkShortTree_node_of h156_ok t157_ok t161_ok
private def t153 : ShortTree := SN none t154 t155
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1687 2 T [] t153 = true := checkShortTree_node_of rfl t154_ok t155_ok
private theorem st_1687_ok : ∃ st mv, certSigmaS10Tbl.get 1687 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1687) (mv := MF 2 T (LD (BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 0 [(DR 0),(DG 7 1),(DR 0),(DG 7 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 6),(DL 6),(DL 6),(DL 6)])) t153) rfl (checkSigmaMove_freeze_of rfl rfl t153_ok)

private def st_1688 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def h164 : HereWit := (HS (SW 3677 0 1 0 0 [0,6,1,2,3,7,4,5]))
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_1688 2 [F] h164 = true := rfl
private def h166 : HereWit := (DF 5)
private theorem h166_ok : checkHereWit certSigmaS10Tbl st_1688 2 [F,F] h166 = true := rfl
private def t167 : ShortTree := PF
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,F,F] t167 = true := rfl
private def h169 : HereWit := (HD (BP 0 [(DR 0),(DR 6),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 6),(DR 0)]))
private theorem h169_ok : checkHereWit certSigmaS10Tbl st_1688 2 [F,F,T] h169 = true := rfl
private def h171 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0)]))
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_1688 2 [F,F,T,F] h171 = true := rfl
private def t172 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SL (DF 9))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SL (DF 5)) PF) PF)) PF) PF)))
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,F,T,F,F] t172 = true := rfl
private def t173 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 9)) (SL (DF 5)) PF) PF))) PF) PF))
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,F,T,F,T] t173 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t173
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,F,T,F] t170 = true := checkShortTree_node_of h171_ok t172_ok t173_ok
private def t174 : ShortTree := (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (HD (BP 0 [(DR 0),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 0),(DR 6),(DR 0)]))) (SN (some (DF 5)) PF (SL (DF 5))) (SN (some (DF 6)) (SL (DF 9)) PF))) PF) PF)) PF) PF)
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,F,T,T] t174 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t174
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,F,T] t168 = true := checkShortTree_node_of h169_ok t170_ok t174_ok
private def t165 : ShortTree := SN (some h166) t167 t168
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,F] t165 = true := checkShortTree_node_of h166_ok t167_ok t168_ok
private def t175 : ShortTree := (PL 6 0)
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F,T] t175 = true := rfl
private def t163 : ShortTree := SN (some h164) t165 t175
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [F] t163 = true := checkShortTree_node_of h164_ok t165_ok t175_ok
private def t176 : ShortTree := (PL 6 0)
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [T] t176 = true := rfl
private def t162 : ShortTree := SN none t163 t176
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_1688 2 T [] t162 = true := checkShortTree_node_of rfl t163_ok t176_ok
private theorem st_1688_ok : ∃ st mv, certSigmaS10Tbl.get 1688 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1688) (mv := MF 2 T (LD (BS 2 [(BP 0 [(DR 0),(DG 7 1),(DR 0),(DG 7 1),(DR 0),(DR 0),(DR 0),(DG 7 1),(DR 0)]),(BP 0 [(DR 0),(DG 7 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DG 7 1),(DR 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t162) rfl (checkSigmaMove_freeze_of rfl rfl t162_ok)

private def st_1689 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T]] [T] [])] 1)
private def lst_1689 : SState := ⟨st_1689.frags, setBit4 st_1689.lmask 1⟩
private def d177_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d177_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1689 A0 0 F 1 d177_tl = true := rfl
private def d178_tl : List DesubTree := [(DG 2 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d178_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1689 (A0.setP 0 0) 1 T 4 d178_tl = true := rfl
private def d179 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d179_ok : checkDesubTree certSigmaS10Tbl lst_1689 ((A0.setP 0 0).setS 1 3) d179 = true := rfl
private def d178_l3 : List DesubTree := d179 :: d178_tl
private theorem d178_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1689 (A0.setP 0 0) 1 T 3 d178_l3 = true := checkDesubChildren_cons_of d179_ok d178_tl_ok
private def d180 : DesubTree := (DG 2 0)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl lst_1689 ((A0.setP 0 0).setS 1 2) d180 = true := rfl
private def d178_l2 : List DesubTree := d180 :: d178_l3
private theorem d178_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1689 (A0.setP 0 0) 1 T 2 d178_l2 = true := checkDesubChildren_cons_of d180_ok d178_l3_ok
private def d181 : DesubTree := (DG 2 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl lst_1689 ((A0.setP 0 0).setS 1 1) d181 = true := rfl
private def d178_l1 : List DesubTree := d181 :: d178_l2
private theorem d178_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1689 (A0.setP 0 0) 1 T 1 d178_l1 = true := checkDesubChildren_cons_of d181_ok d178_l2_ok
private def d182 : DesubTree := (DG 2 0)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl lst_1689 ((A0.setP 0 0).setS 1 0) d182 = true := rfl
private def d178_l0 : List DesubTree := d182 :: d178_l1
private theorem d178_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1689 (A0.setP 0 0) 1 T 0 d178_l0 = true := checkDesubChildren_cons_of d182_ok d178_l1_ok
private def d178 : DesubTree := BS 1 d178_l0
private theorem d178_ok : checkDesubTree certSigmaS10Tbl lst_1689 (A0.setP 0 0) d178 = true := checkDesubTree_branchS_of rfl d178_l0_ok
private def d177_l0 : List DesubTree := d178 :: d177_tl
private theorem d177_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1689 A0 0 F 0 d177_l0 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d177 : DesubTree := BP 0 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS10Tbl lst_1689 A0 d177 = true := checkDesubTree_branchP_of rfl d177_l0_ok
private def t183 : ShortTree := (SN none (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 5)) (PR 5 1) (PR 3 0)) PF))) (PR 2 2)) (PR 5 1)))
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_1689 1 F [] t183 = true := rfl
private theorem st_1689_ok : ∃ st mv, certSigmaS10Tbl.get 1689 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1689) (mv := MF 1 F (LD d177) t183) rfl (checkSigmaMove_freeze_of rfl d177_ok t183_ok)

private def sl8 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (PR 3 0) (PR 5 1))) (PR 3 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 3 0) (SN (some (DF 3)) (PR 3 0) (PR 5 1))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1690 sl8 = true := rfl

private def st_1692 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t184 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 1) (PR 2 2)) PF))) PF) (PR 5 1))) (PR 3 0))
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_1692 1 F [] t184 = true := rfl
private theorem st_1692_ok : ∃ st mv, certSigmaS10Tbl.get 1692 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1692) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t184) rfl (checkSigmaMove_freeze_of rfl rfl t184_ok)

private def sl9 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 1) (PR 3 0)) PF))) (PR 2 2)) (PR 5 1))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1693 sl9 = true := rfl

private def st_1694 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t185 : ShortTree := (SN none (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HS (SW 2455 0 1 0 0 [0,6,1,2,3,7,4,5])))) PF) PF))) (PL 6 0))) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0))
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_1694 2 T [] t185 = true := rfl
private theorem st_1694_ok : ∃ st mv, certSigmaS10Tbl.get 1694 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1694) (mv := MF 2 T (LS (SW 2454 0 2 1 0 [0,1,2,6,7,9,8,3,4,5])) t185) rfl (checkSigmaMove_freeze_of rfl rfl t185_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 2456 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1695 sl10 = true := rfl

private def st_1696 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 1)
private def h188 : HereWit := (DF 6)
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_1696 2 [F] h188 = true := rfl
private def h190 : HereWit := (DF 5)
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_1696 2 [F,F] h190 = true := rfl
private def t191 : ShortTree := PF
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,F,F] t191 = true := rfl
private def h193 : HereWit := (DF 6)
private theorem h193_ok : checkHereWit certSigmaS10Tbl st_1696 2 [F,F,T] h193 = true := rfl
private def h195 : HereWit := (DF 9)
private theorem h195_ok : checkHereWit certSigmaS10Tbl st_1696 2 [F,F,T,F] h195 = true := rfl
private def t196 : ShortTree := (SN (some (DF 5)) PF (SN (some (HS (SW 2458 0 1 0 0 [0,6,1,2,3,7,4,5]))) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SL (HS (SW 2459 0 1 0 0 [0,6,1,2,3,7,4,5])))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) PF)) PF) PF)))
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,F,T,F,F] t196 = true := rfl
private def t197 : ShortTree := (PL 6 0)
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,F,T,F,T] t197 = true := rfl
private def t194 : ShortTree := SN (some h195) t196 t197
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,F,T,F] t194 = true := checkShortTree_node_of h195_ok t196_ok t197_ok
private def t198 : ShortTree := (PL 6 0)
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,F,T,T] t198 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t198
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,F,T] t192 = true := checkShortTree_node_of h193_ok t194_ok t198_ok
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,F] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t199 : ShortTree := (PL 6 0)
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F,T] t199 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t199
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [F] t187 = true := checkShortTree_node_of h188_ok t189_ok t199_ok
private def t200 : ShortTree := (PL 6 0)
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [T] t200 = true := rfl
private def t186 : ShortTree := SN none t187 t200
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_1696 2 T [] t186 = true := checkShortTree_node_of rfl t187_ok t200_ok
private theorem st_1696_ok : ∃ st mv, certSigmaS10Tbl.get 1696 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1696) (mv := MF 2 T (LS (SW 2457 0 2 1 0 [0,1,2,6,7,9,8,3,4,5])) t186) rfl (checkSigmaMove_freeze_of rfl rfl t186_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LS (SW 2460 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1697 sl11 = true := rfl

private def st_1698 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t201 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 1) (PR 2 2)) PF))) PF) (PR 5 1))) (PR 3 0))
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_1698 1 F [] t201 = true := rfl
private theorem st_1698_ok : ∃ st mv, certSigmaS10Tbl.get 1698 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1698) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t201) rfl (checkSigmaMove_freeze_of rfl rfl t201_ok)

private def sl12 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 1) (PR 3 0)) PF))) (PR 2 2)) (PR 5 1))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1699 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (PR 3 0) (PR 5 1))) (PR 3 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 3 0) (SN (some (DF 3)) (PR 3 0) (PR 5 1))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1700 sl13 = true := rfl

private def st_1702 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[T],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 3)
private def h204 : HereWit := (DF 6)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F] h204 = true := rfl
private def t205 : ShortTree := (PR 6 1)
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F] t205 = true := rfl
private def h207 : HereWit := (HD (BS 1 [(DL 5),(DL 5),(DL 3),(DL 3),(DL 5),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h207_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,F] h207 = true := rfl
private def h209 : HereWit := (HD (BS 1 [(DL 5),(DL 5),(DL 3),(DL 3),(DL 5),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h209_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,T,F] h209 = true := rfl
private def h211 : HereWit := (DF 1)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,F,T,F] h211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,F,T,F] t212 = true := rfl
private def h214 : HereWit := (DF 6)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,F,F,T,F] h214 = true := rfl
private def t215 : ShortTree := (PR 6 1)
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,F,F,T,F] t215 = true := rfl
private def h217 : HereWit := (HD (BS 1 [(DL 5),(DL 5),(DL 3),(DL 3),(DL 5),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 1 0),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,T,F,F,T,F] h217 = true := rfl
private def t218 : ShortTree := (SN (some (DF 1)) (PR 1 2) (PR 6 1))
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,T,F,F,T,F] t218 = true := rfl
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,T,F,F,T,F] t219 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,F,F,T,F] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,F,T,F] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,T,F] t220 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t220
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,F] t208 = true := checkShortTree_node_of h209_ok t210_ok t220_ok
private def t221 : ShortTree := (PR 1 2)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,F] t221 = true := rfl
private def t206 : ShortTree := SN (some h207) t208 t221
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F] t206 = true := checkShortTree_node_of h207_ok t208_ok t221_ok
private def t203 : ShortTree := SN (some h204) t205 t206
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F] t203 = true := checkShortTree_node_of h204_ok t205_ok t206_ok
private def h223 : HereWit := (HS (SW 3625 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))
private theorem h223_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T] h223 = true := rfl
private def h225 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,T] h225 = true := rfl
private def h227 : HereWit := (DF 1)
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,F,T] h227 = true := rfl
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,F,T] t228 = true := rfl
private def h230 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,F,F,T] h230 = true := rfl
private def h232 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h232_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,T,F,F,T] h232 = true := rfl
private def h234 : HereWit := (DF 1)
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,F,T,F,F,T] h234 = true := rfl
private def t235 : ShortTree := PF
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,F,T,F,F,T] t235 = true := rfl
private def h237 : HereWit := (DF 1)
private theorem h237_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,F,F,T,F,F,T] h237 = true := rfl
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,F,F,T,F,F,T] t238 = true := rfl
private def h240 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,T,F,F,T,F,F,T] h240 = true := rfl
private def h242 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h242_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,T,T,F,F,T,F,F,T] h242 = true := rfl
private def t243 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (HS (SW 2462 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])))))
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,T,T,F,F,T,F,F,T] t243 = true := rfl
private def t244 : ShortTree := PF
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,T,T,F,F,T,F,F,T] t244 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t244
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,T,F,F,T,F,F,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t244_ok
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,T,F,F,T,F,F,T] t245 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t245
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,F,F,T,F,F,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t245_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,F,T,F,F,T] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t233 : ShortTree := SN (some h234) t235 t236
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,T,F,F,T] t233 = true := checkShortTree_node_of h234_ok t235_ok t236_ok
private def t246 : ShortTree := PF
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,T,F,F,T] t246 = true := rfl
private def t231 : ShortTree := SN (some h232) t233 t246
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,F,F,T] t231 = true := checkShortTree_node_of h232_ok t233_ok t246_ok
private def h248 : HereWit := (HS (SW 2463 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,T,F,F,T] h248 = true := rfl
private def h250 : HereWit := (DF 1)
private theorem h250_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,T,T,F,F,T] h250 = true := rfl
private def t251 : ShortTree := (PR 1 2)
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,T,T,F,F,T] t251 = true := rfl
private def h253 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,F,T,T,F,F,T] h253 = true := rfl
private def h255 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,T,F,T,T,F,F,T] h255 = true := rfl
private def h257 : HereWit := (DF 1)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,F,T,F,T,T,F,F,T] h257 = true := rfl
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,F,T,F,T,T,F,F,T] t258 = true := rfl
private def h260 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_1702 2 [T,F,F,T,F,T,T,F,F,T] h260 = true := rfl
private def h262 : HereWit := (HD (BS 1 [(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DG 4 0),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 5),(DL 3),(DL 5),(DL 5),(DL 3),(DL 3),(DL 3)]))
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_1702 2 [F,T,F,F,T,F,T,T,F,F,T] h262 = true := rfl
private def t263 : ShortTree := (SL (DF 1))
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,T,F,F,T,F,T,T,F,F,T] t263 = true := rfl
private def t264 : ShortTree := PF
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,T,F,F,T,F,T,T,F,F,T] t264 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t264
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,F,F,T,F,T,T,F,F,T] t261 = true := checkShortTree_node_of h262_ok t263_ok t264_ok
private def t265 : ShortTree := (PR 6 1)
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,F,F,T,F,T,T,F,F,T] t265 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t265
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,F,T,F,T,T,F,F,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t265_ok
private def t256 : ShortTree := SN (some h257) t258 t259
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,T,F,T,T,F,F,T] t256 = true := checkShortTree_node_of h257_ok t258_ok t259_ok
private def t266 : ShortTree := PF
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,T,F,T,T,F,F,T] t266 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t266
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,F,T,T,F,F,T] t254 = true := checkShortTree_node_of h255_ok t256_ok t266_ok
private def t267 : ShortTree := PF
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,F,T,T,F,F,T] t267 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t267
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,T,T,F,F,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t267_ok
private def t249 : ShortTree := SN (some h250) t251 t252
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T,T,F,F,T] t249 = true := checkShortTree_node_of h250_ok t251_ok t252_ok
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,T,F,F,T] t268 = true := rfl
private def t247 : ShortTree := SN (some h248) t249 t268
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T,F,F,T] t247 = true := checkShortTree_node_of h248_ok t249_ok t268_ok
private def t229 : ShortTree := SN (some h230) t231 t247
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,F,T] t229 = true := checkShortTree_node_of h230_ok t231_ok t247_ok
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,F,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t269 : ShortTree := (PR 6 1)
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,F,T] t269 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t269
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [F,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t269_ok
private def t270 : ShortTree := (PR 1 2)
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T,T] t270 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t270
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [T] t222 = true := checkShortTree_node_of h223_ok t224_ok t270_ok
private def t202 : ShortTree := SN none t203 t222
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1702 2 F [] t202 = true := checkShortTree_node_of rfl t203_ok t222_ok
private theorem st_1702_ok : ∃ st mv, certSigmaS10Tbl.get 1702 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1702) (mv := MF 2 F (LS (SW 2461 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) t202) rfl (checkSigmaMove_freeze_of rfl rfl t202_ok)

private def st_1703 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t272 : ShortTree := (SN (some (DF 5)) (PR 5 2) (PR 6 0))
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [F] t272 = true := rfl
private def h274 : HereWit := (HS (SW 3678 1 0 0 0 [7,3,5,4,6,0,2,1]))
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_1703 2 [T] h274 = true := rfl
private def h276 : HereWit := (DF 6)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_1703 2 [F,T] h276 = true := rfl
private def h278 : HereWit := (DF 5)
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_1703 2 [F,F,T] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [F,F,F,T] t279 = true := rfl
private def h281 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h281_ok : checkHereWit certSigmaS10Tbl st_1703 2 [T,F,F,T] h281 = true := rfl
private def t282 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SL (DF 6)))) PF) PF))) PF)
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [F,T,F,F,T] t282 = true := rfl
private def t283 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (PR 6 0) (SN (some (DF 9)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (SL (DF 5)) PF) (PR 5 2))) PF) PF)) PF)
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [T,T,F,F,T] t283 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t283
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [T,F,F,T] t280 = true := checkShortTree_node_of h281_ok t282_ok t283_ok
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [F,F,T] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t284 : ShortTree := (PR 5 2)
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [T,F,T] t284 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t284
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [F,T] t275 = true := checkShortTree_node_of h276_ok t277_ok t284_ok
private def t285 : ShortTree := (PR 6 0)
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [T,T] t285 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t285
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [T] t273 = true := checkShortTree_node_of h274_ok t275_ok t285_ok
private def t271 : ShortTree := SN none t272 t273
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_1703 2 F [] t271 = true := checkShortTree_node_of rfl t272_ok t273_ok
private theorem st_1703_ok : ∃ st mv, certSigmaS10Tbl.get 1703 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1703) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1),(DL 6),(DG 7 1)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t271) rfl (checkSigmaMove_freeze_of rfl rfl t271_ok)

private def st_1704 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 1)
private def t287 : ShortTree := (PR 9 1)
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [F] t287 = true := rfl
private def h289 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_1704 2 [T] h289 = true := rfl
private def h291 : HereWit := (DF 6)
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_1704 2 [F,T] h291 = true := rfl
private def h293 : HereWit := (DF 5)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_1704 2 [F,F,T] h293 = true := rfl
private def t294 : ShortTree := PF
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [F,F,F,T] t294 = true := rfl
private def h296 : HereWit := (DF 6)
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_1704 2 [T,F,F,T] h296 = true := rfl
private def t297 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SL (DF 6)))) PF) PF))) PF)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [F,T,F,F,T] t297 = true := rfl
private def t298 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (PR 6 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) (PR 5 2))) PF) PF)) PF)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [T,T,F,F,T] t298 = true := rfl
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [T,F,F,T] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [F,F,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t299 : ShortTree := (PR 5 2)
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [T,F,T] t299 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t299
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [F,T] t290 = true := checkShortTree_node_of h291_ok t292_ok t299_ok
private def t300 : ShortTree := (PR 6 0)
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [T,T] t300 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t300
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [T] t288 = true := checkShortTree_node_of h289_ok t290_ok t300_ok
private def t286 : ShortTree := SN none t287 t288
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1704 2 F [] t286 = true := checkShortTree_node_of rfl t287_ok t288_ok
private theorem st_1704_ok : ∃ st mv, certSigmaS10Tbl.get 1704 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1704) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1)]),(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t286) rfl (checkSigmaMove_freeze_of rfl rfl t286_ok)

private def sl14 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PR 5 2) (PR 9 1)) (PR 6 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1705 sl14 = true := rfl

private def st_1706 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def t302 : ShortTree := (SN (some (DF 5)) (PR 5 2) (PR 6 0))
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [F] t302 = true := rfl
private def h304 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_1706 2 [T] h304 = true := rfl
private def h306 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h306_ok : checkHereWit certSigmaS10Tbl st_1706 2 [F,T] h306 = true := rfl
private def h308 : HereWit := (DF 5)
private theorem h308_ok : checkHereWit certSigmaS10Tbl st_1706 2 [F,F,T] h308 = true := rfl
private def t309 : ShortTree := PF
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [F,F,F,T] t309 = true := rfl
private def h311 : HereWit := (DF 6)
private theorem h311_ok : checkHereWit certSigmaS10Tbl st_1706 2 [T,F,F,T] h311 = true := rfl
private def t312 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SL (DF 9)))) PF) PF))) PF)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [F,T,F,F,T] t312 = true := rfl
private def t313 : ShortTree := (SN (some (DF 9)) (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6)]))) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) (PR 5 2))) PF) PF)) PF)
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [T,T,F,F,T] t313 = true := rfl
private def t310 : ShortTree := SN (some h311) t312 t313
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [T,F,F,T] t310 = true := checkShortTree_node_of h311_ok t312_ok t313_ok
private def t307 : ShortTree := SN (some h308) t309 t310
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [F,F,T] t307 = true := checkShortTree_node_of h308_ok t309_ok t310_ok
private def t314 : ShortTree := (PR 5 2)
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [T,F,T] t314 = true := rfl
private def t305 : ShortTree := SN (some h306) t307 t314
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [F,T] t305 = true := checkShortTree_node_of h306_ok t307_ok t314_ok
private def t315 : ShortTree := (PR 6 0)
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [T,T] t315 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t315
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [T] t303 = true := checkShortTree_node_of h304_ok t305_ok t315_ok
private def t301 : ShortTree := SN none t302 t303
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1706 2 F [] t301 = true := checkShortTree_node_of rfl t302_ok t303_ok
private theorem st_1706_ok : ∃ st mv, certSigmaS10Tbl.get 1706 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1706) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6)]),(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t301) rfl (checkSigmaMove_freeze_of rfl rfl t301_ok)

private def st_1707 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F]] [F] [])] 1)
private def t316 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 2) (PR 9 1))) PF) (PR 6 0))) (PR 6 0))
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1707 2 F [] t316 = true := rfl
private theorem st_1707_ok : ∃ st mv, certSigmaS10Tbl.get 1707 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1707) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BP 2 [(DR 6),(DR 6),(DG 7 0),(DR 6),(DG 7 0),(DR 6),(DR 6),(DR 6),(DR 6)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t316) rfl (checkSigmaMove_freeze_of rfl rfl t316_ok)

private def st_1708 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t318 : ShortTree := (PL 6 0)
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [F] t318 = true := rfl
private def h320 : HereWit := (DF 6)
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_1708 2 [T] h320 = true := rfl
private def t321 : ShortTree := (PL 6 0)
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,F] t321 = true := rfl
private def h323 : HereWit := (DF 6)
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_1708 2 [T,T] h323 = true := rfl
private def h325 : HereWit := (DF 6)
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_1708 2 [T,T,F] h325 = true := rfl
private def h327 : HereWit := (DF 5)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_1708 2 [T,T,F,F] h327 = true := rfl
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,T,F,F,F] t328 = true := rfl
private def t329 : ShortTree := (SN (some (HS (SW 2465 0 1 0 0 [6,0,1,2,7,3,4,5]))) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,T,F,F,T] t329 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t329
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,T,F,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t329_ok
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,T,F,T] t330 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t330
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,T,F] t324 = true := checkShortTree_node_of h325_ok t326_ok t330_ok
private def t331 : ShortTree := PF
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,T,T] t331 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t331
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T,T] t322 = true := checkShortTree_node_of h323_ok t324_ok t331_ok
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [T] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t317 : ShortTree := SN none t318 t319
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_1708 2 T [] t317 = true := checkShortTree_node_of rfl t318_ok t319_ok
private theorem st_1708_ok : ∃ st mv, certSigmaS10Tbl.get 1708 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1708) (mv := MF 2 T (LS (SW 2464 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) t317) rfl (checkSigmaMove_freeze_of rfl rfl t317_ok)

private def sl15 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 3)) (PR 5 1) (PR 3 0)) (PR 3 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1709 sl15 = true := rfl

private def st_1710 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t332 : ShortTree := (SN none (SN (some (DF 3)) (PR 5 1) (PR 3 0)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 3)) (PR 3 0) (PR 5 1)) (PR 2 2)))
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1710 1 F [] t332 = true := rfl
private theorem st_1710_ok : ∃ st mv, certSigmaS10Tbl.get 1710 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1710) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t332) rfl (checkSigmaMove_freeze_of rfl rfl t332_ok)

private def st_1711 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t333 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 5 1) (SN (some (HD (BS 0 [(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) (PR 2 2) (PR 5 1)) PF))) PF) (PR 2 2))) (PR 3 0))
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_1711 1 F [] t333 = true := rfl
private theorem st_1711_ok : ∃ st mv, certSigmaS10Tbl.get 1711 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1711) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t333) rfl (checkSigmaMove_freeze_of rfl rfl t333_ok)

private def sl16 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 3)) (PR 5 1) (PR 3 0)) (PR 3 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1712 sl16 = true := rfl

private def st_1713 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t334 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 2) (PR 6 0)) (PR 9 1))
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1713 2 F [] t334 = true := rfl
private theorem st_1713_ok : ∃ st mv, certSigmaS10Tbl.get 1713 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1713) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6)]),(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t334) rfl (checkSigmaMove_freeze_of rfl rfl t334_ok)

private def st_1714 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t335 : ShortTree := (SN none (PL 3 0) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (HS (SW 2467 0 2 0 0 [3,0,2,1,4,5,6,7,8]))) (PL 3 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SL (HS (SW 2468 0 2 0 0 [3,0,2,1,4,5,6,7,8])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1714 1 T [] t335 = true := rfl
private theorem st_1714_ok : ∃ st mv, certSigmaS10Tbl.get 1714 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1714) (mv := MF 1 T (LS (SW 2466 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) t335) rfl (checkSigmaMove_freeze_of rfl rfl t335_ok)

private def st_1715 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t337 : ShortTree := (SN (some (DF 4)) (PR 6 1) (PR 4 0))
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [F] t337 = true := rfl
private def h339 : HereWit := (HS (SW 3633 2 0 0 0 [4,6,7,5,0,3,2,1]))
private theorem h339_ok : checkHereWit certSigmaS10Tbl st_1715 1 [T] h339 = true := rfl
private def h341 : HereWit := (DF 4)
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_1715 1 [F,T] h341 = true := rfl
private def h343 : HereWit := (DF 2)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_1715 1 [F,F,T] h343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [F,F,F,T] t344 = true := rfl
private def h346 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h346_ok : checkHereWit certSigmaS10Tbl st_1715 1 [T,F,F,T] h346 = true := rfl
private def t347 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [F,T,F,F,T] t347 = true := rfl
private def t348 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 6 1))) PF) PF)) PF)
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [T,T,F,F,T] t348 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t348
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [T,F,F,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t348_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [F,F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t349 : ShortTree := (PR 6 1)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [T,F,T] t349 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t349
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [F,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t349_ok
private def t350 : ShortTree := (PR 2 2)
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [T,T] t350 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t350
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [T] t338 = true := checkShortTree_node_of h339_ok t340_ok t350_ok
private def t336 : ShortTree := SN none t337 t338
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_1715 1 F [] t336 = true := checkShortTree_node_of rfl t337_ok t338_ok
private theorem st_1715_ok : ∃ st mv, certSigmaS10Tbl.get 1715 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1715) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t336) rfl (checkSigmaMove_freeze_of rfl rfl t336_ok)

private def st_1716 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 1)
private def t352 : ShortTree := (PR 5 1)
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [F] t352 = true := rfl
private def h354 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h354_ok : checkHereWit certSigmaS10Tbl st_1716 1 [T] h354 = true := rfl
private def h356 : HereWit := (DF 4)
private theorem h356_ok : checkHereWit certSigmaS10Tbl st_1716 1 [F,T] h356 = true := rfl
private def h358 : HereWit := (DF 2)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_1716 1 [F,F,T] h358 = true := rfl
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [F,F,F,T] t359 = true := rfl
private def h361 : HereWit := (DF 4)
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_1716 1 [T,F,F,T] h361 = true := rfl
private def t362 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [F,T,F,F,T] t362 = true := rfl
private def h364 : HereWit := (DF 4)
private theorem h364_ok : checkHereWit certSigmaS10Tbl st_1716 1 [T,T,F,F,T] h364 = true := rfl
private def t365 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 6 1))) PF) PF))
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [F,T,T,F,F,T] t365 = true := rfl
private def t366 : ShortTree := PF
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [T,T,T,F,F,T] t366 = true := rfl
private def t363 : ShortTree := SN (some h364) t365 t366
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [T,T,F,F,T] t363 = true := checkShortTree_node_of h364_ok t365_ok t366_ok
private def t360 : ShortTree := SN (some h361) t362 t363
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [T,F,F,T] t360 = true := checkShortTree_node_of h361_ok t362_ok t363_ok
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [F,F,T] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t367 : ShortTree := (PR 5 1)
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [T,F,T] t367 = true := rfl
private def t355 : ShortTree := SN (some h356) t357 t367
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [F,T] t355 = true := checkShortTree_node_of h356_ok t357_ok t367_ok
private def t368 : ShortTree := (PR 2 2)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [T,T] t368 = true := rfl
private def t353 : ShortTree := SN (some h354) t355 t368
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [T] t353 = true := checkShortTree_node_of h354_ok t355_ok t368_ok
private def t351 : ShortTree := SN none t352 t353
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1716 1 F [] t351 = true := checkShortTree_node_of rfl t352_ok t353_ok
private theorem st_1716_ok : ∃ st mv, certSigmaS10Tbl.get 1716 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1716) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t351) rfl (checkSigmaMove_freeze_of rfl rfl t351_ok)

private def st_1717 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 1)
private def lst_1717 : SState := ⟨st_1717.frags, setBit4 st_1717.lmask 1⟩
private def d369_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d369_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 9 d369_tl = true := rfl
private def d370 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d370_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 8) d370 = true := rfl
private def d369_l8 : List DesubTree := d370 :: d369_tl
private theorem d369_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 8 d369_l8 = true := checkDesubChildren_cons_of d370_ok d369_tl_ok
private def d371 : DesubTree := (DL 0)
private theorem d371_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 7) d371 = true := rfl
private def d369_l7 : List DesubTree := d371 :: d369_l8
private theorem d369_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 7 d369_l7 = true := checkDesubChildren_cons_of d371_ok d369_l8_ok
private def d372 : DesubTree := (DL 0)
private theorem d372_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 6) d372 = true := rfl
private def d369_l6 : List DesubTree := d372 :: d369_l7
private theorem d369_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 6 d369_l6 = true := checkDesubChildren_cons_of d372_ok d369_l7_ok
private def d373 : DesubTree := (DL 0)
private theorem d373_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 5) d373 = true := rfl
private def d369_l5 : List DesubTree := d373 :: d369_l6
private theorem d369_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 5 d369_l5 = true := checkDesubChildren_cons_of d373_ok d369_l6_ok
private def d374 : DesubTree := (DL 0)
private theorem d374_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 4) d374 = true := rfl
private def d369_l4 : List DesubTree := d374 :: d369_l5
private theorem d369_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 4 d369_l4 = true := checkDesubChildren_cons_of d374_ok d369_l5_ok
private def d375 : DesubTree := (DL 0)
private theorem d375_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 3) d375 = true := rfl
private def d369_l3 : List DesubTree := d375 :: d369_l4
private theorem d369_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 3 d369_l3 = true := checkDesubChildren_cons_of d375_ok d369_l4_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 2) d376 = true := rfl
private def d369_l2 : List DesubTree := d376 :: d369_l3
private theorem d369_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 2 d369_l2 = true := checkDesubChildren_cons_of d376_ok d369_l3_ok
private def d377 : DesubTree := (DL 0)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 1) d377 = true := rfl
private def d369_l1 : List DesubTree := d377 :: d369_l2
private theorem d369_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 1 d369_l1 = true := checkDesubChildren_cons_of d377_ok d369_l2_ok
private def d378 : DesubTree := (DL 0)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl lst_1717 (A0.setS 0 0) d378 = true := rfl
private def d369_l0 : List DesubTree := d378 :: d369_l1
private theorem d369_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1717 A0 0 T 0 d369_l0 = true := checkDesubChildren_cons_of d378_ok d369_l1_ok
private def d369 : DesubTree := BS 0 d369_l0
private theorem d369_ok : checkDesubTree certSigmaS10Tbl lst_1717 A0 d369 = true := checkDesubTree_branchS_of rfl d369_l0_ok
private def t379 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 1)) (PR 4 1))
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_1717 1 F [] t379 = true := rfl
private theorem st_1717_ok : ∃ st mv, certSigmaS10Tbl.get 1717 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1717) (mv := MF 1 F (LD d369) t379) rfl (checkSigmaMove_freeze_of rfl d369_ok t379_ok)

private def st_1718 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def t381 : ShortTree := (SN (some (DF 4)) (PR 6 1) (PR 4 0))
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [F] t381 = true := rfl
private def h383 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_1718 1 [T] h383 = true := rfl
private def h385 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h385_ok : checkHereWit certSigmaS10Tbl st_1718 1 [F,T] h385 = true := rfl
private def h387 : HereWit := (DF 2)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_1718 1 [F,F,T] h387 = true := rfl
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [F,F,F,T] t388 = true := rfl
private def h390 : HereWit := (DF 4)
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_1718 1 [T,F,F,T] h390 = true := rfl
private def t391 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 5)))) PF) PF))) PF)
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [F,T,F,F,T] t391 = true := rfl
private def h393 : HereWit := (DF 5)
private theorem h393_ok : checkHereWit certSigmaS10Tbl st_1718 1 [T,T,F,F,T] h393 = true := rfl
private def t394 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 6 1))) PF) PF))
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [F,T,T,F,F,T] t394 = true := rfl
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [T,T,T,F,F,T] t395 = true := rfl
private def t392 : ShortTree := SN (some h393) t394 t395
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [T,T,F,F,T] t392 = true := checkShortTree_node_of h393_ok t394_ok t395_ok
private def t389 : ShortTree := SN (some h390) t391 t392
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [T,F,F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t392_ok
private def t386 : ShortTree := SN (some h387) t388 t389
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [F,F,T] t386 = true := checkShortTree_node_of h387_ok t388_ok t389_ok
private def t396 : ShortTree := (PR 6 1)
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [T,F,T] t396 = true := rfl
private def t384 : ShortTree := SN (some h385) t386 t396
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [F,T] t384 = true := checkShortTree_node_of h385_ok t386_ok t396_ok
private def t397 : ShortTree := (PR 2 2)
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [T,T] t397 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t397
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [T] t382 = true := checkShortTree_node_of h383_ok t384_ok t397_ok
private def t380 : ShortTree := SN none t381 t382
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1718 1 F [] t380 = true := checkShortTree_node_of rfl t381_ok t382_ok
private theorem st_1718_ok : ∃ st mv, certSigmaS10Tbl.get 1718 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1718) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t380) rfl (checkSigmaMove_freeze_of rfl rfl t380_ok)

private def st_1719 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t398 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (PR 4 1))) PF) (PR 4 1))) (PR 4 1))
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_1719 1 F [] t398 = true := rfl
private theorem st_1719_ok : ∃ st mv, certSigmaS10Tbl.get 1719 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1719) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t398) rfl (checkSigmaMove_freeze_of rfl rfl t398_ok)

private def st_1720 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t400 : ShortTree := (PL 4 0)
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [F] t400 = true := rfl
private def h402 : HereWit := (DF 4)
private theorem h402_ok : checkHereWit certSigmaS10Tbl st_1720 1 [T] h402 = true := rfl
private def t403 : ShortTree := (PL 4 0)
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,F] t403 = true := rfl
private def h405 : HereWit := (DF 2)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_1720 1 [T,T] h405 = true := rfl
private def h407 : HereWit := (DF 2)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_1720 1 [T,T,F] h407 = true := rfl
private def h409 : HereWit := (DF 4)
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_1720 1 [T,T,F,F] h409 = true := rfl
private def t410 : ShortTree := PF
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,T,F,F,F] t410 = true := rfl
private def t411 : ShortTree := (SN (some (HS (SW 2470 0 2 0 0 [0,2,1,3,4,5,6,7]))) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 2)))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 5))) PF) PF)) PF) PF))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,T,F,F,T] t411 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t411
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,T,F,F] t408 = true := checkShortTree_node_of h409_ok t410_ok t411_ok
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,T,F,T] t412 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t412
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,T,F] t406 = true := checkShortTree_node_of h407_ok t408_ok t412_ok
private def t413 : ShortTree := PF
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,T,T] t413 = true := rfl
private def t404 : ShortTree := SN (some h405) t406 t413
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T,T] t404 = true := checkShortTree_node_of h405_ok t406_ok t413_ok
private def t401 : ShortTree := SN (some h402) t403 t404
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [T] t401 = true := checkShortTree_node_of h402_ok t403_ok t404_ok
private def t399 : ShortTree := SN none t400 t401
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_1720 1 T [] t399 = true := checkShortTree_node_of rfl t400_ok t401_ok
private theorem st_1720_ok : ∃ st mv, certSigmaS10Tbl.get 1720 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1720) (mv := MF 1 T (LS (SW 2469 1 0 2 0 [4,5,6,0,2,1,3,8,7,9])) t399) rfl (checkSigmaMove_freeze_of rfl rfl t399_ok)

private def st_1721 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t414 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 1)) (PR 4 1))
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_1721 1 F [] t414 = true := rfl
private theorem st_1721_ok : ∃ st mv, certSigmaS10Tbl.get 1721 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1721) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t414) rfl (checkSigmaMove_freeze_of rfl rfl t414_ok)

private def st_1722 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t415 : ShortTree := (SN none (SN (some (DF 4)) (PR 6 1) (PR 4 0)) (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (PR 4 0) (PR 6 1)) (PR 2 2)))
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_1722 1 F [] t415 = true := rfl
private theorem st_1722_ok : ∃ st mv, certSigmaS10Tbl.get 1722 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1722) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t415) rfl (checkSigmaMove_freeze_of rfl rfl t415_ok)

private def st_1723 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t417 : ShortTree := (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 5 1) (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) (PR 2 2) (PR 6 1)) PF))) PF) (PR 2 2)))
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1723 1 F [F] t417 = true := rfl
private def t418 : ShortTree := (PR 4 0)
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_1723 1 F [T] t418 = true := rfl
private def t416 : ShortTree := SN none t417 t418
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1723 1 F [] t416 = true := checkShortTree_node_of rfl t417_ok t418_ok
private theorem st_1723_ok : ∃ st mv, certSigmaS10Tbl.get 1723 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1723) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t416) rfl (checkSigmaMove_freeze_of rfl rfl t416_ok)

private def st_1724 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t419 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 1)) (PR 4 1))
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1724 1 F [] t419 = true := rfl
private theorem st_1724_ok : ∃ st mv, certSigmaS10Tbl.get 1724 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1724) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t419) rfl (checkSigmaMove_freeze_of rfl rfl t419_ok)

private def st_1725 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t420 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 1)) (PR 4 1))
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_1725 1 F [] t420 = true := rfl
private theorem st_1725_ok : ∃ st mv, certSigmaS10Tbl.get 1725 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1725) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t420) rfl (checkSigmaMove_freeze_of rfl rfl t420_ok)

private def st_1726 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t421 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2472 0 2 0 0 [0,2,1,3,4,5,6,7]))) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2473 0 2 0 0 [0,2,1,3,4,5,6,7])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1726 1 T [] t421 = true := rfl
private theorem st_1726_ok : ∃ st mv, certSigmaS10Tbl.get 1726 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1726) (mv := MF 1 T (LS (SW 2471 1 0 2 0 [4,5,6,0,2,1,3,8,7,9])) t421) rfl (checkSigmaMove_freeze_of rfl rfl t421_ok)

private def st_1727 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,3,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[T],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 3)
private def h424 : HereWit := (DF 6)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F] h424 = true := rfl
private def t425 : ShortTree := (PR 6 1)
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F] t425 = true := rfl
private def h427 : HereWit := (HD (BS 0 [(DL 4),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T,F] h427 = true := rfl
private def h429 : HereWit := (HD (BS 0 [(DL 4),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h429_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,T,F] h429 = true := rfl
private def t430 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 6)) (PR 6 1) (SN (some (HD (BS 0 [(DL 4),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 2) (PR 6 1)) PF)))
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,T,F] t430 = true := rfl
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,T,F] t431 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T,F] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t432 : ShortTree := (PR 1 2)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T,F] t432 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t432
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F] t426 = true := checkShortTree_node_of h427_ok t428_ok t432_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def h434 : HereWit := (HS (SW 3658 3 1 0 0 [6,9,8,7,5,3,2,4,0,1]))
private theorem h434_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T] h434 = true := rfl
private def h436 : HereWit := (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h436_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,T] h436 = true := rfl
private def h438 : HereWit := (DF 1)
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,F,T] h438 = true := rfl
private def t439 : ShortTree := PF
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,F,T] t439 = true := rfl
private def h441 : HereWit := (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h441_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T,F,F,T] h441 = true := rfl
private def h443 : HereWit := (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h443_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,T,F,F,T] h443 = true := rfl
private def h445 : HereWit := (DF 1)
private theorem h445_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,F,T,F,F,T] h445 = true := rfl
private def t446 : ShortTree := PF
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,F,T,F,F,T] t446 = true := rfl
private def h448 : HereWit := (DF 1)
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T,F,F,T,F,F,T] h448 = true := rfl
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T,F,F,T,F,F,T] t449 = true := rfl
private def h451 : HereWit := (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T,T,F,F,T,F,F,T] h451 = true := rfl
private def t452 : ShortTree := (SN (some (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (HS (SW 2475 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))))) PF)
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T,T,F,F,T,F,F,T] t452 = true := rfl
private def t453 : ShortTree := PF
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T,T,F,F,T,F,F,T] t453 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T,F,F,T,F,F,T] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t447 : ShortTree := SN (some h448) t449 t450
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,F,T,F,F,T] t447 = true := checkShortTree_node_of h448_ok t449_ok t450_ok
private def t444 : ShortTree := SN (some h445) t446 t447
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,T,F,F,T] t444 = true := checkShortTree_node_of h445_ok t446_ok t447_ok
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,T,F,F,T] t454 = true := rfl
private def t442 : ShortTree := SN (some h443) t444 t454
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T,F,F,T] t442 = true := checkShortTree_node_of h443_ok t444_ok t454_ok
private def h456 : HereWit := (HS (SW 2476 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T,T,F,F,T] h456 = true := rfl
private def h458 : HereWit := (DF 1)
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,T,T,F,F,T] h458 = true := rfl
private def t459 : ShortTree := (PR 1 2)
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,T,T,F,F,T] t459 = true := rfl
private def h461 : HereWit := (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T,F,T,T,F,F,T] h461 = true := rfl
private def h463 : HereWit := (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,T,F,T,T,F,F,T] h463 = true := rfl
private def h465 : HereWit := (DF 1)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_1727 2 [F,F,T,F,T,T,F,F,T] h465 = true := rfl
private def t466 : ShortTree := PF
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,F,T,F,T,T,F,F,T] t466 = true := rfl
private def h468 : HereWit := (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h468_ok : checkHereWit certSigmaS10Tbl st_1727 2 [T,F,F,T,F,T,T,F,F,T] h468 = true := rfl
private def t469 : ShortTree := (SN (some (HD (BS 0 [(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 5),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SL (DF 1)) PF)
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T,F,F,T,F,T,T,F,F,T] t469 = true := rfl
private def t470 : ShortTree := (PR 6 1)
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T,F,F,T,F,T,T,F,F,T] t470 = true := rfl
private def t467 : ShortTree := SN (some h468) t469 t470
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,F,T,F,T,T,F,F,T] t467 = true := checkShortTree_node_of h468_ok t469_ok t470_ok
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,T,F,T,T,F,F,T] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t471 : ShortTree := PF
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,T,F,T,T,F,F,T] t471 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t471
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T,F,T,T,F,F,T] t462 = true := checkShortTree_node_of h463_ok t464_ok t471_ok
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T,F,T,T,F,F,T] t472 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t472
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,T,T,F,F,T] t460 = true := checkShortTree_node_of h461_ok t462_ok t472_ok
private def t457 : ShortTree := SN (some h458) t459 t460
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T,T,F,F,T] t457 = true := checkShortTree_node_of h458_ok t459_ok t460_ok
private def t473 : ShortTree := PF
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T,T,F,F,T] t473 = true := rfl
private def t455 : ShortTree := SN (some h456) t457 t473
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T,F,F,T] t455 = true := checkShortTree_node_of h456_ok t457_ok t473_ok
private def t440 : ShortTree := SN (some h441) t442 t455
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,F,T] t440 = true := checkShortTree_node_of h441_ok t442_ok t455_ok
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,F,T] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t474 : ShortTree := (PR 6 1)
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,F,T] t474 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t474
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [F,T] t435 = true := checkShortTree_node_of h436_ok t437_ok t474_ok
private def t475 : ShortTree := (PR 1 2)
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T,T] t475 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t475
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [T] t433 = true := checkShortTree_node_of h434_ok t435_ok t475_ok
private def t422 : ShortTree := SN none t423 t433
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_1727 2 F [] t422 = true := checkShortTree_node_of rfl t423_ok t433_ok
private theorem st_1727_ok : ∃ st mv, certSigmaS10Tbl.get 1727 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1727) (mv := MF 2 F (LS (SW 2474 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) t422) rfl (checkSigmaMove_freeze_of rfl rfl t422_ok)

private def st_1728 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t477 : ShortTree := (SN (some (DF 4)) (PR 5 1) (PR 4 1))
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [F] t477 = true := rfl
private def h479 : HereWit := (HS (SW 3672 2 0 0 0 [4,5,7,8,6,3,0,2,1]))
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_1728 1 [T] h479 = true := rfl
private def h481 : HereWit := (DF 4)
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_1728 1 [F,T] h481 = true := rfl
private def h483 : HereWit := (DF 2)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_1728 1 [F,F,T] h483 = true := rfl
private def t484 : ShortTree := PF
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [F,F,F,T] t484 = true := rfl
private def h486 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_1728 1 [T,F,F,T] h486 = true := rfl
private def t487 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [F,T,F,F,T] t487 = true := rfl
private def t488 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 5 1))) PF) PF)) PF)
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [T,T,F,F,T] t488 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t488
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [T,F,F,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t488_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [F,F,T] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t489 : ShortTree := (PR 5 1)
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [T,F,T] t489 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t489
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [F,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t489_ok
private def t490 : ShortTree := (PR 2 2)
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [T,T] t490 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t490
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [T] t478 = true := checkShortTree_node_of h479_ok t480_ok t490_ok
private def t476 : ShortTree := SN none t477 t478
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_1728 1 F [] t476 = true := checkShortTree_node_of rfl t477_ok t478_ok
private theorem st_1728_ok : ∃ st mv, certSigmaS10Tbl.get 1728 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1728) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t476) rfl (checkSigmaMove_freeze_of rfl rfl t476_ok)

private def st_1729 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 1)
private def t492 : ShortTree := (PR 9 1)
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [F] t492 = true := rfl
private def h494 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h494_ok : checkHereWit certSigmaS10Tbl st_1729 2 [T] h494 = true := rfl
private def h496 : HereWit := (DF 6)
private theorem h496_ok : checkHereWit certSigmaS10Tbl st_1729 2 [F,T] h496 = true := rfl
private def h498 : HereWit := (DF 5)
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_1729 2 [F,F,T] h498 = true := rfl
private def t499 : ShortTree := PF
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [F,F,F,T] t499 = true := rfl
private def h501 : HereWit := (DF 6)
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_1729 2 [T,F,F,T] h501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SL (DF 6)))) PF) PF))) PF)
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [F,T,F,F,T] t502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (PR 6 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) (PR 5 2))) PF) PF)) PF)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [T,T,F,F,T] t503 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [T,F,F,T] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t497 : ShortTree := SN (some h498) t499 t500
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [F,F,T] t497 = true := checkShortTree_node_of h498_ok t499_ok t500_ok
private def t504 : ShortTree := (PR 5 2)
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [T,F,T] t504 = true := rfl
private def t495 : ShortTree := SN (some h496) t497 t504
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [F,T] t495 = true := checkShortTree_node_of h496_ok t497_ok t504_ok
private def t505 : ShortTree := (PR 6 0)
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [T,T] t505 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t505
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [T] t493 = true := checkShortTree_node_of h494_ok t495_ok t505_ok
private def t491 : ShortTree := SN none t492 t493
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1729 2 F [] t491 = true := checkShortTree_node_of rfl t492_ok t493_ok
private theorem st_1729_ok : ∃ st mv, certSigmaS10Tbl.get 1729 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1729) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1)]),(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t491) rfl (checkSigmaMove_freeze_of rfl rfl t491_ok)

private def st_1730 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 1)
private def lst_1730 : SState := ⟨st_1730.frags, setBit4 st_1730.lmask 1⟩
private def d506_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d506_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 9 d506_tl = true := rfl
private def d507 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d507_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 8) d507 = true := rfl
private def d506_l8 : List DesubTree := d507 :: d506_tl
private theorem d506_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 8 d506_l8 = true := checkDesubChildren_cons_of d507_ok d506_tl_ok
private def d508 : DesubTree := (DL 0)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 7) d508 = true := rfl
private def d506_l7 : List DesubTree := d508 :: d506_l8
private theorem d506_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 7 d506_l7 = true := checkDesubChildren_cons_of d508_ok d506_l8_ok
private def d509 : DesubTree := (DL 0)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 6) d509 = true := rfl
private def d506_l6 : List DesubTree := d509 :: d506_l7
private theorem d506_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 6 d506_l6 = true := checkDesubChildren_cons_of d509_ok d506_l7_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 5) d510 = true := rfl
private def d506_l5 : List DesubTree := d510 :: d506_l6
private theorem d506_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 5 d506_l5 = true := checkDesubChildren_cons_of d510_ok d506_l6_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 4) d511 = true := rfl
private def d506_l4 : List DesubTree := d511 :: d506_l5
private theorem d506_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 4 d506_l4 = true := checkDesubChildren_cons_of d511_ok d506_l5_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 3) d512 = true := rfl
private def d506_l3 : List DesubTree := d512 :: d506_l4
private theorem d506_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 3 d506_l3 = true := checkDesubChildren_cons_of d512_ok d506_l4_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 2) d513 = true := rfl
private def d506_l2 : List DesubTree := d513 :: d506_l3
private theorem d506_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 2 d506_l2 = true := checkDesubChildren_cons_of d513_ok d506_l3_ok
private def d514 : DesubTree := (DL 0)
private theorem d514_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 1) d514 = true := rfl
private def d506_l1 : List DesubTree := d514 :: d506_l2
private theorem d506_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 1 d506_l1 = true := checkDesubChildren_cons_of d514_ok d506_l2_ok
private def d515 : DesubTree := (DL 0)
private theorem d515_ok : checkDesubTree certSigmaS10Tbl lst_1730 (A0.setS 0 0) d515 = true := rfl
private def d506_l0 : List DesubTree := d515 :: d506_l1
private theorem d506_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1730 A0 0 T 0 d506_l0 = true := checkDesubChildren_cons_of d515_ok d506_l1_ok
private def d506 : DesubTree := BS 0 d506_l0
private theorem d506_ok : checkDesubTree certSigmaS10Tbl lst_1730 A0 d506 = true := checkDesubTree_branchS_of rfl d506_l0_ok
private def t516 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 5 1)) (PR 5 1))
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_1730 1 F [] t516 = true := rfl
private theorem st_1730_ok : ∃ st mv, certSigmaS10Tbl.get 1730 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1730) (mv := MF 1 F (LD d506) t516) rfl (checkSigmaMove_freeze_of rfl d506_ok t516_ok)

private def st_1731 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def lst_1731 : SState := ⟨st_1731.frags, setBit4 st_1731.lmask 1⟩
private def d517_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1731 A0 0 T 2 d517_tl = true := rfl
private def d518 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d518_ok : checkDesubTree certSigmaS10Tbl lst_1731 (A0.setS 0 1) d518 = true := rfl
private def d517_l1 : List DesubTree := d518 :: d517_tl
private theorem d517_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1731 A0 0 T 1 d517_l1 = true := checkDesubChildren_cons_of d518_ok d517_tl_ok
private def d519 : DesubTree := (DL 0)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl lst_1731 (A0.setS 0 0) d519 = true := rfl
private def d517_l0 : List DesubTree := d519 :: d517_l1
private theorem d517_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1731 A0 0 T 0 d517_l0 = true := checkDesubChildren_cons_of d519_ok d517_l1_ok
private def d517 : DesubTree := BS 0 d517_l0
private theorem d517_ok : checkDesubTree certSigmaS10Tbl lst_1731 A0 d517 = true := checkDesubTree_branchS_of rfl d517_l0_ok
private def t521 : ShortTree := (SN (some (DF 4)) (PR 5 1) (PR 4 1))
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [F] t521 = true := rfl
private def h523 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_1731 1 [T] h523 = true := rfl
private def h525 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h525_ok : checkHereWit certSigmaS10Tbl st_1731 1 [F,T] h525 = true := rfl
private def h527 : HereWit := (DF 2)
private theorem h527_ok : checkHereWit certSigmaS10Tbl st_1731 1 [F,F,T] h527 = true := rfl
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [F,F,F,T] t528 = true := rfl
private def h530 : HereWit := (DF 4)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_1731 1 [T,F,F,T] h530 = true := rfl
private def t531 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [F,T,F,F,T] t531 = true := rfl
private def t532 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 5 1))) PF) PF)) PF)
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [T,T,F,F,T] t532 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [T,F,F,T] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [F,F,T] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t533 : ShortTree := (PR 5 1)
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [T,F,T] t533 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t533
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [F,T] t524 = true := checkShortTree_node_of h525_ok t526_ok t533_ok
private def t534 : ShortTree := (PR 2 2)
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [T,T] t534 = true := rfl
private def t522 : ShortTree := SN (some h523) t524 t534
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [T] t522 = true := checkShortTree_node_of h523_ok t524_ok t534_ok
private def t520 : ShortTree := SN none t521 t522
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_1731 1 F [] t520 = true := checkShortTree_node_of rfl t521_ok t522_ok
private theorem st_1731_ok : ∃ st mv, certSigmaS10Tbl.get 1731 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1731) (mv := MF 1 F (LD d517) t520) rfl (checkSigmaMove_freeze_of rfl d517_ok t520_ok)

private def st_1732 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t535 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (PR 5 1))) PF) (PR 5 1))) (PR 5 1))
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_1732 1 F [] t535 = true := rfl
private theorem st_1732_ok : ∃ st mv, certSigmaS10Tbl.get 1732 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1732) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t535) rfl (checkSigmaMove_freeze_of rfl rfl t535_ok)

private def st_1733 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t537 : ShortTree := (PL 6 0)
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [F] t537 = true := rfl
private def h539 : HereWit := (DF 6)
private theorem h539_ok : checkHereWit certSigmaS10Tbl st_1733 2 [T] h539 = true := rfl
private def t540 : ShortTree := (PL 6 0)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,F] t540 = true := rfl
private def h542 : HereWit := (DF 6)
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_1733 2 [T,T] h542 = true := rfl
private def h544 : HereWit := (DF 6)
private theorem h544_ok : checkHereWit certSigmaS10Tbl st_1733 2 [T,T,F] h544 = true := rfl
private def h546 : HereWit := (DF 5)
private theorem h546_ok : checkHereWit certSigmaS10Tbl st_1733 2 [T,T,F,F] h546 = true := rfl
private def t547 : ShortTree := PF
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,T,F,F,F] t547 = true := rfl
private def t548 : ShortTree := (SN (some (HS (SW 2478 0 1 0 0 [6,0,1,2,7,3,5,4]))) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,T,F,F,T] t548 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t548
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,T,F,F] t545 = true := checkShortTree_node_of h546_ok t547_ok t548_ok
private def t549 : ShortTree := PF
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,T,F,T] t549 = true := rfl
private def t543 : ShortTree := SN (some h544) t545 t549
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,T,F] t543 = true := checkShortTree_node_of h544_ok t545_ok t549_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,T,T] t550 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t550
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T,T] t541 = true := checkShortTree_node_of h542_ok t543_ok t550_ok
private def t538 : ShortTree := SN (some h539) t540 t541
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [T] t538 = true := checkShortTree_node_of h539_ok t540_ok t541_ok
private def t536 : ShortTree := SN none t537 t538
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_1733 2 T [] t536 = true := checkShortTree_node_of rfl t537_ok t538_ok
private theorem st_1733_ok : ∃ st mv, certSigmaS10Tbl.get 1733 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1733) (mv := MF 2 T (LS (SW 2477 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t536) rfl (checkSigmaMove_freeze_of rfl rfl t536_ok)

private def st_1734 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t551 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 5 1)) (PR 5 1))
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_1734 1 F [] t551 = true := rfl
private theorem st_1734_ok : ∃ st mv, certSigmaS10Tbl.get 1734 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1734) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t551) rfl (checkSigmaMove_freeze_of rfl rfl t551_ok)

private def st_1735 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t552 : ShortTree := (SN none (SN (some (DF 4)) (PR 5 1) (PR 4 1)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 4)) (PR 4 1) (PR 5 1)) (PR 2 2)))
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_1735 1 F [] t552 = true := rfl
private theorem st_1735_ok : ∃ st mv, certSigmaS10Tbl.get 1735 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1735) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t552) rfl (checkSigmaMove_freeze_of rfl rfl t552_ok)

private def st_1736 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t553 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HD (BS 0 [(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) (PR 2 2) (PR 5 1)) PF))) PF) (PR 2 2))) (PR 4 1))
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_1736 1 F [] t553 = true := rfl
private theorem st_1736_ok : ∃ st mv, certSigmaS10Tbl.get 1736 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1736) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t553) rfl (checkSigmaMove_freeze_of rfl rfl t553_ok)

private def st_1737 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t554 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 5 1)) (PR 5 1))
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_1737 1 F [] t554 = true := rfl
private theorem st_1737_ok : ∃ st mv, certSigmaS10Tbl.get 1737 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1737) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t554) rfl (checkSigmaMove_freeze_of rfl rfl t554_ok)

private def st_1738 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t555 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 5 1)) (PR 5 1))
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_1738 1 F [] t555 = true := rfl
private theorem st_1738_ok : ∃ st mv, certSigmaS10Tbl.get 1738 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1738) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t555) rfl (checkSigmaMove_freeze_of rfl rfl t555_ok)

private def st_1739 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t556 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HS (SW 2480 0 1 0 0 [6,0,1,2,7,3,5,4]))) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HS (SW 2481 0 1 0 0 [6,0,1,2,7,3,5,4])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_1739 2 T [] t556 = true := rfl
private theorem st_1739_ok : ∃ st mv, certSigmaS10Tbl.get 1739 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1739) (mv := MF 2 T (LS (SW 2479 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t556) rfl (checkSigmaMove_freeze_of rfl rfl t556_ok)

private def st_1740 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,3,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[T],[F]] [F] [])] 3)
private def h559 : HereWit := (DF 7)
private theorem h559_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F] h559 = true := rfl
private def t560 : ShortTree := (PR 7 1)
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F] t560 = true := rfl
private def h562 : HereWit := (HD (BS 0 [(DL 5),(DL 5),(DL 0),(DL 0),(DL 5),(DL 0),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h562_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T,F] h562 = true := rfl
private def h564 : HereWit := (HD (BS 0 [(DL 5),(DL 5),(DL 0),(DL 0),(DL 5),(DL 0),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h564_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,T,F] h564 = true := rfl
private def h566 : HereWit := (DF 1)
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,F,T,F] h566 = true := rfl
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,F,T,F] t567 = true := rfl
private def t568 : ShortTree := (SN (some (DF 7)) (PR 7 1) (SN (some (HD (BS 0 [(DL 5),(DL 5),(DL 0),(DL 0),(DL 5),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DL 6),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 5),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 2) (PR 7 1)) PF))
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,F,T,F] t568 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,T,F] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t569 : ShortTree := PF
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,T,F] t569 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t569
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T,F] t563 = true := checkShortTree_node_of h564_ok t565_ok t569_ok
private def t570 : ShortTree := (PR 1 2)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T,F] t570 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t570
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F] t561 = true := checkShortTree_node_of h562_ok t563_ok t570_ok
private def t558 : ShortTree := SN (some h559) t560 t561
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F] t558 = true := checkShortTree_node_of h559_ok t560_ok t561_ok
private def h572 : HereWit := (HS (SW 3660 3 0 1 0 [7,8,9,5,2,1,0,6,4,3]))
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T] h572 = true := rfl
private def h574 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,T] h574 = true := rfl
private def h576 : HereWit := (DF 1)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,F,T] h576 = true := rfl
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,F,T] t577 = true := rfl
private def h579 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T,F,F,T] h579 = true := rfl
private def h581 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,T,F,F,T] h581 = true := rfl
private def h583 : HereWit := (DF 1)
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,F,T,F,F,T] h583 = true := rfl
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,F,T,F,F,T] t584 = true := rfl
private def h586 : HereWit := (DF 1)
private theorem h586_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T,F,F,T,F,F,T] h586 = true := rfl
private def t587 : ShortTree := PF
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T,F,F,T,F,F,T] t587 = true := rfl
private def h589 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h589_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T,T,F,F,T,F,F,T] h589 = true := rfl
private def h591 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h591_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,T,T,F,F,T,F,F,T] h591 = true := rfl
private def t592 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (HS (SW 2483 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])))))
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,T,T,F,F,T,F,F,T] t592 = true := rfl
private def t593 : ShortTree := PF
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,T,T,F,F,T,F,F,T] t593 = true := rfl
private def t590 : ShortTree := SN (some h591) t592 t593
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T,T,F,F,T,F,F,T] t590 = true := checkShortTree_node_of h591_ok t592_ok t593_ok
private def t594 : ShortTree := PF
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T,T,F,F,T,F,F,T] t594 = true := rfl
private def t588 : ShortTree := SN (some h589) t590 t594
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T,F,F,T,F,F,T] t588 = true := checkShortTree_node_of h589_ok t590_ok t594_ok
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,F,T,F,F,T] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,T,F,F,T] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t595 : ShortTree := PF
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,T,F,F,T] t595 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t595
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T,F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t595_ok
private def h597 : HereWit := (HS (SW 2484 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))
private theorem h597_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T,T,F,F,T] h597 = true := rfl
private def h599 : HereWit := (DF 1)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,T,T,F,F,T] h599 = true := rfl
private def t600 : ShortTree := (PR 1 2)
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,T,T,F,F,T] t600 = true := rfl
private def h602 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h602_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T,F,T,T,F,F,T] h602 = true := rfl
private def h604 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h604_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,T,F,T,T,F,F,T] h604 = true := rfl
private def h606 : HereWit := (DF 1)
private theorem h606_ok : checkHereWit certSigmaS10Tbl st_1740 2 [F,F,T,F,T,T,F,F,T] h606 = true := rfl
private def t607 : ShortTree := PF
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,F,T,F,T,T,F,F,T] t607 = true := rfl
private def h609 : HereWit := (HD (BS 0 [(DL 5),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_1740 2 [T,F,F,T,F,T,T,F,F,T] h609 = true := rfl
private def t610 : ShortTree := (SN (some (HD (BS 0 [(DL 5),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 5),(DL 0),(DL 0),(DL 0)]))) (SL (DF 1)) PF)
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T,F,F,T,F,T,T,F,F,T] t610 = true := rfl
private def t611 : ShortTree := (PR 7 1)
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T,F,F,T,F,T,T,F,F,T] t611 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t611
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,F,T,F,T,T,F,F,T] t608 = true := checkShortTree_node_of h609_ok t610_ok t611_ok
private def t605 : ShortTree := SN (some h606) t607 t608
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,T,F,T,T,F,F,T] t605 = true := checkShortTree_node_of h606_ok t607_ok t608_ok
private def t612 : ShortTree := PF
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,T,F,T,T,F,F,T] t612 = true := rfl
private def t603 : ShortTree := SN (some h604) t605 t612
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T,F,T,T,F,F,T] t603 = true := checkShortTree_node_of h604_ok t605_ok t612_ok
private def t613 : ShortTree := PF
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T,F,T,T,F,F,T] t613 = true := rfl
private def t601 : ShortTree := SN (some h602) t603 t613
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,T,T,F,F,T] t601 = true := checkShortTree_node_of h602_ok t603_ok t613_ok
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T,T,F,F,T] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t614 : ShortTree := PF
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T,T,F,F,T] t614 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t614
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T,F,F,T] t596 = true := checkShortTree_node_of h597_ok t598_ok t614_ok
private def t578 : ShortTree := SN (some h579) t580 t596
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,F,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t596_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,F,T] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t615 : ShortTree := (PR 7 1)
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,F,T] t615 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t615
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [F,T] t573 = true := checkShortTree_node_of h574_ok t575_ok t615_ok
private def t616 : ShortTree := (PR 1 2)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T,T] t616 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t616
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [T] t571 = true := checkShortTree_node_of h572_ok t573_ok t616_ok
private def t557 : ShortTree := SN none t558 t571
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_1740 2 F [] t557 = true := checkShortTree_node_of rfl t558_ok t571_ok
private theorem st_1740_ok : ∃ st mv, certSigmaS10Tbl.get 1740 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1740) (mv := MF 2 F (LS (SW 2482 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) t557) rfl (checkSigmaMove_freeze_of rfl rfl t557_ok)

private def st_1741 : SState := (SS [(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def lst_1741 : SState := ⟨st_1741.frags, setBit4 st_1741.lmask 1⟩
private def d617_tl : List DesubTree := [(DL 3),(BP 0 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d617_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 9 d617_tl = true := rfl
private def d618 : DesubTree := (BP 0 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d618_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 8) d618 = true := rfl
private def d617_l8 : List DesubTree := d618 :: d617_tl
private theorem d617_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 8 d617_l8 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (DL 3)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 7) d619 = true := rfl
private def d617_l7 : List DesubTree := d619 :: d617_l8
private theorem d617_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 7 d617_l7 = true := checkDesubChildren_cons_of d619_ok d617_l8_ok
private def d620 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0)])
private theorem d620_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 6) d620 = true := rfl
private def d617_l6 : List DesubTree := d620 :: d617_l7
private theorem d617_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 6 d617_l6 = true := checkDesubChildren_cons_of d620_ok d617_l7_ok
private def d621 : DesubTree := (DL 3)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 5) d621 = true := rfl
private def d617_l5 : List DesubTree := d621 :: d617_l6
private theorem d617_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 5 d617_l5 = true := checkDesubChildren_cons_of d621_ok d617_l6_ok
private def d622 : DesubTree := (DL 3)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 4) d622 = true := rfl
private def d617_l4 : List DesubTree := d622 :: d617_l5
private theorem d617_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 4 d617_l4 = true := checkDesubChildren_cons_of d622_ok d617_l5_ok
private def d623 : DesubTree := (DL 3)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 3) d623 = true := rfl
private def d617_l3 : List DesubTree := d623 :: d617_l4
private theorem d617_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 3 d617_l3 = true := checkDesubChildren_cons_of d623_ok d617_l4_ok
private def d624 : DesubTree := (DL 3)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 2) d624 = true := rfl
private def d617_l2 : List DesubTree := d624 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 2 d617_l2 = true := checkDesubChildren_cons_of d624_ok d617_l3_ok
private def d625 : DesubTree := (DL 3)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 1) d625 = true := rfl
private def d617_l1 : List DesubTree := d625 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 1 d617_l1 = true := checkDesubChildren_cons_of d625_ok d617_l2_ok
private def d626 : DesubTree := (DL 3)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl lst_1741 (A0.setS 1 0) d626 = true := rfl
private def d617_l0 : List DesubTree := d626 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1741 A0 1 T 0 d617_l0 = true := checkDesubChildren_cons_of d626_ok d617_l1_ok
private def d617 : DesubTree := BS 1 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS10Tbl lst_1741 A0 d617 = true := checkDesubTree_branchS_of rfl d617_l0_ok
private def t628 : ShortTree := (SN (some (DF 3)) (PR 6 1) (PR 3 0))
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [F] t628 = true := rfl
private def h630 : HereWit := (HS (SW 3663 2 0 0 0 [4,5,7,6,3,2,1,0]))
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_1741 1 [T] h630 = true := rfl
private def h632 : HereWit := (DF 3)
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_1741 1 [F,T] h632 = true := rfl
private def h634 : HereWit := (DF 1)
private theorem h634_ok : checkHereWit certSigmaS10Tbl st_1741 1 [F,F,T] h634 = true := rfl
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [F,F,F,T] t635 = true := rfl
private def h637 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_1741 1 [T,F,F,T] h637 = true := rfl
private def t638 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [F,T,F,F,T] t638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) (PR 1 2) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SL (DF 1)) PF) (PR 6 1))) PF) PF)) PF)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [T,T,F,F,T] t639 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [T,F,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [F,F,T] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t640 : ShortTree := (PR 6 1)
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [T,F,T] t640 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t640
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [F,T] t631 = true := checkShortTree_node_of h632_ok t633_ok t640_ok
private def t641 : ShortTree := (PR 1 2)
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [T,T] t641 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t641
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [T] t629 = true := checkShortTree_node_of h630_ok t631_ok t641_ok
private def t627 : ShortTree := SN none t628 t629
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_1741 1 F [] t627 = true := checkShortTree_node_of rfl t628_ok t629_ok
private theorem st_1741_ok : ∃ st mv, certSigmaS10Tbl.get 1741 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1741) (mv := MF 1 F (LD d617) t627) rfl (checkSigmaMove_freeze_of rfl d617_ok t627_ok)

private def st_1742 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 1)
private def lst_1742 : SState := ⟨st_1742.frags, setBit4 st_1742.lmask 1⟩
private def d642_tl : List DesubTree := [(DL 3),(BP 0 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d642_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 9 d642_tl = true := rfl
private def d643 : DesubTree := (BP 0 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d643_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 8) d643 = true := rfl
private def d642_l8 : List DesubTree := d643 :: d642_tl
private theorem d642_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 8 d642_l8 = true := checkDesubChildren_cons_of d643_ok d642_tl_ok
private def d644 : DesubTree := (DL 3)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 7) d644 = true := rfl
private def d642_l7 : List DesubTree := d644 :: d642_l8
private theorem d642_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 7 d642_l7 = true := checkDesubChildren_cons_of d644_ok d642_l8_ok
private def d645 : DesubTree := (DL 3)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 6) d645 = true := rfl
private def d642_l6 : List DesubTree := d645 :: d642_l7
private theorem d642_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 6 d642_l6 = true := checkDesubChildren_cons_of d645_ok d642_l7_ok
private def d646 : DesubTree := (DL 3)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 5) d646 = true := rfl
private def d642_l5 : List DesubTree := d646 :: d642_l6
private theorem d642_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 5 d642_l5 = true := checkDesubChildren_cons_of d646_ok d642_l6_ok
private def d647 : DesubTree := (DL 3)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 4) d647 = true := rfl
private def d642_l4 : List DesubTree := d647 :: d642_l5
private theorem d642_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 4 d642_l4 = true := checkDesubChildren_cons_of d647_ok d642_l5_ok
private def d648 : DesubTree := (DL 3)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 3) d648 = true := rfl
private def d642_l3 : List DesubTree := d648 :: d642_l4
private theorem d642_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 3 d642_l3 = true := checkDesubChildren_cons_of d648_ok d642_l4_ok
private def d649 : DesubTree := (DL 3)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 2) d649 = true := rfl
private def d642_l2 : List DesubTree := d649 :: d642_l3
private theorem d642_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 2 d642_l2 = true := checkDesubChildren_cons_of d649_ok d642_l3_ok
private def d650 : DesubTree := (DL 3)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 1) d650 = true := rfl
private def d642_l1 : List DesubTree := d650 :: d642_l2
private theorem d642_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 1 d642_l1 = true := checkDesubChildren_cons_of d650_ok d642_l2_ok
private def d651 : DesubTree := (DL 3)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl lst_1742 (A0.setS 1 0) d651 = true := rfl
private def d642_l0 : List DesubTree := d651 :: d642_l1
private theorem d642_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1742 A0 1 T 0 d642_l0 = true := checkDesubChildren_cons_of d651_ok d642_l1_ok
private def d642 : DesubTree := BS 1 d642_l0
private theorem d642_ok : checkDesubTree certSigmaS10Tbl lst_1742 A0 d642 = true := checkDesubTree_branchS_of rfl d642_l0_ok
private def t653 : ShortTree := (PR 5 1)
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [F] t653 = true := rfl
private def h655 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h655_ok : checkHereWit certSigmaS10Tbl st_1742 1 [T] h655 = true := rfl
private def h657 : HereWit := (DF 3)
private theorem h657_ok : checkHereWit certSigmaS10Tbl st_1742 1 [F,T] h657 = true := rfl
private def h659 : HereWit := (DF 1)
private theorem h659_ok : checkHereWit certSigmaS10Tbl st_1742 1 [F,F,T] h659 = true := rfl
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [F,F,F,T] t660 = true := rfl
private def h662 : HereWit := (DF 3)
private theorem h662_ok : checkHereWit certSigmaS10Tbl st_1742 1 [T,F,F,T] h662 = true := rfl
private def t663 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [F,T,F,F,T] t663 = true := rfl
private def h665 : HereWit := (DF 3)
private theorem h665_ok : checkHereWit certSigmaS10Tbl st_1742 1 [T,T,F,F,T] h665 = true := rfl
private def t666 : ShortTree := (SN (some (DF 1)) (PR 1 2) (SN (some (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 1)) PF) (PR 6 1))) PF) PF))
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [F,T,T,F,F,T] t666 = true := rfl
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [T,T,T,F,F,T] t667 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t667
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [T,T,F,F,T] t664 = true := checkShortTree_node_of h665_ok t666_ok t667_ok
private def t661 : ShortTree := SN (some h662) t663 t664
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [T,F,F,T] t661 = true := checkShortTree_node_of h662_ok t663_ok t664_ok
private def t658 : ShortTree := SN (some h659) t660 t661
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [F,F,T] t658 = true := checkShortTree_node_of h659_ok t660_ok t661_ok
private def t668 : ShortTree := (PR 5 1)
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [T,F,T] t668 = true := rfl
private def t656 : ShortTree := SN (some h657) t658 t668
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [F,T] t656 = true := checkShortTree_node_of h657_ok t658_ok t668_ok
private def t669 : ShortTree := (PR 1 2)
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [T,T] t669 = true := rfl
private def t654 : ShortTree := SN (some h655) t656 t669
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [T] t654 = true := checkShortTree_node_of h655_ok t656_ok t669_ok
private def t652 : ShortTree := SN none t653 t654
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_1742 1 F [] t652 = true := checkShortTree_node_of rfl t653_ok t654_ok
private theorem st_1742_ok : ∃ st mv, certSigmaS10Tbl.get 1742 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1742) (mv := MF 1 F (LD d642) t652) rfl (checkSigmaMove_freeze_of rfl d642_ok t652_ok)

private def st_1743 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 1)
private def lst_1743 : SState := ⟨st_1743.frags, setBit4 st_1743.lmask 1⟩
private def d670_tl : List DesubTree := [(DL 3),(BP 0 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DR 3),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d670_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 9 d670_tl = true := rfl
private def d671 : DesubTree := (BP 0 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DR 3),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d671_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 8) d671 = true := rfl
private def d670_l8 : List DesubTree := d671 :: d670_tl
private theorem d670_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 8 d670_l8 = true := checkDesubChildren_cons_of d671_ok d670_tl_ok
private def d672 : DesubTree := (DL 3)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 7) d672 = true := rfl
private def d670_l7 : List DesubTree := d672 :: d670_l8
private theorem d670_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 7 d670_l7 = true := checkDesubChildren_cons_of d672_ok d670_l8_ok
private def d673 : DesubTree := (DL 3)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 6) d673 = true := rfl
private def d670_l6 : List DesubTree := d673 :: d670_l7
private theorem d670_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 6 d670_l6 = true := checkDesubChildren_cons_of d673_ok d670_l7_ok
private def d674 : DesubTree := (DL 3)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 5) d674 = true := rfl
private def d670_l5 : List DesubTree := d674 :: d670_l6
private theorem d670_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 5 d670_l5 = true := checkDesubChildren_cons_of d674_ok d670_l6_ok
private def d675 : DesubTree := (DL 3)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 4) d675 = true := rfl
private def d670_l4 : List DesubTree := d675 :: d670_l5
private theorem d670_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 4 d670_l4 = true := checkDesubChildren_cons_of d675_ok d670_l5_ok
private def d676 : DesubTree := (DL 3)
private theorem d676_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 3) d676 = true := rfl
private def d670_l3 : List DesubTree := d676 :: d670_l4
private theorem d670_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 3 d670_l3 = true := checkDesubChildren_cons_of d676_ok d670_l4_ok
private def d677 : DesubTree := (DL 3)
private theorem d677_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 2) d677 = true := rfl
private def d670_l2 : List DesubTree := d677 :: d670_l3
private theorem d670_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 2 d670_l2 = true := checkDesubChildren_cons_of d677_ok d670_l3_ok
private def d678 : DesubTree := (DL 3)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 1) d678 = true := rfl
private def d670_l1 : List DesubTree := d678 :: d670_l2
private theorem d670_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 1 d670_l1 = true := checkDesubChildren_cons_of d678_ok d670_l2_ok
private def d679 : DesubTree := (DL 3)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl lst_1743 (A0.setS 1 0) d679 = true := rfl
private def d670_l0 : List DesubTree := d679 :: d670_l1
private theorem d670_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1743 A0 1 T 0 d670_l0 = true := checkDesubChildren_cons_of d679_ok d670_l1_ok
private def d670 : DesubTree := BS 1 d670_l0
private theorem d670_ok : checkDesubTree certSigmaS10Tbl lst_1743 A0 d670 = true := checkDesubTree_branchS_of rfl d670_l0_ok
private def t680 : ShortTree := (SN none (SN (some (DF 3)) (PR 6 1) (PR 5 1)) (PR 3 0))
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1743 1 F [] t680 = true := rfl
private theorem st_1743_ok : ∃ st mv, certSigmaS10Tbl.get 1743 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1743) (mv := MF 1 F (LD d670) t680) rfl (checkSigmaMove_freeze_of rfl d670_ok t680_ok)

private def st_1744 : SState := (SS [(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def lst_1744 : SState := ⟨st_1744.frags, setBit4 st_1744.lmask 1⟩
private def d681_tl : List DesubTree := [(DL 3),(DL 3),(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DG 5 0),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1744 A0 1 T 6 d681_tl = true := rfl
private def d682 : DesubTree := (BP 0 [(BP 1 [(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d682_ok : checkDesubTree certSigmaS10Tbl lst_1744 (A0.setS 1 5) d682 = true := rfl
private def d681_l5 : List DesubTree := d682 :: d681_tl
private theorem d681_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1744 A0 1 T 5 d681_l5 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d683 : DesubTree := (DL 3)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl lst_1744 (A0.setS 1 4) d683 = true := rfl
private def d681_l4 : List DesubTree := d683 :: d681_l5
private theorem d681_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1744 A0 1 T 4 d681_l4 = true := checkDesubChildren_cons_of d683_ok d681_l5_ok
private def d684 : DesubTree := (BP 0 [(BP 1 [(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d684_ok : checkDesubTree certSigmaS10Tbl lst_1744 (A0.setS 1 3) d684 = true := rfl
private def d681_l3 : List DesubTree := d684 :: d681_l4
private theorem d681_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1744 A0 1 T 3 d681_l3 = true := checkDesubChildren_cons_of d684_ok d681_l4_ok
private def d685 : DesubTree := (DL 3)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl lst_1744 (A0.setS 1 2) d685 = true := rfl
private def d681_l2 : List DesubTree := d685 :: d681_l3
private theorem d681_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1744 A0 1 T 2 d681_l2 = true := checkDesubChildren_cons_of d685_ok d681_l3_ok
private def d686 : DesubTree := (DL 3)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl lst_1744 (A0.setS 1 1) d686 = true := rfl
private def d681_l1 : List DesubTree := d686 :: d681_l2
private theorem d681_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1744 A0 1 T 1 d681_l1 = true := checkDesubChildren_cons_of d686_ok d681_l2_ok
private def d687 : DesubTree := (DL 3)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl lst_1744 (A0.setS 1 0) d687 = true := rfl
private def d681_l0 : List DesubTree := d687 :: d681_l1
private theorem d681_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1744 A0 1 T 0 d681_l0 = true := checkDesubChildren_cons_of d687_ok d681_l1_ok
private def d681 : DesubTree := BS 1 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS10Tbl lst_1744 A0 d681 = true := checkDesubTree_branchS_of rfl d681_l0_ok
private def t689 : ShortTree := (SN (some (DF 3)) (PR 6 1) (PR 3 0))
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [F] t689 = true := rfl
private def h691 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h691_ok : checkHereWit certSigmaS10Tbl st_1744 1 [T] h691 = true := rfl
private def h693 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h693_ok : checkHereWit certSigmaS10Tbl st_1744 1 [F,T] h693 = true := rfl
private def h695 : HereWit := (DF 1)
private theorem h695_ok : checkHereWit certSigmaS10Tbl st_1744 1 [F,F,T] h695 = true := rfl
private def t696 : ShortTree := PF
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [F,F,F,T] t696 = true := rfl
private def h698 : HereWit := (DF 3)
private theorem h698_ok : checkHereWit certSigmaS10Tbl st_1744 1 [T,F,F,T] h698 = true := rfl
private def t699 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 5)))) PF) PF))) PF)
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [F,T,F,F,T] t699 = true := rfl
private def h701 : HereWit := (DF 5)
private theorem h701_ok : checkHereWit certSigmaS10Tbl st_1744 1 [T,T,F,F,T] h701 = true := rfl
private def t702 : ShortTree := (SN (some (DF 1)) (PR 1 2) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 1)) PF) (PR 6 1))) PF) PF))
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [F,T,T,F,F,T] t702 = true := rfl
private def t703 : ShortTree := PF
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [T,T,T,F,F,T] t703 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [T,T,F,F,T] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t697 : ShortTree := SN (some h698) t699 t700
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [T,F,F,T] t697 = true := checkShortTree_node_of h698_ok t699_ok t700_ok
private def t694 : ShortTree := SN (some h695) t696 t697
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [F,F,T] t694 = true := checkShortTree_node_of h695_ok t696_ok t697_ok
private def t704 : ShortTree := (PR 6 1)
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [T,F,T] t704 = true := rfl
private def t692 : ShortTree := SN (some h693) t694 t704
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [F,T] t692 = true := checkShortTree_node_of h693_ok t694_ok t704_ok
private def t705 : ShortTree := (PR 1 2)
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [T,T] t705 = true := rfl
private def t690 : ShortTree := SN (some h691) t692 t705
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [T] t690 = true := checkShortTree_node_of h691_ok t692_ok t705_ok
private def t688 : ShortTree := SN none t689 t690
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_1744 1 F [] t688 = true := checkShortTree_node_of rfl t689_ok t690_ok
private theorem st_1744_ok : ∃ st mv, certSigmaS10Tbl.get 1744 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1744) (mv := MF 1 F (LD d681) t688) rfl (checkSigmaMove_freeze_of rfl d681_ok t688_ok)

private def st_1745 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F]] [F] [])] 1)
private def lst_1745 : SState := ⟨st_1745.frags, setBit4 st_1745.lmask 1⟩
private def d706_tl : List DesubTree := [(DR 3),(BS 0 [(DG 1 1),(DG 1 1),(DL 0),(DL 0),(DG 1 1),(DL 0),(BS 1 [(DL 3),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DL 3),(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3)]),(DG 1 1),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(DR 3),(DR 3)]
private theorem d706_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1745 A0 1 F 3 d706_tl = true := rfl
private def d707_tl : List DesubTree := [(DL 0),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3),(DG 5 0),(DL 3)]),(DL 0),(DL 0),(DL 0)]
private theorem d707_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1745 (A0.setP 1 2) 0 T 5 d707_tl = true := rfl
private def d708 : DesubTree := (BS 1 [(DL 3),(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3),(DG 5 0),(DL 3)])
private theorem d708_ok : checkDesubTree certSigmaS10Tbl lst_1745 ((A0.setP 1 2).setS 0 4) d708 = true := rfl
private def d707_l4 : List DesubTree := d708 :: d707_tl
private theorem d707_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1745 (A0.setP 1 2) 0 T 4 d707_l4 = true := checkDesubChildren_cons_of d708_ok d707_tl_ok
private def d709 : DesubTree := (DL 0)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl lst_1745 ((A0.setP 1 2).setS 0 3) d709 = true := rfl
private def d707_l3 : List DesubTree := d709 :: d707_l4
private theorem d707_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1745 (A0.setP 1 2) 0 T 3 d707_l3 = true := checkDesubChildren_cons_of d709_ok d707_l4_ok
private def d710 : DesubTree := (DL 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl lst_1745 ((A0.setP 1 2).setS 0 2) d710 = true := rfl
private def d707_l2 : List DesubTree := d710 :: d707_l3
private theorem d707_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1745 (A0.setP 1 2) 0 T 2 d707_l2 = true := checkDesubChildren_cons_of d710_ok d707_l3_ok
private def d711 : DesubTree := (DG 1 1)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl lst_1745 ((A0.setP 1 2).setS 0 1) d711 = true := rfl
private def d707_l1 : List DesubTree := d711 :: d707_l2
private theorem d707_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1745 (A0.setP 1 2) 0 T 1 d707_l1 = true := checkDesubChildren_cons_of d711_ok d707_l2_ok
private def d712 : DesubTree := (DG 1 1)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl lst_1745 ((A0.setP 1 2).setS 0 0) d712 = true := rfl
private def d707_l0 : List DesubTree := d712 :: d707_l1
private theorem d707_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1745 (A0.setP 1 2) 0 T 0 d707_l0 = true := checkDesubChildren_cons_of d712_ok d707_l1_ok
private def d707 : DesubTree := BS 0 d707_l0
private theorem d707_ok : checkDesubTree certSigmaS10Tbl lst_1745 (A0.setP 1 2) d707 = true := checkDesubTree_branchS_of rfl d707_l0_ok
private def d706_l2 : List DesubTree := d707 :: d706_tl
private theorem d706_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1745 A0 1 F 2 d706_l2 = true := checkDesubChildren_cons_of d707_ok d706_tl_ok
private def d713 : DesubTree := (DR 3)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl lst_1745 (A0.setP 1 1) d713 = true := rfl
private def d706_l1 : List DesubTree := d713 :: d706_l2
private theorem d706_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1745 A0 1 F 1 d706_l1 = true := checkDesubChildren_cons_of d713_ok d706_l2_ok
private def d714 : DesubTree := (DR 3)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl lst_1745 (A0.setP 1 0) d714 = true := rfl
private def d706_l0 : List DesubTree := d714 :: d706_l1
private theorem d706_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1745 A0 1 F 0 d706_l0 = true := checkDesubChildren_cons_of d714_ok d706_l1_ok
private def d706 : DesubTree := BP 1 d706_l0
private theorem d706_ok : checkDesubTree certSigmaS10Tbl lst_1745 A0 d706 = true := checkDesubTree_branchP_of rfl d706_l0_ok
private def t715 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 1) (SN (some (DF 3)) (SN (some (DF 5)) (SN (some (DF 1)) PF (SN (some (DF 3)) (PR 6 1) (PR 5 1))) PF) (PR 1 2))) (PR 3 0))
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_1745 1 F [] t715 = true := rfl
private theorem st_1745_ok : ∃ st mv, certSigmaS10Tbl.get 1745 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1745) (mv := MF 1 F (LD d706) t715) rfl (checkSigmaMove_freeze_of rfl d706_ok t715_ok)

private def st_1746 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t717 : ShortTree := (PL 3 0)
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [F] t717 = true := rfl
private def h719 : HereWit := (DF 3)
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_1746 1 [T] h719 = true := rfl
private def t720 : ShortTree := (PL 3 0)
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,F] t720 = true := rfl
private def h722 : HereWit := (DF 1)
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_1746 1 [T,T] h722 = true := rfl
private def h724 : HereWit := (DF 1)
private theorem h724_ok : checkHereWit certSigmaS10Tbl st_1746 1 [T,T,F] h724 = true := rfl
private def h726 : HereWit := (DF 3)
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_1746 1 [T,T,F,F] h726 = true := rfl
private def t727 : ShortTree := PF
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,T,F,F,F] t727 = true := rfl
private def t728 : ShortTree := (SN (some (HS (SW 2486 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 6)) PF (SL (DF 1)))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF)) PF) PF))
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,T,F,F,T] t728 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t728
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,T,F,F] t725 = true := checkShortTree_node_of h726_ok t727_ok t728_ok
private def t729 : ShortTree := PF
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,T,F,T] t729 = true := rfl
private def t723 : ShortTree := SN (some h724) t725 t729
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,T,F] t723 = true := checkShortTree_node_of h724_ok t725_ok t729_ok
private def t730 : ShortTree := PF
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,T,T] t730 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t730
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T,T] t721 = true := checkShortTree_node_of h722_ok t723_ok t730_ok
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [T] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t716 : ShortTree := SN none t717 t718
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_1746 1 T [] t716 = true := checkShortTree_node_of rfl t717_ok t718_ok
private theorem st_1746_ok : ∃ st mv, certSigmaS10Tbl.get 1746 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1746) (mv := MF 1 T (LS (SW 2485 1 0 2 0 [3,5,4,6,1,0,2,7,8,9])) t716) rfl (checkSigmaMove_freeze_of rfl rfl t716_ok)

private def st_1747 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t731 : ShortTree := (SN none (SN (some (DF 3)) (PR 6 1) (PR 3 0)) (PR 3 0))
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_1747 1 F [] t731 = true := rfl
private theorem st_1747_ok : ∃ st mv, certSigmaS10Tbl.get 1747 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1747) (mv := MF 1 F (LD (BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3)])) t731) rfl (checkSigmaMove_freeze_of rfl rfl t731_ok)

private def st_1748 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def lst_1748 : SState := ⟨st_1748.frags, setBit4 st_1748.lmask 1⟩
private def d732_tl : List DesubTree := [(DL 3),(DL 3),(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3)]
private theorem d732_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1748 A0 1 T 6 d732_tl = true := rfl
private def d733 : DesubTree := (DL 3)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl lst_1748 (A0.setS 1 5) d733 = true := rfl
private def d732_l5 : List DesubTree := d733 :: d732_tl
private theorem d732_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1748 A0 1 T 5 d732_l5 = true := checkDesubChildren_cons_of d733_ok d732_tl_ok
private def d734 : DesubTree := (DL 3)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl lst_1748 (A0.setS 1 4) d734 = true := rfl
private def d732_l4 : List DesubTree := d734 :: d732_l5
private theorem d732_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1748 A0 1 T 4 d732_l4 = true := checkDesubChildren_cons_of d734_ok d732_l5_ok
private def d735 : DesubTree := (DL 3)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl lst_1748 (A0.setS 1 3) d735 = true := rfl
private def d732_l3 : List DesubTree := d735 :: d732_l4
private theorem d732_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1748 A0 1 T 3 d732_l3 = true := checkDesubChildren_cons_of d735_ok d732_l4_ok
private def d736 : DesubTree := (DL 3)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl lst_1748 (A0.setS 1 2) d736 = true := rfl
private def d732_l2 : List DesubTree := d736 :: d732_l3
private theorem d732_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1748 A0 1 T 2 d732_l2 = true := checkDesubChildren_cons_of d736_ok d732_l3_ok
private def d737 : DesubTree := (DL 3)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl lst_1748 (A0.setS 1 1) d737 = true := rfl
private def d732_l1 : List DesubTree := d737 :: d732_l2
private theorem d732_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1748 A0 1 T 1 d732_l1 = true := checkDesubChildren_cons_of d737_ok d732_l2_ok
private def d738 : DesubTree := (DL 3)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl lst_1748 (A0.setS 1 0) d738 = true := rfl
private def d732_l0 : List DesubTree := d738 :: d732_l1
private theorem d732_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1748 A0 1 T 0 d732_l0 = true := checkDesubChildren_cons_of d738_ok d732_l1_ok
private def d732 : DesubTree := BS 1 d732_l0
private theorem d732_ok : checkDesubTree certSigmaS10Tbl lst_1748 A0 d732 = true := checkDesubTree_branchS_of rfl d732_l0_ok
private def t739 : ShortTree := (SN none (SN (some (DF 3)) (PR 6 1) (PR 3 0)) (SN (some (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 3)) (PR 3 0) (PR 6 1)) (PR 1 2)))
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_1748 1 F [] t739 = true := rfl
private theorem st_1748_ok : ∃ st mv, certSigmaS10Tbl.get 1748 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1748) (mv := MF 1 F (LD d732) t739) rfl (checkSigmaMove_freeze_of rfl d732_ok t739_ok)

private def st_1749 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t741 : ShortTree := (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (PR 5 1) (SN (some (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 2) (PR 6 1)) PF))) PF) (PR 1 2)))
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_1749 1 F [F] t741 = true := rfl
private def t742 : ShortTree := (PR 3 0)
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_1749 1 F [T] t742 = true := rfl
private def t740 : ShortTree := SN none t741 t742
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_1749 1 F [] t740 = true := checkShortTree_node_of rfl t741_ok t742_ok
private theorem st_1749_ok : ∃ st mv, certSigmaS10Tbl.get 1749 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1749) (mv := MF 1 F (LD (BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(DR 3),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3)])) t740) rfl (checkSigmaMove_freeze_of rfl rfl t740_ok)

private def st_1750 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t743 : ShortTree := (SN none (SN (some (DF 3)) (PR 6 1) (PR 3 0)) (PR 3 0))
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_1750 1 F [] t743 = true := rfl
private theorem st_1750_ok : ∃ st mv, certSigmaS10Tbl.get 1750 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1750) (mv := MF 1 F (LD (BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3)])) t743) rfl (checkSigmaMove_freeze_of rfl rfl t743_ok)

private def st_1751 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t744 : ShortTree := (SN none (SN (some (DF 3)) (PR 6 1) (PR 3 0)) (PR 5 1))
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_1751 1 F [] t744 = true := rfl
private theorem st_1751_ok : ∃ st mv, certSigmaS10Tbl.get 1751 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1751) (mv := MF 1 F (LD (BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DG 5 0),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3)])) t744) rfl (checkSigmaMove_freeze_of rfl rfl t744_ok)

private def st_1752 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t745 : ShortTree := (SN none (PL 3 0) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (HS (SW 2488 0 2 0 0 [3,1,0,2,4,5,6,7]))) (PL 3 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SL (HS (SW 2489 0 2 0 0 [3,1,0,2,4,5,6,7])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_1752 1 T [] t745 = true := rfl
private theorem st_1752_ok : ∃ st mv, certSigmaS10Tbl.get 1752 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1752) (mv := MF 1 T (LS (SW 2487 1 0 2 0 [3,5,4,6,1,0,2,7,8,9])) t745) rfl (checkSigmaMove_freeze_of rfl rfl t745_ok)

private def st_1753 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t747 : ShortTree := (SN (some (DF 3)) (PR 6 1) (PR 3 0))
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [F] t747 = true := rfl
private def h749 : HereWit := (HS (SW 3679 2 0 0 0 [4,5,7,6,3,0,2,1]))
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_1753 1 [T] h749 = true := rfl
private def h751 : HereWit := (DF 3)
private theorem h751_ok : checkHereWit certSigmaS10Tbl st_1753 1 [F,T] h751 = true := rfl
private def h753 : HereWit := (DF 1)
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_1753 1 [F,F,T] h753 = true := rfl
private def t754 : ShortTree := PF
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [F,F,F,T] t754 = true := rfl
private def h756 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_1753 1 [T,F,F,T] h756 = true := rfl
private def t757 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [F,T,F,F,T] t757 = true := rfl
private def t758 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) (PR 1 2) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SL (DF 1)) PF) (PR 6 1))) PF) PF)) PF)
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [T,T,F,F,T] t758 = true := rfl
private def t755 : ShortTree := SN (some h756) t757 t758
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [T,F,F,T] t755 = true := checkShortTree_node_of h756_ok t757_ok t758_ok
private def t752 : ShortTree := SN (some h753) t754 t755
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [F,F,T] t752 = true := checkShortTree_node_of h753_ok t754_ok t755_ok
private def t759 : ShortTree := (PR 6 1)
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [T,F,T] t759 = true := rfl
private def t750 : ShortTree := SN (some h751) t752 t759
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [F,T] t750 = true := checkShortTree_node_of h751_ok t752_ok t759_ok
private def t760 : ShortTree := (PR 1 2)
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [T,T] t760 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t760
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [T] t748 = true := checkShortTree_node_of h749_ok t750_ok t760_ok
private def t746 : ShortTree := SN none t747 t748
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_1753 1 F [] t746 = true := checkShortTree_node_of rfl t747_ok t748_ok
private theorem st_1753_ok : ∃ st mv, certSigmaS10Tbl.get 1753 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1753) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DR 3),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t746) rfl (checkSigmaMove_freeze_of rfl rfl t746_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (SN (some (DF 0)) (PR 4 1) (PR 0 0)) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1754 sl17 = true := rfl

private def st_1756 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1756 : SState := ⟨st_1756.frags, setBit4 st_1756.lmask 1⟩
private def d761_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d761_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1756 A0 0 T 6 d761_tl = true := rfl
private def d762 : DesubTree := (DL 0)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl lst_1756 (A0.setS 0 5) d762 = true := rfl
private def d761_l5 : List DesubTree := d762 :: d761_tl
private theorem d761_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1756 A0 0 T 5 d761_l5 = true := checkDesubChildren_cons_of d762_ok d761_tl_ok
private def d763 : DesubTree := (DL 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl lst_1756 (A0.setS 0 4) d763 = true := rfl
private def d761_l4 : List DesubTree := d763 :: d761_l5
private theorem d761_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1756 A0 0 T 4 d761_l4 = true := checkDesubChildren_cons_of d763_ok d761_l5_ok
private def d764 : DesubTree := (DL 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl lst_1756 (A0.setS 0 3) d764 = true := rfl
private def d761_l3 : List DesubTree := d764 :: d761_l4
private theorem d761_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1756 A0 0 T 3 d761_l3 = true := checkDesubChildren_cons_of d764_ok d761_l4_ok
private def d765 : DesubTree := (DL 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl lst_1756 (A0.setS 0 2) d765 = true := rfl
private def d761_l2 : List DesubTree := d765 :: d761_l3
private theorem d761_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1756 A0 0 T 2 d761_l2 = true := checkDesubChildren_cons_of d765_ok d761_l3_ok
private def d766 : DesubTree := (DL 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl lst_1756 (A0.setS 0 1) d766 = true := rfl
private def d761_l1 : List DesubTree := d766 :: d761_l2
private theorem d761_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1756 A0 0 T 1 d761_l1 = true := checkDesubChildren_cons_of d766_ok d761_l2_ok
private def d767 : DesubTree := (DL 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl lst_1756 (A0.setS 0 0) d767 = true := rfl
private def d761_l0 : List DesubTree := d767 :: d761_l1
private theorem d761_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1756 A0 0 T 0 d761_l0 = true := checkDesubChildren_cons_of d767_ok d761_l1_ok
private def d761 : DesubTree := BS 0 d761_l0
private theorem d761_ok : checkDesubTree certSigmaS10Tbl lst_1756 A0 d761 = true := checkDesubTree_branchS_of rfl d761_l0_ok
private def t769 : ShortTree := (PR 5 1)
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F] t769 = true := rfl
private def h771 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]))
private theorem h771_ok : checkHereWit certSigmaS10Tbl st_1756 1 [T] h771 = true := rfl
private def h773 : HereWit := (DF 4)
private theorem h773_ok : checkHereWit certSigmaS10Tbl st_1756 1 [F,T] h773 = true := rfl
private def h775 : HereWit := (DF 2)
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_1756 1 [F,F,T] h775 = true := rfl
private def t776 : ShortTree := PF
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F,F,F,T] t776 = true := rfl
private def h778 : HereWit := (DF 4)
private theorem h778_ok : checkHereWit certSigmaS10Tbl st_1756 1 [T,F,F,T] h778 = true := rfl
private def t779 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F,T,F,F,T] t779 = true := rfl
private def h781 : HereWit := (DF 4)
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_1756 1 [T,T,F,F,T] h781 = true := rfl
private def h783 : HereWit := (DF 4)
private theorem h783_ok : checkHereWit certSigmaS10Tbl st_1756 1 [F,T,T,F,F,T] h783 = true := rfl
private def t784 : ShortTree := (PR 4 0)
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F,F,T,T,F,F,T] t784 = true := rfl
private def h786 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]))
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_1756 1 [T,F,T,T,F,F,T] h786 = true := rfl
private def t787 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF)
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F,T,F,T,T,F,F,T] t787 = true := rfl
private def t788 : ShortTree := PF
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T,T,F,T,T,F,F,T] t788 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t788
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T,F,T,T,F,F,T] t785 = true := checkShortTree_node_of h786_ok t787_ok t788_ok
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F,T,T,F,F,T] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T,T,T,F,F,T] t789 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t789
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T,T,F,F,T] t780 = true := checkShortTree_node_of h781_ok t782_ok t789_ok
private def t777 : ShortTree := SN (some h778) t779 t780
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T,F,F,T] t777 = true := checkShortTree_node_of h778_ok t779_ok t780_ok
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F,F,T] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t790 : ShortTree := (PR 2 2)
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T,F,T] t790 = true := rfl
private def t772 : ShortTree := SN (some h773) t774 t790
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [F,T] t772 = true := checkShortTree_node_of h773_ok t774_ok t790_ok
private def t791 : ShortTree := (PR 4 0)
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T,T] t791 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t791
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [T] t770 = true := checkShortTree_node_of h771_ok t772_ok t791_ok
private def t768 : ShortTree := SN none t769 t770
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_1756 1 F [] t768 = true := checkShortTree_node_of rfl t769_ok t770_ok
private theorem st_1756_ok : ∃ st mv, certSigmaS10Tbl.get 1756 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1756) (mv := MF 1 F (LD d761) t768) rfl (checkSigmaMove_freeze_of rfl d761_ok t768_ok)

private def sl18 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 5 0) (PL 4 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 2 1) (PR 0 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1757 sl18 = true := rfl

private def st_1759 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1759 : SState := ⟨st_1759.frags, setBit4 st_1759.lmask 1⟩
private def d792_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d792_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1759 A0 0 T 6 d792_tl = true := rfl
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl lst_1759 (A0.setS 0 5) d793 = true := rfl
private def d792_l5 : List DesubTree := d793 :: d792_tl
private theorem d792_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1759 A0 0 T 5 d792_l5 = true := checkDesubChildren_cons_of d793_ok d792_tl_ok
private def d794 : DesubTree := (DL 0)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl lst_1759 (A0.setS 0 4) d794 = true := rfl
private def d792_l4 : List DesubTree := d794 :: d792_l5
private theorem d792_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1759 A0 0 T 4 d792_l4 = true := checkDesubChildren_cons_of d794_ok d792_l5_ok
private def d795 : DesubTree := (DL 0)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl lst_1759 (A0.setS 0 3) d795 = true := rfl
private def d792_l3 : List DesubTree := d795 :: d792_l4
private theorem d792_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1759 A0 0 T 3 d792_l3 = true := checkDesubChildren_cons_of d795_ok d792_l4_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl lst_1759 (A0.setS 0 2) d796 = true := rfl
private def d792_l2 : List DesubTree := d796 :: d792_l3
private theorem d792_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1759 A0 0 T 2 d792_l2 = true := checkDesubChildren_cons_of d796_ok d792_l3_ok
private def d797 : DesubTree := (DL 0)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl lst_1759 (A0.setS 0 1) d797 = true := rfl
private def d792_l1 : List DesubTree := d797 :: d792_l2
private theorem d792_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1759 A0 0 T 1 d792_l1 = true := checkDesubChildren_cons_of d797_ok d792_l2_ok
private def d798 : DesubTree := (DL 0)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl lst_1759 (A0.setS 0 0) d798 = true := rfl
private def d792_l0 : List DesubTree := d798 :: d792_l1
private theorem d792_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1759 A0 0 T 0 d792_l0 = true := checkDesubChildren_cons_of d798_ok d792_l1_ok
private def d792 : DesubTree := BS 0 d792_l0
private theorem d792_ok : checkDesubTree certSigmaS10Tbl lst_1759 A0 d792 = true := checkDesubTree_branchS_of rfl d792_l0_ok
private def t799 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 5 1)) (PR 4 0))
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_1759 1 F [] t799 = true := rfl
private theorem st_1759_ok : ∃ st mv, certSigmaS10Tbl.get 1759 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1759) (mv := MF 1 F (LD d792) t799) rfl (checkSigmaMove_freeze_of rfl d792_ok t799_ok)

theorem sigmaS10P18_ok :
    ∀ i, 1663 ≤ i → i < 1760 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1711
  · 
    by_cases h1 : i < 1686
    · 
      by_cases h2 : i < 1674
      · 
        by_cases h3 : i < 1668
        · 
          by_cases h4 : i < 1665
          · 
            by_cases h5 : i < 1664
            · exact (by omega : 1663 = i) ▸ st_1663_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1665; omega)
          · 
            by_cases h6 : i < 1666
            · exact (by omega : 1665 = i) ▸ st_1665_ok
            · 
              by_cases h7 : i < 1667
              · exact (by omega : 1666 = i) ▸ st_1666_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1668; omega)
        · 
          by_cases h8 : i < 1671
          · 
            by_cases h9 : i < 1669
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1669; omega)
            · 
              by_cases h10 : i < 1670
              · exact (by omega : 1669 = i) ▸ st_1669_ok
              · exact (by omega : 1670 = i) ▸ st_1670_ok
          · 
            by_cases h11 : i < 1672
            · exact (by omega : 1671 = i) ▸ st_1671_ok
            · 
              by_cases h12 : i < 1673
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1673; omega)
              · exact (by omega : 1673 = i) ▸ st_1673_ok
      · 
        by_cases h13 : i < 1680
        · 
          by_cases h14 : i < 1677
          · 
            by_cases h15 : i < 1675
            · exact (by omega : 1674 = i) ▸ st_1674_ok
            · 
              by_cases h16 : i < 1676
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1676; omega)
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1677; omega)
          · 
            by_cases h17 : i < 1678
            · exact (by omega : 1677 = i) ▸ st_1677_ok
            · 
              by_cases h18 : i < 1679
              · exact (by omega : 1678 = i) ▸ st_1678_ok
              · exact (by omega : 1679 = i) ▸ st_1679_ok
        · 
          by_cases h19 : i < 1683
          · 
            by_cases h20 : i < 1681
            · exact (by omega : 1680 = i) ▸ st_1680_ok
            · 
              by_cases h21 : i < 1682
              · exact (by omega : 1681 = i) ▸ st_1681_ok
              · exact (by omega : 1682 = i) ▸ st_1682_ok
          · 
            by_cases h22 : i < 1684
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1684; omega)
            · 
              by_cases h23 : i < 1685
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1685; omega)
              · exact (by omega : 1685 = i) ▸ st_1685_ok
    · 
      by_cases h24 : i < 1698
      · 
        by_cases h25 : i < 1692
        · 
          by_cases h26 : i < 1688
          · 
            by_cases h27 : i < 1687
            · exact (by omega : 1686 = i) ▸ st_1686_ok
            · exact (by omega : 1687 = i) ▸ st_1687_ok
          · 
            by_cases h28 : i < 1689
            · exact (by omega : 1688 = i) ▸ st_1688_ok
            · 
              by_cases h29 : i < 1690
              · exact (by omega : 1689 = i) ▸ st_1689_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1692; omega)
        · 
          by_cases h30 : i < 1695
          · 
            by_cases h31 : i < 1693
            · exact (by omega : 1692 = i) ▸ st_1692_ok
            · 
              by_cases h32 : i < 1694
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1694; omega)
              · exact (by omega : 1694 = i) ▸ st_1694_ok
          · 
            by_cases h33 : i < 1696
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1696; omega)
            · 
              by_cases h34 : i < 1697
              · exact (by omega : 1696 = i) ▸ st_1696_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1698; omega)
      · 
        by_cases h35 : i < 1705
        · 
          by_cases h36 : i < 1702
          · 
            by_cases h37 : i < 1699
            · exact (by omega : 1698 = i) ▸ st_1698_ok
            · 
              by_cases h38 : i < 1700
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1700; omega)
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1702; omega)
          · 
            by_cases h39 : i < 1703
            · exact (by omega : 1702 = i) ▸ st_1702_ok
            · 
              by_cases h40 : i < 1704
              · exact (by omega : 1703 = i) ▸ st_1703_ok
              · exact (by omega : 1704 = i) ▸ st_1704_ok
        · 
          by_cases h41 : i < 1708
          · 
            by_cases h42 : i < 1706
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1706; omega)
            · 
              by_cases h43 : i < 1707
              · exact (by omega : 1706 = i) ▸ st_1706_ok
              · exact (by omega : 1707 = i) ▸ st_1707_ok
          · 
            by_cases h44 : i < 1709
            · exact (by omega : 1708 = i) ▸ st_1708_ok
            · 
              by_cases h45 : i < 1710
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1710; omega)
              · exact (by omega : 1710 = i) ▸ st_1710_ok
  · 
    by_cases h46 : i < 1734
    · 
      by_cases h47 : i < 1722
      · 
        by_cases h48 : i < 1716
        · 
          by_cases h49 : i < 1713
          · 
            by_cases h50 : i < 1712
            · exact (by omega : 1711 = i) ▸ st_1711_ok
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1713; omega)
          · 
            by_cases h51 : i < 1714
            · exact (by omega : 1713 = i) ▸ st_1713_ok
            · 
              by_cases h52 : i < 1715
              · exact (by omega : 1714 = i) ▸ st_1714_ok
              · exact (by omega : 1715 = i) ▸ st_1715_ok
        · 
          by_cases h53 : i < 1719
          · 
            by_cases h54 : i < 1717
            · exact (by omega : 1716 = i) ▸ st_1716_ok
            · 
              by_cases h55 : i < 1718
              · exact (by omega : 1717 = i) ▸ st_1717_ok
              · exact (by omega : 1718 = i) ▸ st_1718_ok
          · 
            by_cases h56 : i < 1720
            · exact (by omega : 1719 = i) ▸ st_1719_ok
            · 
              by_cases h57 : i < 1721
              · exact (by omega : 1720 = i) ▸ st_1720_ok
              · exact (by omega : 1721 = i) ▸ st_1721_ok
      · 
        by_cases h58 : i < 1728
        · 
          by_cases h59 : i < 1725
          · 
            by_cases h60 : i < 1723
            · exact (by omega : 1722 = i) ▸ st_1722_ok
            · 
              by_cases h61 : i < 1724
              · exact (by omega : 1723 = i) ▸ st_1723_ok
              · exact (by omega : 1724 = i) ▸ st_1724_ok
          · 
            by_cases h62 : i < 1726
            · exact (by omega : 1725 = i) ▸ st_1725_ok
            · 
              by_cases h63 : i < 1727
              · exact (by omega : 1726 = i) ▸ st_1726_ok
              · exact (by omega : 1727 = i) ▸ st_1727_ok
        · 
          by_cases h64 : i < 1731
          · 
            by_cases h65 : i < 1729
            · exact (by omega : 1728 = i) ▸ st_1728_ok
            · 
              by_cases h66 : i < 1730
              · exact (by omega : 1729 = i) ▸ st_1729_ok
              · exact (by omega : 1730 = i) ▸ st_1730_ok
          · 
            by_cases h67 : i < 1732
            · exact (by omega : 1731 = i) ▸ st_1731_ok
            · 
              by_cases h68 : i < 1733
              · exact (by omega : 1732 = i) ▸ st_1732_ok
              · exact (by omega : 1733 = i) ▸ st_1733_ok
    · 
      by_cases h69 : i < 1746
      · 
        by_cases h70 : i < 1740
        · 
          by_cases h71 : i < 1737
          · 
            by_cases h72 : i < 1735
            · exact (by omega : 1734 = i) ▸ st_1734_ok
            · 
              by_cases h73 : i < 1736
              · exact (by omega : 1735 = i) ▸ st_1735_ok
              · exact (by omega : 1736 = i) ▸ st_1736_ok
          · 
            by_cases h74 : i < 1738
            · exact (by omega : 1737 = i) ▸ st_1737_ok
            · 
              by_cases h75 : i < 1739
              · exact (by omega : 1738 = i) ▸ st_1738_ok
              · exact (by omega : 1739 = i) ▸ st_1739_ok
        · 
          by_cases h76 : i < 1743
          · 
            by_cases h77 : i < 1741
            · exact (by omega : 1740 = i) ▸ st_1740_ok
            · 
              by_cases h78 : i < 1742
              · exact (by omega : 1741 = i) ▸ st_1741_ok
              · exact (by omega : 1742 = i) ▸ st_1742_ok
          · 
            by_cases h79 : i < 1744
            · exact (by omega : 1743 = i) ▸ st_1743_ok
            · 
              by_cases h80 : i < 1745
              · exact (by omega : 1744 = i) ▸ st_1744_ok
              · exact (by omega : 1745 = i) ▸ st_1745_ok
      · 
        by_cases h81 : i < 1752
        · 
          by_cases h82 : i < 1749
          · 
            by_cases h83 : i < 1747
            · exact (by omega : 1746 = i) ▸ st_1746_ok
            · 
              by_cases h84 : i < 1748
              · exact (by omega : 1747 = i) ▸ st_1747_ok
              · exact (by omega : 1748 = i) ▸ st_1748_ok
          · 
            by_cases h85 : i < 1750
            · exact (by omega : 1749 = i) ▸ st_1749_ok
            · 
              by_cases h86 : i < 1751
              · exact (by omega : 1750 = i) ▸ st_1750_ok
              · exact (by omega : 1751 = i) ▸ st_1751_ok
        · 
          by_cases h87 : i < 1756
          · 
            by_cases h88 : i < 1753
            · exact (by omega : 1752 = i) ▸ st_1752_ok
            · 
              by_cases h89 : i < 1754
              · exact (by omega : 1753 = i) ▸ st_1753_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1756; omega)
          · 
            by_cases h90 : i < 1757
            · exact (by omega : 1756 = i) ▸ st_1756_ok
            · 
              by_cases h91 : i < 1759
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1759; omega)
              · exact (by omega : 1759 = i) ▸ st_1759_ok

end SigmaS10P18

end XYXAvoid
