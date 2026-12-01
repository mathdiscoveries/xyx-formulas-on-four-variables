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
# Pure-Kernel `W_sigma` Verification Part 21 for `S10` (states 1932..2044)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P21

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

private def st_1932 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def t0 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_1932 1 T [] t0 = true := rfl
private theorem st_1932_ok : ∃ st mv, certSigmaS10Tbl.get 1932 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1932) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1933 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def t2 : ShortTree := (PR 4 0)
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [F] t2 = true := rfl
private def h4 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_1933 1 [T] h4 = true := rfl
private def h6 : HereWit := (DF 4)
private theorem h6_ok : checkHereWit certSigmaS10Tbl st_1933 1 [F,T] h6 = true := rfl
private def h8 : HereWit := (DF 2)
private theorem h8_ok : checkHereWit certSigmaS10Tbl st_1933 1 [F,F,T] h8 = true := rfl
private def t9 : ShortTree := PF
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [F,F,F,T] t9 = true := rfl
private def h11 : HereWit := (DF 4)
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_1933 1 [T,F,F,T] h11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [F,T,F,F,T] t12 = true := rfl
private def t13 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [T,T,F,F,T] t13 = true := rfl
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [T,F,F,T] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def t7 : ShortTree := SN (some h8) t9 t10
private theorem t7_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [F,F,T] t7 = true := checkShortTree_node_of h8_ok t9_ok t10_ok
private def t14 : ShortTree := (PR 2 2)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [T,F,T] t14 = true := rfl
private def t5 : ShortTree := SN (some h6) t7 t14
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [F,T] t5 = true := checkShortTree_node_of h6_ok t7_ok t14_ok
private def t15 : ShortTree := (PR 4 0)
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [T,T] t15 = true := rfl
private def t3 : ShortTree := SN (some h4) t5 t15
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [T] t3 = true := checkShortTree_node_of h4_ok t5_ok t15_ok
private def t1 : ShortTree := SN none t2 t3
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_1933 1 F [] t1 = true := checkShortTree_node_of rfl t2_ok t3_ok
private theorem st_1933_ok : ∃ st mv, certSigmaS10Tbl.get 1933 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1933) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t1) rfl (checkSigmaMove_freeze_of rfl rfl t1_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1934 sl0 = true := rfl

private def st_1936 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def h18 : HereWit := (DF 2)
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_1936 1 [F] h18 = true := rfl
private def t19 : ShortTree := (PR 2 2)
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_1936 1 F [F,F] t19 = true := rfl
private def h21 : HereWit := (DF 4)
private theorem h21_ok : checkHereWit certSigmaS10Tbl st_1936 1 [T,F] h21 = true := rfl
private def t22 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_1936 1 F [F,T,F] t22 = true := rfl
private def t23 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 2616 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2617 0 2 0 0 [0,4,1,2,3,6,5,8,7]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_1936 1 F [T,T,F] t23 = true := rfl
private def t20 : ShortTree := SN (some h21) t22 t23
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_1936 1 F [T,F] t20 = true := checkShortTree_node_of h21_ok t22_ok t23_ok
private def t17 : ShortTree := SN (some h18) t19 t20
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1936 1 F [F] t17 = true := checkShortTree_node_of h18_ok t19_ok t20_ok
private def t24 : ShortTree := (PR 4 0)
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_1936 1 F [T] t24 = true := rfl
private def t16 : ShortTree := SN none t17 t24
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_1936 1 F [] t16 = true := checkShortTree_node_of rfl t17_ok t24_ok
private theorem st_1936_ok : ∃ st mv, certSigmaS10Tbl.get 1936 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1936) (mv := MF 1 F (LS (SW 2615 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t16) rfl (checkSigmaMove_freeze_of rfl rfl t16_ok)

private def st_1937 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 0)
private def h27 : HereWit := (DF 0)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_1937 0 [F] h27 = true := rfl
private def t28 : ShortTree := (PR 0 0)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_1937 0 F [F,F] t28 = true := rfl
private def h30 : HereWit := (DF 0)
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_1937 0 [T,F] h30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_1937 0 F [F,T,F] t31 = true := rfl
private def t32 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 2619 1 0 0 0 [1,2,0,4,3]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_1937 0 F [T,T,F] t32 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t32
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_1937 0 F [T,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t32_ok
private def t26 : ShortTree := SN (some h27) t28 t29
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_1937 0 F [F] t26 = true := checkShortTree_node_of h27_ok t28_ok t29_ok
private def t33 : ShortTree := (PR 0 0)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1937 0 F [T] t33 = true := rfl
private def t25 : ShortTree := SN none t26 t33
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_1937 0 F [] t25 = true := checkShortTree_node_of rfl t26_ok t33_ok
private theorem st_1937_ok : ∃ st mv, certSigmaS10Tbl.get 1937 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1937) (mv := MF 0 F (LS (SW 2618 0 1 0 0 [0,1,2,3,4,5,6,7])) t25) rfl (checkSigmaMove_freeze_of rfl rfl t25_ok)

private def st_1938 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def h36 : HereWit := (DF 0)
private theorem h36_ok : checkHereWit certSigmaS10Tbl st_1938 0 [F] h36 = true := rfl
private def t37 : ShortTree := (PR 0 0)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_1938 0 F [F,F] t37 = true := rfl
private def h39 : HereWit := (DF 0)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_1938 0 [T,F] h39 = true := rfl
private def t40 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_1938 0 F [F,T,F] t40 = true := rfl
private def t41 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 2621 1 0 0 0 [0,1,2,3,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_1938 0 F [T,T,F] t41 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_1938 0 F [T,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t35 : ShortTree := SN (some h36) t37 t38
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_1938 0 F [F] t35 = true := checkShortTree_node_of h36_ok t37_ok t38_ok
private def t42 : ShortTree := (PR 0 0)
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_1938 0 F [T] t42 = true := rfl
private def t34 : ShortTree := SN none t35 t42
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1938 0 F [] t34 = true := checkShortTree_node_of rfl t35_ok t42_ok
private theorem st_1938_ok : ∃ st mv, certSigmaS10Tbl.get 1938 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1938) (mv := MF 0 F (LS (SW 2620 0 1 0 0 [0,1,2,3,4,5,6,7])) t34) rfl (checkSigmaMove_freeze_of rfl rfl t34_ok)

private def st_1939 : SState := (SS [(SF [0] [] [T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F] [F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F]] [] [F])] 1)
private def lst_1939 : SState := ⟨st_1939.frags, setBit4 st_1939.lmask 2⟩
private def d43_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d43_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1939 A0 0 F 4 d43_tl = true := rfl
private def d44_tl : List DesubTree := [(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d44_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1939 (A0.setP 0 3) 0 T 6 d44_tl = true := rfl
private def d45 : DesubTree := (DL 0)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl lst_1939 ((A0.setP 0 3).setS 0 5) d45 = true := rfl
private def d44_l5 : List DesubTree := d45 :: d44_tl
private theorem d44_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1939 (A0.setP 0 3) 0 T 5 d44_l5 = true := checkDesubChildren_cons_of d45_ok d44_tl_ok
private def d46 : DesubTree := (DL 0)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl lst_1939 ((A0.setP 0 3).setS 0 4) d46 = true := rfl
private def d44_l4 : List DesubTree := d46 :: d44_l5
private theorem d44_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1939 (A0.setP 0 3) 0 T 4 d44_l4 = true := checkDesubChildren_cons_of d46_ok d44_l5_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl lst_1939 ((A0.setP 0 3).setS 0 3) d47 = true := rfl
private def d44_l3 : List DesubTree := d47 :: d44_l4
private theorem d44_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1939 (A0.setP 0 3) 0 T 3 d44_l3 = true := checkDesubChildren_cons_of d47_ok d44_l4_ok
private def d48 : DesubTree := (DL 0)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl lst_1939 ((A0.setP 0 3).setS 0 2) d48 = true := rfl
private def d44_l2 : List DesubTree := d48 :: d44_l3
private theorem d44_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1939 (A0.setP 0 3) 0 T 2 d44_l2 = true := checkDesubChildren_cons_of d48_ok d44_l3_ok
private def d49 : DesubTree := (DL 0)
private theorem d49_ok : checkDesubTree certSigmaS10Tbl lst_1939 ((A0.setP 0 3).setS 0 1) d49 = true := rfl
private def d44_l1 : List DesubTree := d49 :: d44_l2
private theorem d44_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1939 (A0.setP 0 3) 0 T 1 d44_l1 = true := checkDesubChildren_cons_of d49_ok d44_l2_ok
private def d50 : DesubTree := (DL 0)
private theorem d50_ok : checkDesubTree certSigmaS10Tbl lst_1939 ((A0.setP 0 3).setS 0 0) d50 = true := rfl
private def d44_l0 : List DesubTree := d50 :: d44_l1
private theorem d44_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1939 (A0.setP 0 3) 0 T 0 d44_l0 = true := checkDesubChildren_cons_of d50_ok d44_l1_ok
private def d44 : DesubTree := BS 0 d44_l0
private theorem d44_ok : checkDesubTree certSigmaS10Tbl lst_1939 (A0.setP 0 3) d44 = true := checkDesubTree_branchS_of rfl d44_l0_ok
private def d43_l3 : List DesubTree := d44 :: d43_tl
private theorem d43_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1939 A0 0 F 3 d43_l3 = true := checkDesubChildren_cons_of d44_ok d43_tl_ok
private def d51 : DesubTree := (DR 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl lst_1939 (A0.setP 0 2) d51 = true := rfl
private def d43_l2 : List DesubTree := d51 :: d43_l3
private theorem d43_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1939 A0 0 F 2 d43_l2 = true := checkDesubChildren_cons_of d51_ok d43_l3_ok
private def d52 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)])
private theorem d52_ok : checkDesubTree certSigmaS10Tbl lst_1939 (A0.setP 0 1) d52 = true := rfl
private def d43_l1 : List DesubTree := d52 :: d43_l2
private theorem d43_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1939 A0 0 F 1 d43_l1 = true := checkDesubChildren_cons_of d52_ok d43_l2_ok
private def d53 : DesubTree := (DR 0)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl lst_1939 (A0.setP 0 0) d53 = true := rfl
private def d43_l0 : List DesubTree := d53 :: d43_l1
private theorem d43_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1939 A0 0 F 0 d43_l0 = true := checkDesubChildren_cons_of d53_ok d43_l1_ok
private def d43 : DesubTree := BP 0 d43_l0
private theorem d43_ok : checkDesubTree certSigmaS10Tbl lst_1939 A0 d43 = true := checkDesubTree_branchP_of rfl d43_l0_ok
private def t55 : ShortTree := (PL 7 0)
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [F] t55 = true := rfl
private def h57 : HereWit := (HS (SW 3875 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h57_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T] h57 = true := rfl
private def h59 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h59_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T,F] h59 = true := rfl
private def h61 : HereWit := (DF 3)
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T,F,F] h61 = true := rfl
private def t62 : ShortTree := PF
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,F] t62 = true := rfl
private def h64 : HereWit := (DF 9)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T,F,F,T] h64 = true := rfl
private def h66 : HereWit := (DF 3)
private theorem h66_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T,F,F,T,F] h66 = true := rfl
private def t67 : ShortTree := (PL 3 1)
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,F] t67 = true := rfl
private def h69 : HereWit := (DF 3)
private theorem h69_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T,F,F,T,F,T] h69 = true := rfl
private def t70 : ShortTree := PF
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,T,F] t70 = true := rfl
private def h72 : HereWit := (DF 7)
private theorem h72_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T,F,F,T,F,T,T] h72 = true := rfl
private def h74 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h74_ok : checkHereWit certSigmaS10Tbl st_1939 2 [T,F,F,T,F,T,T,F] h74 = true := rfl
private def t75 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) (SN (some (DF 7)) (SL (DF 7)) PF)))
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,T,T,F,F] t75 = true := rfl
private def t76 : ShortTree := PF
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,T,T,F,T] t76 = true := rfl
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,T,T,F] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def t77 : ShortTree := PF
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,T,T,T] t77 = true := rfl
private def t71 : ShortTree := SN (some h72) t73 t77
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,T,T] t71 = true := checkShortTree_node_of h72_ok t73_ok t77_ok
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F,T] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t78 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T,T] t78 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t78
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F,T] t63 = true := checkShortTree_node_of h64_ok t65_ok t78_ok
private def t60 : ShortTree := SN (some h61) t62 t63
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,F] t60 = true := checkShortTree_node_of h61_ok t62_ok t63_ok
private def t79 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 9)) PF)) PF) PF))) PF) PF))
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F,T] t79 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t79
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,F] t58 = true := checkShortTree_node_of h59_ok t60_ok t79_ok
private def t80 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 9)) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T,T] t80 = true := rfl
private def t56 : ShortTree := SN (some h57) t58 t80
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [T] t56 = true := checkShortTree_node_of h57_ok t58_ok t80_ok
private def t54 : ShortTree := SN none t55 t56
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1939 2 T [] t54 = true := checkShortTree_node_of rfl t55_ok t56_ok
private theorem st_1939_ok : ∃ st mv, certSigmaS10Tbl.get 1939 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1939) (mv := MF 2 T (LD d43) t54) rfl (checkSigmaMove_freeze_of rfl d43_ok t54_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1940 sl1 = true := rfl

private def st_1942 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F]] [] [F])] 1)
private def t82 : ShortTree := (PL 7 0)
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [F] t82 = true := rfl
private def h84 : HereWit := (HS (SW 3876 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h84_ok : checkHereWit certSigmaS10Tbl st_1942 2 [T] h84 = true := rfl
private def h86 : HereWit := (DF 7)
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_1942 2 [T,F] h86 = true := rfl
private def h88 : HereWit := (DF 3)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_1942 2 [T,F,F] h88 = true := rfl
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,F] t89 = true := rfl
private def h91 : HereWit := (DF 7)
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_1942 2 [T,F,F,T] h91 = true := rfl
private def h93 : HereWit := (DF 3)
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_1942 2 [T,F,F,T,F] h93 = true := rfl
private def t94 : ShortTree := (PL 3 1)
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,T,F,F] t94 = true := rfl
private def h96 : HereWit := (DF 3)
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_1942 2 [T,F,F,T,F,T] h96 = true := rfl
private def t97 : ShortTree := PF
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,T,F,T,F] t97 = true := rfl
private def t98 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,T,F,T,T] t98 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,T,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,T,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t99 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,T,T] t99 = true := rfl
private def t90 : ShortTree := SN (some h91) t92 t99
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F,T] t90 = true := checkShortTree_node_of h91_ok t92_ok t99_ok
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def t100 : ShortTree := (PL 9 1)
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F,T] t100 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t100
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t100_ok
private def t101 : ShortTree := (PL 9 1)
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T,T] t101 = true := rfl
private def t83 : ShortTree := SN (some h84) t85 t101
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [T] t83 = true := checkShortTree_node_of h84_ok t85_ok t101_ok
private def t81 : ShortTree := SN none t82 t83
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_1942 2 T [] t81 = true := checkShortTree_node_of rfl t82_ok t83_ok
private theorem st_1942_ok : ∃ st mv, certSigmaS10Tbl.get 1942 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1942) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t81) rfl (checkSigmaMove_freeze_of rfl rfl t81_ok)

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1943 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 2 T (LS (SW 2622 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 9 1))) PF) PF))) (PL 9 1))) (PL 7 0)) (PL 7 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1945 sl3 = true := rfl

private def st_1946 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F]] [] [F])] 1)
private def t102 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_1946 1 T [] t102 = true := rfl
private theorem st_1946_ok : ∃ st mv, certSigmaS10Tbl.get 1946 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1946) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t102) rfl (checkSigmaMove_freeze_of rfl rfl t102_ok)

private def st_1947 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [F])] 1)
private def t103 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_1947 1 T [] t103 = true := rfl
private theorem st_1947_ok : ∃ st mv, certSigmaS10Tbl.get 1947 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1947) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t103) rfl (checkSigmaMove_freeze_of rfl rfl t103_ok)

private def st_1948 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [F])] 1)
private def t104 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_1948 1 T [] t104 = true := rfl
private theorem st_1948_ok : ∃ st mv, certSigmaS10Tbl.get 1948 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1948) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t104) rfl (checkSigmaMove_freeze_of rfl rfl t104_ok)

private def st_1949 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [] [F])] 1)
private def t106 : ShortTree := (PR 4 0)
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [F] t106 = true := rfl
private def h108 : HereWit := (DF 4)
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_1949 1 [T] h108 = true := rfl
private def h110 : HereWit := (DF 4)
private theorem h110_ok : checkHereWit certSigmaS10Tbl st_1949 1 [F,T] h110 = true := rfl
private def h112 : HereWit := (DF 2)
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_1949 1 [F,F,T] h112 = true := rfl
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [F,F,F,T] t113 = true := rfl
private def h115 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_1949 1 [T,F,F,T] h115 = true := rfl
private def t116 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [F,T,F,F,T] t116 = true := rfl
private def t117 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [T,T,F,F,T] t117 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [T,F,F,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t111 : ShortTree := SN (some h112) t113 t114
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [F,F,T] t111 = true := checkShortTree_node_of h112_ok t113_ok t114_ok
private def t118 : ShortTree := (PR 2 2)
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [T,F,T] t118 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t118
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [F,T] t109 = true := checkShortTree_node_of h110_ok t111_ok t118_ok
private def t119 : ShortTree := (PR 4 0)
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [T,T] t119 = true := rfl
private def t107 : ShortTree := SN (some h108) t109 t119
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [T] t107 = true := checkShortTree_node_of h108_ok t109_ok t119_ok
private def t105 : ShortTree := SN none t106 t107
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_1949 1 F [] t105 = true := checkShortTree_node_of rfl t106_ok t107_ok
private theorem st_1949_ok : ∃ st mv, certSigmaS10Tbl.get 1949 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1949) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t105) rfl (checkSigmaMove_freeze_of rfl rfl t105_ok)

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1950 sl4 = true := rfl

private def st_1952 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 1)
private def t121 : ShortTree := (PL 4 0)
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [F] t121 = true := rfl
private def h123 : HereWit := (DF 4)
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_1952 1 [T] h123 = true := rfl
private def h125 : HereWit := (HD (BP 0 [(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h125_ok : checkHereWit certSigmaS10Tbl st_1952 1 [T,F] h125 = true := rfl
private def h127 : HereWit := (DF 2)
private theorem h127_ok : checkHereWit certSigmaS10Tbl st_1952 1 [T,F,F] h127 = true := rfl
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,F,F,F] t128 = true := rfl
private def h130 : HereWit := (DF 4)
private theorem h130_ok : checkHereWit certSigmaS10Tbl st_1952 1 [T,F,F,T] h130 = true := rfl
private def t131 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,F,F,T,F] t131 = true := rfl
private def t132 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,F,F,T,T] t132 = true := rfl
private def t129 : ShortTree := SN (some h130) t131 t132
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,F,F,T] t129 = true := checkShortTree_node_of h130_ok t131_ok t132_ok
private def t126 : ShortTree := SN (some h127) t128 t129
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,F,F] t126 = true := checkShortTree_node_of h127_ok t128_ok t129_ok
private def t133 : ShortTree := (PL 4 0)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,F,T] t133 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t133
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,F] t124 = true := checkShortTree_node_of h125_ok t126_ok t133_ok
private def t134 : ShortTree := (PL 4 0)
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T,T] t134 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t134
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [T] t122 = true := checkShortTree_node_of h123_ok t124_ok t134_ok
private def t120 : ShortTree := SN none t121 t122
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_1952 1 T [] t120 = true := checkShortTree_node_of rfl t121_ok t122_ok
private theorem st_1952_ok : ∃ st mv, certSigmaS10Tbl.get 1952 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1952) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t120) rfl (checkSigmaMove_freeze_of rfl rfl t120_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1953 sl5 = true := rfl

private def st_1954 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 1)
private def t136 : ShortTree := (PL 4 0)
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [F] t136 = true := rfl
private def h138 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_1954 1 [T] h138 = true := rfl
private def h140 : HereWit := (DF 4)
private theorem h140_ok : checkHereWit certSigmaS10Tbl st_1954 1 [T,F] h140 = true := rfl
private def h142 : HereWit := (DF 2)
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_1954 1 [T,F,F] h142 = true := rfl
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,F,F,F] t143 = true := rfl
private def h145 : HereWit := (DF 4)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1954 1 [T,F,F,T] h145 = true := rfl
private def t146 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,F,F,T,F] t146 = true := rfl
private def t147 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,F,F,T,T] t147 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,F,F,T] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t141 : ShortTree := SN (some h142) t143 t144
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,F,F] t141 = true := checkShortTree_node_of h142_ok t143_ok t144_ok
private def t148 : ShortTree := (PL 4 0)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,F,T] t148 = true := rfl
private def t139 : ShortTree := SN (some h140) t141 t148
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,F] t139 = true := checkShortTree_node_of h140_ok t141_ok t148_ok
private def t149 : ShortTree := (PL 4 0)
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T,T] t149 = true := rfl
private def t137 : ShortTree := SN (some h138) t139 t149
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [T] t137 = true := checkShortTree_node_of h138_ok t139_ok t149_ok
private def t135 : ShortTree := SN none t136 t137
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_1954 1 T [] t135 = true := checkShortTree_node_of rfl t136_ok t137_ok
private theorem st_1954_ok : ∃ st mv, certSigmaS10Tbl.get 1954 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1954) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t135) rfl (checkSigmaMove_freeze_of rfl rfl t135_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1955 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 F (LS (SW 2623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1957 sl7 = true := rfl

private def st_1958 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F]] [] [F])] 1)
private def h152 : HereWit := (DF 2)
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_1958 1 [F] h152 = true := rfl
private def t153 : ShortTree := (PR 2 2)
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1958 1 F [F,F] t153 = true := rfl
private def h155 : HereWit := (DF 4)
private theorem h155_ok : checkHereWit certSigmaS10Tbl st_1958 1 [T,F] h155 = true := rfl
private def t156 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 2625 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 2616 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF))) (PR 2 2)) PF))) PF)
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1958 1 F [F,T,F] t156 = true := rfl
private def t157 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2626 0 2 0 0 [0,4,1,2,3,6,5,8,7]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_1958 1 F [T,T,F] t157 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t157
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_1958 1 F [T,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t157_ok
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1958 1 F [F] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t158 : ShortTree := (PR 4 0)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1958 1 F [T] t158 = true := rfl
private def t150 : ShortTree := SN none t151 t158
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_1958 1 F [] t150 = true := checkShortTree_node_of rfl t151_ok t158_ok
private theorem st_1958_ok : ∃ st mv, certSigmaS10Tbl.get 1958 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1958) (mv := MF 1 F (LS (SW 2624 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t150) rfl (checkSigmaMove_freeze_of rfl rfl t150_ok)

private def st_1959 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def h161 : HereWit := (DF 3)
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_1959 1 [F] h161 = true := rfl
private def t162 : ShortTree := (PR 3 2)
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_1959 1 F [F,F] t162 = true := rfl
private def h164 : HereWit := (DF 4)
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_1959 1 [T,F] h164 = true := rfl
private def t165 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2628 0 0 0 0 [0,4,1,2,3])))) PF))) (PR 3 2)) PF))) PF)
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_1959 1 F [F,T,F] t165 = true := rfl
private def t166 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_1959 1 F [T,T,F] t166 = true := rfl
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1959 1 F [T,F] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_1959 1 F [F] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t167 : ShortTree := (PR 4 0)
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_1959 1 F [T] t167 = true := rfl
private def t159 : ShortTree := SN none t160 t167
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1959 1 F [] t159 = true := checkShortTree_node_of rfl t160_ok t167_ok
private theorem st_1959_ok : ∃ st mv, certSigmaS10Tbl.get 1959 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1959) (mv := MF 1 F (LS (SW 2627 1 0 0 0 [4,5,7,6,0,1,3,2])) t159) rfl (checkSigmaMove_freeze_of rfl rfl t159_ok)

private def st_1960 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F]] [] [F])] 1)
private def t169 : ShortTree := (PL 7 0)
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [F] t169 = true := rfl
private def h171 : HereWit := (DF 7)
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T] h171 = true := rfl
private def h173 : HereWit := (DF 7)
private theorem h173_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,F] h173 = true := rfl
private def t174 : ShortTree := (PL 7 0)
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,F] t174 = true := rfl
private def h176 : HereWit := (DF 3)
private theorem h176_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,F,T] h176 = true := rfl
private def t177 : ShortTree := PF
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,T,F] t177 = true := rfl
private def h179 : HereWit := (DF 7)
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,F,T,T] h179 = true := rfl
private def h181 : HereWit := (DF 7)
private theorem h181_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,F,T,T,F] h181 = true := rfl
private def t182 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)) PF) PF)))
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,T,T,F,F] t182 = true := rfl
private def t183 : ShortTree := PF
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,T,T,F,T] t183 = true := rfl
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,T,T,F] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t184 : ShortTree := PF
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,T,T,T] t184 = true := rfl
private def t178 : ShortTree := SN (some h179) t180 t184
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,T,T] t178 = true := checkShortTree_node_of h179_ok t180_ok t184_ok
private def t175 : ShortTree := SN (some h176) t177 t178
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F,T] t175 = true := checkShortTree_node_of h176_ok t177_ok t178_ok
private def t172 : ShortTree := SN (some h173) t174 t175
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,F] t172 = true := checkShortTree_node_of h173_ok t174_ok t175_ok
private def h186 : HereWit := (DF 7)
private theorem h186_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,T] h186 = true := rfl
private def h188 : HereWit := (DF 7)
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,T,F] h188 = true := rfl
private def h190 : HereWit := (DF 3)
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,T,F,F] h190 = true := rfl
private def t191 : ShortTree := PF
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,F] t191 = true := rfl
private def h193 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h193_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,T,F,F,T] h193 = true := rfl
private def h195 : HereWit := (DF 7)
private theorem h195_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,T,F,F,T,F] h195 = true := rfl
private def h197 : HereWit := (DF 3)
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,T,F,F,T,F,F] h197 = true := rfl
private def t198 : ShortTree := PF
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,F,F,F] t198 = true := rfl
private def h200 : HereWit := (DF 7)
private theorem h200_ok : checkHereWit certSigmaS10Tbl st_1960 2 [T,T,F,F,T,F,F,T] h200 = true := rfl
private def t201 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)))
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,F,F,T,F] t201 = true := rfl
private def t202 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,F,F,T,T] t202 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,F,F,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,F,F] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def t203 : ShortTree := (PL 7 0)
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,F,T] t203 = true := rfl
private def t194 : ShortTree := SN (some h195) t196 t203
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,F] t194 = true := checkShortTree_node_of h195_ok t196_ok t203_ok
private def t204 : ShortTree := (PL 7 0)
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T,T] t204 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t204
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F,T] t192 = true := checkShortTree_node_of h193_ok t194_ok t204_ok
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,F] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t205 : ShortTree := PF
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F,T] t205 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t205
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,F] t187 = true := checkShortTree_node_of h188_ok t189_ok t205_ok
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T,T] t206 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t206
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T,T] t185 = true := checkShortTree_node_of h186_ok t187_ok t206_ok
private def t170 : ShortTree := SN (some h171) t172 t185
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [T] t170 = true := checkShortTree_node_of h171_ok t172_ok t185_ok
private def t168 : ShortTree := SN none t169 t170
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1960 2 T [] t168 = true := checkShortTree_node_of rfl t169_ok t170_ok
private theorem st_1960_ok : ∃ st mv, certSigmaS10Tbl.get 1960 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1960) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t168) rfl (checkSigmaMove_freeze_of rfl rfl t168_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1961 sl8 = true := rfl

private def st_1964 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def h209 : HereWit := (DF 3)
private theorem h209_ok : checkHereWit certSigmaS10Tbl st_1964 2 [F] h209 = true := rfl
private def t210 : ShortTree := (PR 3 2)
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [F,F] t210 = true := rfl
private def h212 : HereWit := (DF 7)
private theorem h212_ok : checkHereWit certSigmaS10Tbl st_1964 2 [T,F] h212 = true := rfl
private def t213 : ShortTree := (PR 7 0)
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [F,T,F] t213 = true := rfl
private def h215 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0)]))
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_1964 2 [T,T,F] h215 = true := rfl
private def h217 : HereWit := (DF 7)
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_1964 2 [F,T,T,F] h217 = true := rfl
private def h219 : HereWit := (DF 3)
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_1964 2 [F,F,T,T,F] h219 = true := rfl
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [F,F,F,T,T,F] t220 = true := rfl
private def h222 : HereWit := (DF 7)
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_1964 2 [T,F,F,T,T,F] h222 = true := rfl
private def t223 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [F,T,F,F,T,T,F] t223 = true := rfl
private def t224 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [T,T,F,F,T,T,F] t224 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [T,F,F,T,T,F] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [F,F,T,T,F] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def t225 : ShortTree := (PR 7 0)
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [T,F,T,T,F] t225 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t225
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [F,T,T,F] t216 = true := checkShortTree_node_of h217_ok t218_ok t225_ok
private def t226 : ShortTree := PF
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [T,T,T,F] t226 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t226
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [T,T,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t226_ok
private def t211 : ShortTree := SN (some h212) t213 t214
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [T,F] t211 = true := checkShortTree_node_of h212_ok t213_ok t214_ok
private def t208 : ShortTree := SN (some h209) t210 t211
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [F] t208 = true := checkShortTree_node_of h209_ok t210_ok t211_ok
private def t227 : ShortTree := (PR 7 0)
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [T] t227 = true := rfl
private def t207 : ShortTree := SN none t208 t227
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_1964 2 F [] t207 = true := checkShortTree_node_of rfl t208_ok t227_ok
private theorem st_1964_ok : ∃ st mv, certSigmaS10Tbl.get 1964 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1964) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0)])) t207) rfl (checkSigmaMove_freeze_of rfl rfl t207_ok)

private def st_1965 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def t229 : ShortTree := (PR 7 0)
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [F] t229 = true := rfl
private def h231 : HereWit := (DF 7)
private theorem h231_ok : checkHereWit certSigmaS10Tbl st_1965 2 [T] h231 = true := rfl
private def t232 : ShortTree := (PR 7 0)
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [F,T] t232 = true := rfl
private def h234 : HereWit := (DF 7)
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_1965 2 [T,T] h234 = true := rfl
private def h236 : HereWit := (DF 7)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_1965 2 [F,T,T] h236 = true := rfl
private def h238 : HereWit := (DF 3)
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_1965 2 [F,F,T,T] h238 = true := rfl
private def t239 : ShortTree := PF
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [F,F,F,T,T] t239 = true := rfl
private def h241 : HereWit := (DF 7)
private theorem h241_ok : checkHereWit certSigmaS10Tbl st_1965 2 [T,F,F,T,T] h241 = true := rfl
private def t242 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [F,T,F,F,T,T] t242 = true := rfl
private def t243 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [T,T,F,F,T,T] t243 = true := rfl
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [T,F,F,T,T] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [F,F,T,T] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def t244 : ShortTree := (PR 7 0)
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [T,F,T,T] t244 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t244
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [F,T,T] t235 = true := checkShortTree_node_of h236_ok t237_ok t244_ok
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [T,T,T] t245 = true := rfl
private def t233 : ShortTree := SN (some h234) t235 t245
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [T,T] t233 = true := checkShortTree_node_of h234_ok t235_ok t245_ok
private def t230 : ShortTree := SN (some h231) t232 t233
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [T] t230 = true := checkShortTree_node_of h231_ok t232_ok t233_ok
private def t228 : ShortTree := SN none t229 t230
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1965 2 F [] t228 = true := checkShortTree_node_of rfl t229_ok t230_ok
private theorem st_1965_ok : ∃ st mv, certSigmaS10Tbl.get 1965 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1965) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0)])) t228) rfl (checkSigmaMove_freeze_of rfl rfl t228_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1966 sl9 = true := rfl

private def st_1967 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def h248 : HereWit := (DF 3)
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_1967 2 [F] h248 = true := rfl
private def t249 : ShortTree := (PR 3 2)
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1967 2 F [F,F] t249 = true := rfl
private def h251 : HereWit := (DF 7)
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_1967 2 [T,F] h251 = true := rfl
private def t252 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2630 0 1 0 0 [0,3,1,2,7,4,5,6])))) PF))) (PR 3 2)) PF))) PF)
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_1967 2 F [F,T,F] t252 = true := rfl
private def t253 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2631 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_1967 2 F [T,T,F] t253 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_1967 2 F [T,F] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_1967 2 F [F] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t254 : ShortTree := (PR 7 0)
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_1967 2 F [T] t254 = true := rfl
private def t246 : ShortTree := SN none t247 t254
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1967 2 F [] t246 = true := checkShortTree_node_of rfl t247_ok t254_ok
private theorem st_1967_ok : ∃ st mv, certSigmaS10Tbl.get 1967 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1967) (mv := MF 2 F (LS (SW 2629 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t246) rfl (checkSigmaMove_freeze_of rfl rfl t246_ok)

private def st_1968 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def t256 : ShortTree := (PR 4 0)
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1968 1 F [F] t256 = true := rfl
private def h258 : HereWit := (DF 4)
private theorem h258_ok : checkHereWit certSigmaS10Tbl st_1968 1 [T] h258 = true := rfl
private def h260 : HereWit := (DF 4)
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_1968 1 [F,T] h260 = true := rfl
private def t261 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0)))
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1968 1 F [F,F,T] t261 = true := rfl
private def t262 : ShortTree := (PR 2 2)
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_1968 1 F [T,F,T] t262 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t262
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1968 1 F [F,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t262_ok
private def t263 : ShortTree := (PR 4 0)
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_1968 1 F [T,T] t263 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t263
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_1968 1 F [T] t257 = true := checkShortTree_node_of h258_ok t259_ok t263_ok
private def t255 : ShortTree := SN none t256 t257
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_1968 1 F [] t255 = true := checkShortTree_node_of rfl t256_ok t257_ok
private theorem st_1968_ok : ∃ st mv, certSigmaS10Tbl.get 1968 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1968) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t255) rfl (checkSigmaMove_freeze_of rfl rfl t255_ok)

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1969 sl10 = true := rfl

private def st_1970 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def t265 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 2633 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF) (PR 4 0)))
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_1970 1 F [F] t265 = true := rfl
private def t266 : ShortTree := (PR 4 0)
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_1970 1 F [T] t266 = true := rfl
private def t264 : ShortTree := SN none t265 t266
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_1970 1 F [] t264 = true := checkShortTree_node_of rfl t265_ok t266_ok
private theorem st_1970_ok : ∃ st mv, certSigmaS10Tbl.get 1970 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1970) (mv := MF 1 F (LS (SW 2632 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t264) rfl (checkSigmaMove_freeze_of rfl rfl t264_ok)

private def st_1971 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 1)
private def t268 : ShortTree := (PL 4 0)
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [F] t268 = true := rfl
private def h270 : HereWit := (DF 4)
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_1971 1 [T] h270 = true := rfl
private def t271 : ShortTree := (PL 4 0)
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,F] t271 = true := rfl
private def h273 : HereWit := (DF 4)
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_1971 1 [T,T] h273 = true := rfl
private def h275 : HereWit := (DF 4)
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_1971 1 [T,T,F] h275 = true := rfl
private def h277 : HereWit := (DF 2)
private theorem h277_ok : checkHereWit certSigmaS10Tbl st_1971 1 [T,T,F,F] h277 = true := rfl
private def t278 : ShortTree := PF
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,F,F,F] t278 = true := rfl
private def h280 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)]))
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_1971 1 [T,T,F,F,T] h280 = true := rfl
private def t281 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)])))) PF) PF))) (PL 4 0))
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,F,F,T,F] t281 = true := rfl
private def t282 : ShortTree := (PL 4 0)
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,F,F,T,T] t282 = true := rfl
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,F,F,T] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,F,F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t283 : ShortTree := PF
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,F,T] t283 = true := rfl
private def t274 : ShortTree := SN (some h275) t276 t283
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,F] t274 = true := checkShortTree_node_of h275_ok t276_ok t283_ok
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T,T] t284 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t284
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t284_ok
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [T] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def t267 : ShortTree := SN none t268 t269
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1971 1 T [] t267 = true := checkShortTree_node_of rfl t268_ok t269_ok
private theorem st_1971_ok : ∃ st mv, certSigmaS10Tbl.get 1971 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1971) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t267) rfl (checkSigmaMove_freeze_of rfl rfl t267_ok)

private def sl11 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) (PR 0 0)) (PR 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1972 sl11 = true := rfl

private def st_1974 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F] [F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 1)
private def lst_1974 : SState := ⟨st_1974.frags, setBit4 st_1974.lmask 2⟩
private def d285_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]
private theorem d285_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1974 A0 0 F 2 d285_tl = true := rfl
private def d286 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)])
private theorem d286_ok : checkDesubTree certSigmaS10Tbl lst_1974 (A0.setP 0 1) d286 = true := rfl
private def d285_l1 : List DesubTree := d286 :: d285_tl
private theorem d285_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1974 A0 0 F 1 d285_l1 = true := checkDesubChildren_cons_of d286_ok d285_tl_ok
private def d287 : DesubTree := (DR 0)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl lst_1974 (A0.setP 0 0) d287 = true := rfl
private def d285_l0 : List DesubTree := d287 :: d285_l1
private theorem d285_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1974 A0 0 F 0 d285_l0 = true := checkDesubChildren_cons_of d287_ok d285_l1_ok
private def d285 : DesubTree := BP 0 d285_l0
private theorem d285_ok : checkDesubTree certSigmaS10Tbl lst_1974 A0 d285 = true := checkDesubTree_branchP_of rfl d285_l0_ok
private def h290 : HereWit := (DF 3)
private theorem h290_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F] h290 = true := rfl
private def t291 : ShortTree := (PR 3 2)
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F] t291 = true := rfl
private def h293 : HereWit := (DF 7)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_1974 2 [T,F] h293 = true := rfl
private def h295 : HereWit := (DF 9)
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F,T,F] h295 = true := rfl
private def h297 : HereWit := (DF 3)
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F,F,T,F] h297 = true := rfl
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F,F,T,F] t298 = true := rfl
private def h300 : HereWit := (DF 3)
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_1974 2 [T,F,F,T,F] h300 = true := rfl
private def t301 : ShortTree := (PR 3 2)
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,T,F,F,T,F] t301 = true := rfl
private def h303 : HereWit := (DF 7)
private theorem h303_ok : checkHereWit certSigmaS10Tbl st_1974 2 [T,T,F,F,T,F] h303 = true := rfl
private def h305 : HereWit := (DF 9)
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F,T,T,F,F,T,F] h305 = true := rfl
private def h307 : HereWit := (DF 3)
private theorem h307_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F,F,T,T,F,F,T,F] h307 = true := rfl
private def t308 : ShortTree := PF
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F,F,T,T,F,F,T,F] t308 = true := rfl
private def h310 : HereWit := (DF 7)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_1974 2 [T,F,F,T,T,F,F,T,F] h310 = true := rfl
private def t311 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) PF)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,T,F,F,T,T,F,F,T,F] t311 = true := rfl
private def t312 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))) (SN (some (DF 3)) PF (SL (DF 7))) PF)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,T,F,F,T,T,F,F,T,F] t312 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t312
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F,F,T,T,F,F,T,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t312_ok
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F,T,T,F,F,T,F] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t313 : ShortTree := (PR 3 2)
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F,T,T,F,F,T,F] t313 = true := rfl
private def t304 : ShortTree := SN (some h305) t306 t313
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,T,T,F,F,T,F] t304 = true := checkShortTree_node_of h305_ok t306_ok t313_ok
private def t314 : ShortTree := PF
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,T,T,F,F,T,F] t314 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t314
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,T,F,F,T,F] t302 = true := checkShortTree_node_of h303_ok t304_ok t314_ok
private def t299 : ShortTree := SN (some h300) t301 t302
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F,F,T,F] t299 = true := checkShortTree_node_of h300_ok t301_ok t302_ok
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F,T,F] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F,T,F] t315 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t315
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,T,F] t294 = true := checkShortTree_node_of h295_ok t296_ok t315_ok
private def h317 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_1974 2 [T,T,F] h317 = true := rfl
private def h319 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h319_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F,T,T,F] h319 = true := rfl
private def h321 : HereWit := (DF 3)
private theorem h321_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F,F,T,T,F] h321 = true := rfl
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F,F,T,T,F] t322 = true := rfl
private def h324 : HereWit := (DF 7)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_1974 2 [T,F,F,T,T,F] h324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 3)) PF) PF))) PF)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,T,F,F,T,T,F] t325 = true := rfl
private def h327 : HereWit := (DF 9)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_1974 2 [T,T,F,F,T,T,F] h327 = true := rfl
private def h329 : HereWit := (DF 3)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_1974 2 [F,T,T,F,F,T,T,F] h329 = true := rfl
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F,T,T,F,F,T,T,F] t330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F,T,T,F,F,T,T,F] t331 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,T,T,F,F,T,T,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,T,T,F,F,T,T,F] t332 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t332
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,T,F,F,T,T,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t332_ok
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F,F,T,T,F] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t320 : ShortTree := SN (some h321) t322 t323
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,F,T,T,F] t320 = true := checkShortTree_node_of h321_ok t322_ok t323_ok
private def t333 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) (PR 7 0))) PF) PF)
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F,T,T,F] t333 = true := rfl
private def t318 : ShortTree := SN (some h319) t320 t333
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F,T,T,F] t318 = true := checkShortTree_node_of h319_ok t320_ok t333_ok
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,T,T,F] t334 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t334
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,T,F] t316 = true := checkShortTree_node_of h317_ok t318_ok t334_ok
private def t292 : ShortTree := SN (some h293) t294 t316
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T,F] t292 = true := checkShortTree_node_of h293_ok t294_ok t316_ok
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [F] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def t335 : ShortTree := (PR 7 0)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [T] t335 = true := rfl
private def t288 : ShortTree := SN none t289 t335
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1974 2 F [] t288 = true := checkShortTree_node_of rfl t289_ok t335_ok
private theorem st_1974_ok : ∃ st mv, certSigmaS10Tbl.get 1974 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1974) (mv := MF 2 F (LD d285) t288) rfl (checkSigmaMove_freeze_of rfl d285_ok t288_ok)

private def st_1975 : SState := (SS [(SF [0] [] [F,T,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F] [F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F]] [] [F])] 1)
private def lst_1975 : SState := ⟨st_1975.frags, setBit4 st_1975.lmask 2⟩
private def d336_tl : List DesubTree := [(DR 0),(DR 0)]
private theorem d336_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 7 d336_tl = true := rfl
private def d337_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d337_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1975 (A0.setP 0 6) 0 T 4 d337_tl = true := rfl
private def d338 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d338_ok : checkDesubTree certSigmaS10Tbl lst_1975 ((A0.setP 0 6).setS 0 3) d338 = true := rfl
private def d337_l3 : List DesubTree := d338 :: d337_tl
private theorem d337_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1975 (A0.setP 0 6) 0 T 3 d337_l3 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d339 : DesubTree := (DL 0)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl lst_1975 ((A0.setP 0 6).setS 0 2) d339 = true := rfl
private def d337_l2 : List DesubTree := d339 :: d337_l3
private theorem d337_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1975 (A0.setP 0 6) 0 T 2 d337_l2 = true := checkDesubChildren_cons_of d339_ok d337_l3_ok
private def d340 : DesubTree := (DL 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl lst_1975 ((A0.setP 0 6).setS 0 1) d340 = true := rfl
private def d337_l1 : List DesubTree := d340 :: d337_l2
private theorem d337_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1975 (A0.setP 0 6) 0 T 1 d337_l1 = true := checkDesubChildren_cons_of d340_ok d337_l2_ok
private def d341 : DesubTree := (DL 0)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl lst_1975 ((A0.setP 0 6).setS 0 0) d341 = true := rfl
private def d337_l0 : List DesubTree := d341 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1975 (A0.setP 0 6) 0 T 0 d337_l0 = true := checkDesubChildren_cons_of d341_ok d337_l1_ok
private def d337 : DesubTree := BS 0 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS10Tbl lst_1975 (A0.setP 0 6) d337 = true := checkDesubTree_branchS_of rfl d337_l0_ok
private def d336_l6 : List DesubTree := d337 :: d336_tl
private theorem d336_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 6 d336_l6 = true := checkDesubChildren_cons_of d337_ok d336_tl_ok
private def d342 : DesubTree := (DR 0)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl lst_1975 (A0.setP 0 5) d342 = true := rfl
private def d336_l5 : List DesubTree := d342 :: d336_l6
private theorem d336_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 5 d336_l5 = true := checkDesubChildren_cons_of d342_ok d336_l6_ok
private def d343 : DesubTree := (DR 0)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl lst_1975 (A0.setP 0 4) d343 = true := rfl
private def d336_l4 : List DesubTree := d343 :: d336_l5
private theorem d336_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 4 d336_l4 = true := checkDesubChildren_cons_of d343_ok d336_l5_ok
private def d344 : DesubTree := (DR 0)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl lst_1975 (A0.setP 0 3) d344 = true := rfl
private def d336_l3 : List DesubTree := d344 :: d336_l4
private theorem d336_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 3 d336_l3 = true := checkDesubChildren_cons_of d344_ok d336_l4_ok
private def d345 : DesubTree := (DR 0)
private theorem d345_ok : checkDesubTree certSigmaS10Tbl lst_1975 (A0.setP 0 2) d345 = true := rfl
private def d336_l2 : List DesubTree := d345 :: d336_l3
private theorem d336_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 2 d336_l2 = true := checkDesubChildren_cons_of d345_ok d336_l3_ok
private def d346 : DesubTree := (DR 0)
private theorem d346_ok : checkDesubTree certSigmaS10Tbl lst_1975 (A0.setP 0 1) d346 = true := rfl
private def d336_l1 : List DesubTree := d346 :: d336_l2
private theorem d336_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 1 d336_l1 = true := checkDesubChildren_cons_of d346_ok d336_l2_ok
private def d347 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)])
private theorem d347_ok : checkDesubTree certSigmaS10Tbl lst_1975 (A0.setP 0 0) d347 = true := rfl
private def d336_l0 : List DesubTree := d347 :: d336_l1
private theorem d336_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1975 A0 0 F 0 d336_l0 = true := checkDesubChildren_cons_of d347_ok d336_l1_ok
private def d336 : DesubTree := BP 0 d336_l0
private theorem d336_ok : checkDesubTree certSigmaS10Tbl lst_1975 A0 d336 = true := checkDesubTree_branchP_of rfl d336_l0_ok
private def t349 : ShortTree := (PR 7 0)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F] t349 = true := rfl
private def h351 : HereWit := (DF 7)
private theorem h351_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T] h351 = true := rfl
private def h353 : HereWit := (DF 7)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,T] h353 = true := rfl
private def h355 : HereWit := (DF 3)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,F,T] h355 = true := rfl
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,F,T] t356 = true := rfl
private def h358 : HereWit := (DF 7)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T,F,F,T] h358 = true := rfl
private def t359 : ShortTree := (PR 7 0)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T,F,F,T] t359 = true := rfl
private def h361 : HereWit := (DF 7)
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T,T,F,F,T] h361 = true := rfl
private def h363 : HereWit := (DF 9)
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,T,T,F,F,T] h363 = true := rfl
private def h365 : HereWit := (DF 3)
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,F,T,T,F,F,T] h365 = true := rfl
private def t366 : ShortTree := PF
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,F,T,T,F,F,T] t366 = true := rfl
private def h368 : HereWit := (DF 7)
private theorem h368_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T,F,F,T,T,F,F,T] h368 = true := rfl
private def t369 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF)
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T,F,F,T,T,F,F,T] t369 = true := rfl
private def t370 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF)
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T,F,F,T,T,F,F,T] t370 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t370
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,F,T,T,F,F,T] t367 = true := checkShortTree_node_of h368_ok t369_ok t370_ok
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,T,T,F,F,T] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t371 : ShortTree := (PR 7 0)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,T,T,F,F,T] t371 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t371
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T,T,F,F,T] t362 = true := checkShortTree_node_of h363_ok t364_ok t371_ok
private def t372 : ShortTree := PF
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T,T,F,F,T] t372 = true := rfl
private def t360 : ShortTree := SN (some h361) t362 t372
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T,F,F,T] t360 = true := checkShortTree_node_of h361_ok t362_ok t372_ok
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,F,T] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,T] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t373 : ShortTree := (PR 3 2)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,T] t373 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t373
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T] t352 = true := checkShortTree_node_of h353_ok t354_ok t373_ok
private def h375 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h375_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T,T] h375 = true := rfl
private def h377 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,T,T] h377 = true := rfl
private def h379 : HereWit := (DF 3)
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,F,T,T] h379 = true := rfl
private def t380 : ShortTree := PF
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,F,T,T] t380 = true := rfl
private def h382 : HereWit := (DF 7)
private theorem h382_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T,F,F,T,T] h382 = true := rfl
private def t383 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T,F,F,T,T] t383 = true := rfl
private def h385 : HereWit := (DF 9)
private theorem h385_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T,T,F,F,T,T] h385 = true := rfl
private def h387 : HereWit := (DF 3)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,T,T,F,F,T,T] h387 = true := rfl
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,T,T,F,F,T,T] t388 = true := rfl
private def h390 : HereWit := (DF 7)
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_1975 2 [T,F,T,T,F,F,T,T] h390 = true := rfl
private def h392 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_1975 2 [F,T,F,T,T,F,F,T,T] h392 = true := rfl
private def t393 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 9))))
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,T,F,T,T,F,F,T,T] t393 = true := rfl
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,T,F,T,T,F,F,T,T] t394 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T,F,T,T,F,F,T,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T,F,T,T,F,F,T,T] t395 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t395
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,T,T,F,F,T,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t395_ok
private def t386 : ShortTree := SN (some h387) t388 t389
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T,T,F,F,T,T] t386 = true := checkShortTree_node_of h387_ok t388_ok t389_ok
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T,T,F,F,T,T] t396 = true := rfl
private def t384 : ShortTree := SN (some h385) t386 t396
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T,F,F,T,T] t384 = true := checkShortTree_node_of h385_ok t386_ok t396_ok
private def t381 : ShortTree := SN (some h382) t383 t384
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,F,T,T] t381 = true := checkShortTree_node_of h382_ok t383_ok t384_ok
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,F,T,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t397 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 9)) PF))) PF) (PR 7 0))) PF) PF)
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,F,T,T] t397 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t397
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [F,T,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t397_ok
private def t398 : ShortTree := PF
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T,T] t398 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t398
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T,T] t374 = true := checkShortTree_node_of h375_ok t376_ok t398_ok
private def t350 : ShortTree := SN (some h351) t352 t374
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [T] t350 = true := checkShortTree_node_of h351_ok t352_ok t374_ok
private def t348 : ShortTree := SN none t349 t350
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_1975 2 F [] t348 = true := checkShortTree_node_of rfl t349_ok t350_ok
private theorem st_1975_ok : ∃ st mv, certSigmaS10Tbl.get 1975 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1975) (mv := MF 2 F (LD d336) t348) rfl (checkSigmaMove_freeze_of rfl d336_ok t348_ok)

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1976 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1977 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(BS 1 [(DL 4),(DL 4),(DL 4),(DG 7 0),(DL 4),(DG 7 0),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4),(DR 4)])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 7 1)) (PL 7 1))) (PL 5 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1978 sl14 = true := rfl

private def st_1980 : SState := (SS [(SF [0] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F]] [] [F])] 1)
private def h401 : HereWit := (DF 3)
private theorem h401_ok : checkHereWit certSigmaS10Tbl st_1980 2 [F] h401 = true := rfl
private def t402 : ShortTree := (PR 3 2)
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [F,F] t402 = true := rfl
private def h404 : HereWit := (DF 7)
private theorem h404_ok : checkHereWit certSigmaS10Tbl st_1980 2 [T,F] h404 = true := rfl
private def t405 : ShortTree := (PR 7 0)
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [F,T,F] t405 = true := rfl
private def h407 : HereWit := (DF 7)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_1980 2 [T,T,F] h407 = true := rfl
private def h409 : HereWit := (DF 9)
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_1980 2 [F,T,T,F] h409 = true := rfl
private def h411 : HereWit := (DF 3)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_1980 2 [F,F,T,T,F] h411 = true := rfl
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [F,F,F,T,T,F] t412 = true := rfl
private def h414 : HereWit := (DF 7)
private theorem h414_ok : checkHereWit certSigmaS10Tbl st_1980 2 [T,F,F,T,T,F] h414 = true := rfl
private def t415 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF)
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [F,T,F,F,T,T,F] t415 = true := rfl
private def t416 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [T,T,F,F,T,T,F] t416 = true := rfl
private def t413 : ShortTree := SN (some h414) t415 t416
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [T,F,F,T,T,F] t413 = true := checkShortTree_node_of h414_ok t415_ok t416_ok
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [F,F,T,T,F] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def t417 : ShortTree := (PR 7 0)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [T,F,T,T,F] t417 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t417
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [F,T,T,F] t408 = true := checkShortTree_node_of h409_ok t410_ok t417_ok
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [T,T,T,F] t418 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t418
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [T,T,F] t406 = true := checkShortTree_node_of h407_ok t408_ok t418_ok
private def t403 : ShortTree := SN (some h404) t405 t406
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [T,F] t403 = true := checkShortTree_node_of h404_ok t405_ok t406_ok
private def t400 : ShortTree := SN (some h401) t402 t403
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [F] t400 = true := checkShortTree_node_of h401_ok t402_ok t403_ok
private def t419 : ShortTree := (PR 7 0)
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [T] t419 = true := rfl
private def t399 : ShortTree := SN none t400 t419
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_1980 2 F [] t399 = true := checkShortTree_node_of rfl t400_ok t419_ok
private theorem st_1980_ok : ∃ st mv, certSigmaS10Tbl.get 1980 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1980) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0)])) t399) rfl (checkSigmaMove_freeze_of rfl rfl t399_ok)

private def st_1981 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F]] [] [F])] 1)
private def t421 : ShortTree := (PL 4 0)
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [F] t421 = true := rfl
private def h423 : HereWit := (DF 4)
private theorem h423_ok : checkHereWit certSigmaS10Tbl st_1981 1 [T] h423 = true := rfl
private def t424 : ShortTree := (PL 4 0)
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,F] t424 = true := rfl
private def h426 : HereWit := (DF 4)
private theorem h426_ok : checkHereWit certSigmaS10Tbl st_1981 1 [T,T] h426 = true := rfl
private def h428 : HereWit := (DF 4)
private theorem h428_ok : checkHereWit certSigmaS10Tbl st_1981 1 [T,T,F] h428 = true := rfl
private def h430 : HereWit := (DF 2)
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_1981 1 [T,T,F,F] h430 = true := rfl
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,F,F,F] t431 = true := rfl
private def h433 : HereWit := (DF 4)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_1981 1 [T,T,F,F,T] h433 = true := rfl
private def t434 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))))) PF) PF)))
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,F,F,T,F] t434 = true := rfl
private def t435 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,F,F,T,T] t435 = true := rfl
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,F,F,T] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,F,F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,F,T] t436 = true := rfl
private def t427 : ShortTree := SN (some h428) t429 t436
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,F] t427 = true := checkShortTree_node_of h428_ok t429_ok t436_ok
private def t437 : ShortTree := PF
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T,T] t437 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t437
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t437_ok
private def t422 : ShortTree := SN (some h423) t424 t425
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [T] t422 = true := checkShortTree_node_of h423_ok t424_ok t425_ok
private def t420 : ShortTree := SN none t421 t422
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_1981 1 T [] t420 = true := checkShortTree_node_of rfl t421_ok t422_ok
private theorem st_1981_ok : ∃ st mv, certSigmaS10Tbl.get 1981 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1981) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t420) rfl (checkSigmaMove_freeze_of rfl rfl t420_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1982 sl15 = true := rfl

private def st_1983 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F]] [] [F])] 1)
private def t439 : ShortTree := (PL 7 0)
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [F] t439 = true := rfl
private def h441 : HereWit := (DF 7)
private theorem h441_ok : checkHereWit certSigmaS10Tbl st_1983 2 [T] h441 = true := rfl
private def t442 : ShortTree := (PL 7 0)
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,F] t442 = true := rfl
private def h444 : HereWit := (DF 7)
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_1983 2 [T,T] h444 = true := rfl
private def h446 : HereWit := (DF 7)
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_1983 2 [T,T,F] h446 = true := rfl
private def h448 : HereWit := (DF 3)
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_1983 2 [T,T,F,F] h448 = true := rfl
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,F,F,F] t449 = true := rfl
private def h451 : HereWit := (DF 7)
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_1983 2 [T,T,F,F,T] h451 = true := rfl
private def t452 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF)))
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,F,F,T,F] t452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,F,F,T,T] t453 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,F,F,T] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t447 : ShortTree := SN (some h448) t449 t450
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,F,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t450_ok
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,F,T] t454 = true := rfl
private def t445 : ShortTree := SN (some h446) t447 t454
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,F] t445 = true := checkShortTree_node_of h446_ok t447_ok t454_ok
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T,T] t455 = true := rfl
private def t443 : ShortTree := SN (some h444) t445 t455
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T,T] t443 = true := checkShortTree_node_of h444_ok t445_ok t455_ok
private def t440 : ShortTree := SN (some h441) t442 t443
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [T] t440 = true := checkShortTree_node_of h441_ok t442_ok t443_ok
private def t438 : ShortTree := SN none t439 t440
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_1983 2 T [] t438 = true := checkShortTree_node_of rfl t439_ok t440_ok
private theorem st_1983_ok : ∃ st mv, certSigmaS10Tbl.get 1983 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1983) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t438) rfl (checkSigmaMove_freeze_of rfl rfl t438_ok)

private def st_1984 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 1)
private def t457 : ShortTree := (PL 7 0)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [F] t457 = true := rfl
private def h459 : HereWit := (DF 7)
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_1984 2 [T] h459 = true := rfl
private def t460 : ShortTree := (PL 7 0)
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,F] t460 = true := rfl
private def h462 : HereWit := (DF 7)
private theorem h462_ok : checkHereWit certSigmaS10Tbl st_1984 2 [T,T] h462 = true := rfl
private def h464 : HereWit := (DF 7)
private theorem h464_ok : checkHereWit certSigmaS10Tbl st_1984 2 [T,T,F] h464 = true := rfl
private def h466 : HereWit := (DF 3)
private theorem h466_ok : checkHereWit certSigmaS10Tbl st_1984 2 [T,T,F,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,F,F,F] t467 = true := rfl
private def h469 : HereWit := (DF 7)
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_1984 2 [T,T,F,F,T] h469 = true := rfl
private def t470 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF)))
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,F,F,T,F] t470 = true := rfl
private def t471 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,F,F,T,T] t471 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,F,F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,F,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,F,T] t472 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t472
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,F] t463 = true := checkShortTree_node_of h464_ok t465_ok t472_ok
private def t473 : ShortTree := PF
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T,T] t473 = true := rfl
private def t461 : ShortTree := SN (some h462) t463 t473
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T,T] t461 = true := checkShortTree_node_of h462_ok t463_ok t473_ok
private def t458 : ShortTree := SN (some h459) t460 t461
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [T] t458 = true := checkShortTree_node_of h459_ok t460_ok t461_ok
private def t456 : ShortTree := SN none t457 t458
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_1984 2 T [] t456 = true := checkShortTree_node_of rfl t457_ok t458_ok
private theorem st_1984_ok : ∃ st mv, certSigmaS10Tbl.get 1984 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1984) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t456) rfl (checkSigmaMove_freeze_of rfl rfl t456_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1985 sl16 = true := rfl

private def st_1986 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 1)
private def t474 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF))) (PL 9 1))) PF) PF)))
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_1986 2 T [] t474 = true := rfl
private theorem st_1986_ok : ∃ st mv, certSigmaS10Tbl.get 1986 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1986) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0)])) t474) rfl (checkSigmaMove_freeze_of rfl rfl t474_ok)

private def st_1987 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 1)
private def t476 : ShortTree := (PL 4 0)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_1987 1 T [F] t476 = true := rfl
private def h478 : HereWit := (DF 4)
private theorem h478_ok : checkHereWit certSigmaS10Tbl st_1987 1 [T] h478 = true := rfl
private def t479 : ShortTree := (PL 4 0)
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_1987 1 T [T,F] t479 = true := rfl
private def h481 : HereWit := (DF 4)
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_1987 1 [T,T] h481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))))) PF) PF))) (PL 4 0))) PF)
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1987 1 T [T,T,F] t482 = true := rfl
private def t483 : ShortTree := PF
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_1987 1 T [T,T,T] t483 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_1987 1 T [T,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1987 1 T [T] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t475 : ShortTree := SN none t476 t477
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_1987 1 T [] t475 = true := checkShortTree_node_of rfl t476_ok t477_ok
private theorem st_1987_ok : ∃ st mv, certSigmaS10Tbl.get 1987 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1987) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t475) rfl (checkSigmaMove_freeze_of rfl rfl t475_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1988 sl17 = true := rfl

private def st_1989 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 1)
private def t484 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 2635 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF))) (PR 2 2)) (PR 4 0)))
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1989 1 F [] t484 = true := rfl
private theorem st_1989_ok : ∃ st mv, certSigmaS10Tbl.get 1989 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1989) (mv := MF 1 F (LS (SW 2634 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t484) rfl (checkSigmaMove_freeze_of rfl rfl t484_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LS (SW 2636 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PR 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) (PR 0 0)) (PR 0 0))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1990 sl18 = true := rfl

private def st_1991 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F]] [] [F])] 1)
private def h487 : HereWit := (DF 3)
private theorem h487_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F] h487 = true := rfl
private def t488 : ShortTree := (PL 3 1)
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,F] t488 = true := rfl
private def h490 : HereWit := (DF 9)
private theorem h490_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F,T] h490 = true := rfl
private def h492 : HereWit := (DF 7)
private theorem h492_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F,T,F] h492 = true := rfl
private def t493 : ShortTree := (PL 7 0)
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,F] t493 = true := rfl
private def h495 : HereWit := (DF 3)
private theorem h495_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F,T,F,T] h495 = true := rfl
private def t496 : ShortTree := PF
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,F] t496 = true := rfl
private def h498 : HereWit := (DF 7)
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F,T,F,T,T] h498 = true := rfl
private def h500 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h500_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F,T,F,T,T,F] h500 = true := rfl
private def h502 : HereWit := (DF 3)
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F,T,F,T,T,F,F] h502 = true := rfl
private def t503 : ShortTree := PF
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,F,F,F] t503 = true := rfl
private def h505 : HereWit := (DF 7)
private theorem h505_ok : checkHereWit certSigmaS10Tbl st_1991 2 [F,T,F,T,T,F,F,T] h505 = true := rfl
private def t506 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF)))
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,F,F,T,F] t506 = true := rfl
private def t507 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,F,F,T,T] t507 = true := rfl
private def t504 : ShortTree := SN (some h505) t506 t507
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,F,F,T] t504 = true := checkShortTree_node_of h505_ok t506_ok t507_ok
private def t501 : ShortTree := SN (some h502) t503 t504
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,F,F] t501 = true := checkShortTree_node_of h502_ok t503_ok t504_ok
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,F,T] t508 = true := rfl
private def t499 : ShortTree := SN (some h500) t501 t508
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,F] t499 = true := checkShortTree_node_of h500_ok t501_ok t508_ok
private def t509 : ShortTree := PF
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T,T] t509 = true := rfl
private def t497 : ShortTree := SN (some h498) t499 t509
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T,T] t497 = true := checkShortTree_node_of h498_ok t499_ok t509_ok
private def t494 : ShortTree := SN (some h495) t496 t497
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F,T] t494 = true := checkShortTree_node_of h495_ok t496_ok t497_ok
private def t491 : ShortTree := SN (some h492) t493 t494
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,F] t491 = true := checkShortTree_node_of h492_ok t493_ok t494_ok
private def t510 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T,T] t510 = true := rfl
private def t489 : ShortTree := SN (some h490) t491 t510
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F,T] t489 = true := checkShortTree_node_of h490_ok t491_ok t510_ok
private def t486 : ShortTree := SN (some h487) t488 t489
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [F] t486 = true := checkShortTree_node_of h487_ok t488_ok t489_ok
private def t511 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 2638 0 1 0 0 [0,1,3,2,4,7,5,6])))) PF) PF)) PF) PF))) PF) PF))
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [T] t511 = true := rfl
private def t485 : ShortTree := SN none t486 t511
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_1991 2 T [] t485 = true := checkShortTree_node_of rfl t486_ok t511_ok
private theorem st_1991_ok : ∃ st mv, certSigmaS10Tbl.get 1991 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1991) (mv := MF 2 T (LS (SW 2637 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t485) rfl (checkSigmaMove_freeze_of rfl rfl t485_ok)

private def st_1992 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F]] [] [F])] 1)
private def h514 : HereWit := (DF 3)
private theorem h514_ok : checkHereWit certSigmaS10Tbl st_1992 2 [F] h514 = true := rfl
private def t515 : ShortTree := (PL 3 1)
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_1992 2 T [F,F] t515 = true := rfl
private def h517 : HereWit := (DF 7)
private theorem h517_ok : checkHereWit certSigmaS10Tbl st_1992 2 [F,T] h517 = true := rfl
private def t518 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2640 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HS (SW 2641 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SL (DF 7)) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF))) PF) PF)))
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_1992 2 T [F,T,F] t518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1992 2 T [F,T,T] t519 = true := rfl
private def t516 : ShortTree := SN (some h517) t518 t519
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_1992 2 T [F,T] t516 = true := checkShortTree_node_of h517_ok t518_ok t519_ok
private def t513 : ShortTree := SN (some h514) t515 t516
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_1992 2 T [F] t513 = true := checkShortTree_node_of h514_ok t515_ok t516_ok
private def t520 : ShortTree := (PL 9 1)
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_1992 2 T [T] t520 = true := rfl
private def t512 : ShortTree := SN none t513 t520
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1992 2 T [] t512 = true := checkShortTree_node_of rfl t513_ok t520_ok
private theorem st_1992_ok : ∃ st mv, certSigmaS10Tbl.get 1992 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1992) (mv := MF 2 T (LS (SW 2639 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t512) rfl (checkSigmaMove_freeze_of rfl rfl t512_ok)

private def st_1993 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 0)
private def h523 : HereWit := (DF 3)
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_1993 1 [F] h523 = true := rfl
private def t524 : ShortTree := (PL 3 1)
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_1993 1 T [F,F] t524 = true := rfl
private def h526 : HereWit := (DF 4)
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_1993 1 [F,T] h526 = true := rfl
private def t527 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF) PF)))
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_1993 1 T [F,T,F] t527 = true := rfl
private def t528 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_1993 1 T [F,T,T] t528 = true := rfl
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_1993 1 T [F,T] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t522 : ShortTree := SN (some h523) t524 t525
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1993 1 T [F] t522 = true := checkShortTree_node_of h523_ok t524_ok t525_ok
private def t529 : ShortTree := (PL 4 0)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1993 1 T [T] t529 = true := rfl
private def t521 : ShortTree := SN none t522 t529
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_1993 1 T [] t521 = true := checkShortTree_node_of rfl t522_ok t529_ok
private theorem st_1993_ok : ∃ st mv, certSigmaS10Tbl.get 1993 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1993) (mv := MF 1 T (LS (SW 2642 1 0 0 0 [4,5,7,6,0,1,3,2])) t521) rfl (checkSigmaMove_freeze_of rfl rfl t521_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LS (SW 2643 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1994 sl19 = true := rfl

private def st_1995 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def t530 : ShortTree := (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) (PL 9 1))) PF) PF))) (PL 9 1))) (PL 7 0))
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_1995 2 T [] t530 = true := rfl
private theorem st_1995_ok : ∃ st mv, certSigmaS10Tbl.get 1995 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1995) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t530) rfl (checkSigmaMove_freeze_of rfl rfl t530_ok)

private def st_1996 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def t531 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1996 1 T [] t531 = true := rfl
private theorem st_1996_ok : ∃ st mv, certSigmaS10Tbl.get 1996 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1996) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t531) rfl (checkSigmaMove_freeze_of rfl rfl t531_ok)

private def st_1997 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def h534 : HereWit := (DF 2)
private theorem h534_ok : checkHereWit certSigmaS10Tbl st_1997 1 [F] h534 = true := rfl
private def t535 : ShortTree := (PL 2 1)
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_1997 1 T [F,F] t535 = true := rfl
private def h537 : HereWit := (DF 4)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_1997 1 [F,T] h537 = true := rfl
private def t538 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF))) (PL 4 0))) PF) PF)))
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_1997 1 T [F,T,F] t538 = true := rfl
private def t539 : ShortTree := (PL 4 0)
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_1997 1 T [F,T,T] t539 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_1997 1 T [F,T] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t533 : ShortTree := SN (some h534) t535 t536
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_1997 1 T [F] t533 = true := checkShortTree_node_of h534_ok t535_ok t536_ok
private def t540 : ShortTree := (PL 4 0)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_1997 1 T [T] t540 = true := rfl
private def t532 : ShortTree := SN none t533 t540
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_1997 1 T [] t532 = true := checkShortTree_node_of rfl t533_ok t540_ok
private theorem st_1997_ok : ∃ st mv, certSigmaS10Tbl.get 1997 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1997) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t532) rfl (checkSigmaMove_freeze_of rfl rfl t532_ok)

private def st_1998 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def t542 : ShortTree := (PR 4 0)
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [F] t542 = true := rfl
private def h544 : HereWit := (DF 4)
private theorem h544_ok : checkHereWit certSigmaS10Tbl st_1998 1 [T] h544 = true := rfl
private def h546 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h546_ok : checkHereWit certSigmaS10Tbl st_1998 1 [F,T] h546 = true := rfl
private def h548 : HereWit := (DF 2)
private theorem h548_ok : checkHereWit certSigmaS10Tbl st_1998 1 [F,F,T] h548 = true := rfl
private def t549 : ShortTree := PF
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [F,F,F,T] t549 = true := rfl
private def h551 : HereWit := (DF 4)
private theorem h551_ok : checkHereWit certSigmaS10Tbl st_1998 1 [T,F,F,T] h551 = true := rfl
private def t552 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [F,T,F,F,T] t552 = true := rfl
private def t553 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [T,T,F,F,T] t553 = true := rfl
private def t550 : ShortTree := SN (some h551) t552 t553
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [T,F,F,T] t550 = true := checkShortTree_node_of h551_ok t552_ok t553_ok
private def t547 : ShortTree := SN (some h548) t549 t550
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [F,F,T] t547 = true := checkShortTree_node_of h548_ok t549_ok t550_ok
private def t554 : ShortTree := (PR 2 2)
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [T,F,T] t554 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t554
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [F,T] t545 = true := checkShortTree_node_of h546_ok t547_ok t554_ok
private def t555 : ShortTree := (PR 4 0)
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [T,T] t555 = true := rfl
private def t543 : ShortTree := SN (some h544) t545 t555
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [T] t543 = true := checkShortTree_node_of h544_ok t545_ok t555_ok
private def t541 : ShortTree := SN none t542 t543
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1998 1 F [] t541 = true := checkShortTree_node_of rfl t542_ok t543_ok
private theorem st_1998_ok : ∃ st mv, certSigmaS10Tbl.get 1998 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1998) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t541) rfl (checkSigmaMove_freeze_of rfl rfl t541_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1999 sl20 = true := rfl

private def st_2000 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def h558 : HereWit := (DF 2)
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_2000 1 [F] h558 = true := rfl
private def t559 : ShortTree := (PR 2 2)
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_2000 1 F [F,F] t559 = true := rfl
private def h561 : HereWit := (DF 4)
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_2000 1 [T,F] h561 = true := rfl
private def t562 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_2000 1 F [F,T,F] t562 = true := rfl
private def t563 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_2000 1 F [T,T,F] t563 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t563
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_2000 1 F [T,F] t560 = true := checkShortTree_node_of h561_ok t562_ok t563_ok
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_2000 1 F [F] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t564 : ShortTree := (PR 4 0)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_2000 1 F [T] t564 = true := rfl
private def t556 : ShortTree := SN none t557 t564
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_2000 1 F [] t556 = true := checkShortTree_node_of rfl t557_ok t564_ok
private theorem st_2000_ok : ∃ st mv, certSigmaS10Tbl.get 2000 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2000) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t556) rfl (checkSigmaMove_freeze_of rfl rfl t556_ok)

private def st_2001 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 1)
private def t566 : ShortTree := (PR 4 0)
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_2001 1 F [F] t566 = true := rfl
private def h568 : HereWit := (DF 4)
private theorem h568_ok : checkHereWit certSigmaS10Tbl st_2001 1 [T] h568 = true := rfl
private def t569 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 2 2))
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_2001 1 F [F,T] t569 = true := rfl
private def t570 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 2645 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 2646 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_2001 1 F [T,T] t570 = true := rfl
private def t567 : ShortTree := SN (some h568) t569 t570
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_2001 1 F [T] t567 = true := checkShortTree_node_of h568_ok t569_ok t570_ok
private def t565 : ShortTree := SN none t566 t567
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2001 1 F [] t565 = true := checkShortTree_node_of rfl t566_ok t567_ok
private theorem st_2001_ok : ∃ st mv, certSigmaS10Tbl.get 2001 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2001) (mv := MF 1 F (LS (SW 2644 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t565) rfl (checkSigmaMove_freeze_of rfl rfl t565_ok)

private def st_2002 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 0)
private def h573 : HereWit := (DF 0)
private theorem h573_ok : checkHereWit certSigmaS10Tbl st_2002 0 [F] h573 = true := rfl
private def t574 : ShortTree := (PL 0 0)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_2002 0 T [F,F] t574 = true := rfl
private def h576 : HereWit := (DF 0)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_2002 0 [F,T] h576 = true := rfl
private def t577 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2002 0 T [F,T,F] t577 = true := rfl
private def t578 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 2648 1 0 0 0 [1,2,0,4,3]))))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2002 0 T [F,T,T] t578 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2002 0 T [F,T] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t572 : ShortTree := SN (some h573) t574 t575
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_2002 0 T [F] t572 = true := checkShortTree_node_of h573_ok t574_ok t575_ok
private def t579 : ShortTree := (PL 0 0)
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2002 0 T [T] t579 = true := rfl
private def t571 : ShortTree := SN none t572 t579
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_2002 0 T [] t571 = true := checkShortTree_node_of rfl t572_ok t579_ok
private theorem st_2002_ok : ∃ st mv, certSigmaS10Tbl.get 2002 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2002) (mv := MF 0 T (LS (SW 2647 0 1 0 0 [0,1,2,3,4,5,6,7])) t571) rfl (checkSigmaMove_freeze_of rfl rfl t571_ok)

private def st_2003 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t581 : ShortTree := (PR 0 0)
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_2003 0 F [F] t581 = true := rfl
private def h583 : HereWit := (DF 0)
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_2003 0 [T] h583 = true := rfl
private def t584 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2003 0 F [F,T] t584 = true := rfl
private def t585 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 2650 1 0 0 0 [0,1,2,3,4]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2003 0 F [T,T] t585 = true := rfl
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_2003 0 F [T] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t580 : ShortTree := SN none t581 t582
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_2003 0 F [] t580 = true := checkShortTree_node_of rfl t581_ok t582_ok
private theorem st_2003_ok : ∃ st mv, certSigmaS10Tbl.get 2003 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2003) (mv := MF 0 F (LS (SW 2649 0 1 0 0 [0,1,2,3,4,5,6,7])) t580) rfl (checkSigmaMove_freeze_of rfl rfl t580_ok)

private def st_2004 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F]] [] [F])] 1)
private def t587 : ShortTree := (PL 4 0)
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2004 1 T [F] t587 = true := rfl
private def h589 : HereWit := (DF 4)
private theorem h589_ok : checkHereWit certSigmaS10Tbl st_2004 1 [T] h589 = true := rfl
private def t590 : ShortTree := (PL 4 0)
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_2004 1 T [T,F] t590 = true := rfl
private def h592 : HereWit := (DF 4)
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_2004 1 [T,T] h592 = true := rfl
private def t593 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_2004 1 T [T,T,F] t593 = true := rfl
private def t594 : ShortTree := PF
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2004 1 T [T,T,T] t594 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t594
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2004 1 T [T,T] t591 = true := checkShortTree_node_of h592_ok t593_ok t594_ok
private def t588 : ShortTree := SN (some h589) t590 t591
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_2004 1 T [T] t588 = true := checkShortTree_node_of h589_ok t590_ok t591_ok
private def t586 : ShortTree := SN none t587 t588
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2004 1 T [] t586 = true := checkShortTree_node_of rfl t587_ok t588_ok
private theorem st_2004_ok : ∃ st mv, certSigmaS10Tbl.get 2004 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2004) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t586) rfl (checkSigmaMove_freeze_of rfl rfl t586_ok)

private def st_2005 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F]] [] [F])] 1)
private def t596 : ShortTree := (PL 4 0)
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2005 1 T [F] t596 = true := rfl
private def h598 : HereWit := (DF 4)
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_2005 1 [T] h598 = true := rfl
private def t599 : ShortTree := (PL 4 0)
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_2005 1 T [T,F] t599 = true := rfl
private def h601 : HereWit := (DF 4)
private theorem h601_ok : checkHereWit certSigmaS10Tbl st_2005 1 [T,T] h601 = true := rfl
private def t602 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_2005 1 T [T,T,F] t602 = true := rfl
private def t603 : ShortTree := PF
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2005 1 T [T,T,T] t603 = true := rfl
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_2005 1 T [T,T] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t597 : ShortTree := SN (some h598) t599 t600
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_2005 1 T [T] t597 = true := checkShortTree_node_of h598_ok t599_ok t600_ok
private def t595 : ShortTree := SN none t596 t597
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_2005 1 T [] t595 = true := checkShortTree_node_of rfl t596_ok t597_ok
private theorem st_2005_ok : ∃ st mv, certSigmaS10Tbl.get 2005 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2005) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t595) rfl (checkSigmaMove_freeze_of rfl rfl t595_ok)

private def st_2006 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F])] 1)
private def t605 : ShortTree := (PL 4 0)
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_2006 1 T [F] t605 = true := rfl
private def h607 : HereWit := (DF 4)
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_2006 1 [T] h607 = true := rfl
private def t608 : ShortTree := (PL 4 0)
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_2006 1 T [T,F] t608 = true := rfl
private def h610 : HereWit := (DF 4)
private theorem h610_ok : checkHereWit certSigmaS10Tbl st_2006 1 [T,T] h610 = true := rfl
private def t611 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_2006 1 T [T,T,F] t611 = true := rfl
private def t612 : ShortTree := PF
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_2006 1 T [T,T,T] t612 = true := rfl
private def t609 : ShortTree := SN (some h610) t611 t612
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_2006 1 T [T,T] t609 = true := checkShortTree_node_of h610_ok t611_ok t612_ok
private def t606 : ShortTree := SN (some h607) t608 t609
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2006 1 T [T] t606 = true := checkShortTree_node_of h607_ok t608_ok t609_ok
private def t604 : ShortTree := SN none t605 t606
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_2006 1 T [] t604 = true := checkShortTree_node_of rfl t605_ok t606_ok
private theorem st_2006_ok : ∃ st mv, certSigmaS10Tbl.get 2006 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2006) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t604) rfl (checkSigmaMove_freeze_of rfl rfl t604_ok)

private def st_2007 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F])] 1)
private def t614 : ShortTree := (PL 4 0)
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_2007 1 T [F] t614 = true := rfl
private def h616 : HereWit := (DF 4)
private theorem h616_ok : checkHereWit certSigmaS10Tbl st_2007 1 [T] h616 = true := rfl
private def t617 : ShortTree := (PL 4 0)
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2007 1 T [T,F] t617 = true := rfl
private def h619 : HereWit := (DF 4)
private theorem h619_ok : checkHereWit certSigmaS10Tbl st_2007 1 [T,T] h619 = true := rfl
private def t620 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_2007 1 T [T,T,F] t620 = true := rfl
private def t621 : ShortTree := PF
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_2007 1 T [T,T,T] t621 = true := rfl
private def t618 : ShortTree := SN (some h619) t620 t621
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_2007 1 T [T,T] t618 = true := checkShortTree_node_of h619_ok t620_ok t621_ok
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_2007 1 T [T] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t613 : ShortTree := SN none t614 t615
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_2007 1 T [] t613 = true := checkShortTree_node_of rfl t614_ok t615_ok
private theorem st_2007_ok : ∃ st mv, certSigmaS10Tbl.get 2007 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2007) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t613) rfl (checkSigmaMove_freeze_of rfl rfl t613_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 2008 sl21 = true := rfl

private def st_2009 : SState := (SS [(SF [0] [] [T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F] [F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F]] [] [F])] 1)
private def lst_2009 : SState := ⟨st_2009.frags, setBit4 st_2009.lmask 2⟩
private def d622_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d622_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2009 A0 0 F 2 d622_tl = true := rfl
private def d623 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d623_ok : checkDesubTree certSigmaS10Tbl lst_2009 (A0.setP 0 1) d623 = true := rfl
private def d622_l1 : List DesubTree := d623 :: d622_tl
private theorem d622_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2009 A0 0 F 1 d622_l1 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d624 : DesubTree := (DR 0)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl lst_2009 (A0.setP 0 0) d624 = true := rfl
private def d622_l0 : List DesubTree := d624 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2009 A0 0 F 0 d622_l0 = true := checkDesubChildren_cons_of d624_ok d622_l1_ok
private def d622 : DesubTree := BP 0 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS10Tbl lst_2009 A0 d622 = true := checkDesubTree_branchP_of rfl d622_l0_ok
private def h627 : HereWit := (DF 3)
private theorem h627_ok : checkHereWit certSigmaS10Tbl st_2009 2 [F] h627 = true := rfl
private def t628 : ShortTree := (PL 3 1)
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,F] t628 = true := rfl
private def h630 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_2009 2 [F,T] h630 = true := rfl
private def h632 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_2009 2 [F,T,F] h632 = true := rfl
private def h634 : HereWit := (DF 3)
private theorem h634_ok : checkHereWit certSigmaS10Tbl st_2009 2 [F,T,F,F] h634 = true := rfl
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,T,F,F,F] t635 = true := rfl
private def t636 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 3)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,T,F,F,T] t636 = true := rfl
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,T,F,F] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t637 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF) PF))
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,T,F,T] t637 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t637
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,T,F] t631 = true := checkShortTree_node_of h632_ok t633_ok t637_ok
private def t638 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,T,T] t638 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t638
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F,T] t629 = true := checkShortTree_node_of h630_ok t631_ok t638_ok
private def t626 : ShortTree := SN (some h627) t628 t629
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [F] t626 = true := checkShortTree_node_of h627_ok t628_ok t629_ok
private def t639 : ShortTree := (PL 7 0)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [T] t639 = true := rfl
private def t625 : ShortTree := SN none t626 t639
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_2009 2 T [] t625 = true := checkShortTree_node_of rfl t626_ok t639_ok
private theorem st_2009_ok : ∃ st mv, certSigmaS10Tbl.get 2009 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2009) (mv := MF 2 T (LD d622) t625) rfl (checkSigmaMove_freeze_of rfl d622_ok t625_ok)

private def st_2010 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F] [F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F]] [] [F])] 1)
private def h642 : HereWit := (DF 3)
private theorem h642_ok : checkHereWit certSigmaS10Tbl st_2010 2 [F] h642 = true := rfl
private def t643 : ShortTree := (PL 3 1)
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,F] t643 = true := rfl
private def h645 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h645_ok : checkHereWit certSigmaS10Tbl st_2010 2 [F,T] h645 = true := rfl
private def h647 : HereWit := (DF 7)
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_2010 2 [F,T,F] h647 = true := rfl
private def h649 : HereWit := (DF 3)
private theorem h649_ok : checkHereWit certSigmaS10Tbl st_2010 2 [F,T,F,F] h649 = true := rfl
private def t650 : ShortTree := PF
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,T,F,F,F] t650 = true := rfl
private def t651 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,T,F,F,T] t651 = true := rfl
private def t648 : ShortTree := SN (some h649) t650 t651
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,T,F,F] t648 = true := checkShortTree_node_of h649_ok t650_ok t651_ok
private def t652 : ShortTree := (PL 9 1)
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,T,F,T] t652 = true := rfl
private def t646 : ShortTree := SN (some h647) t648 t652
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,T,F] t646 = true := checkShortTree_node_of h647_ok t648_ok t652_ok
private def t653 : ShortTree := (PL 9 1)
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,T,T] t653 = true := rfl
private def t644 : ShortTree := SN (some h645) t646 t653
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F,T] t644 = true := checkShortTree_node_of h645_ok t646_ok t653_ok
private def t641 : ShortTree := SN (some h642) t643 t644
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [F] t641 = true := checkShortTree_node_of h642_ok t643_ok t644_ok
private def t654 : ShortTree := (PL 7 0)
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [T] t654 = true := rfl
private def t640 : ShortTree := SN none t641 t654
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2010 2 T [] t640 = true := checkShortTree_node_of rfl t641_ok t654_ok
private theorem st_2010_ok : ∃ st mv, certSigmaS10Tbl.get 2010 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2010) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t640) rfl (checkSigmaMove_freeze_of rfl rfl t640_ok)

private def st_2011 : SState := (SS [(SF [0] [] [T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F]] [] [F])] 1)
private def t655 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2011 1 F [] t655 = true := rfl
private theorem st_2011_ok : ∃ st mv, certSigmaS10Tbl.get 2011 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2011) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t655) rfl (checkSigmaMove_freeze_of rfl rfl t655_ok)

private def sl22 : List SigmaMove := [
  (MF 1 T (LS (SW 2651 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 2012 sl22 = true := rfl

private def st_2013 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F]] [] [F])] 1)
private def t656 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_2013 1 T [] t656 = true := rfl
private theorem st_2013_ok : ∃ st mv, certSigmaS10Tbl.get 2013 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2013) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t656) rfl (checkSigmaMove_freeze_of rfl rfl t656_ok)

private def st_2014 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [F])] 1)
private def t657 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2014 1 T [] t657 = true := rfl
private theorem st_2014_ok : ∃ st mv, certSigmaS10Tbl.get 2014 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2014) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t657) rfl (checkSigmaMove_freeze_of rfl rfl t657_ok)

private def st_2015 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F]] [] [F])] 1)
private def h660 : HereWit := (DF 3)
private theorem h660_ok : checkHereWit certSigmaS10Tbl st_2015 2 [F] h660 = true := rfl
private def t661 : ShortTree := (PL 3 1)
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,F] t661 = true := rfl
private def h663 : HereWit := (DF 7)
private theorem h663_ok : checkHereWit certSigmaS10Tbl st_2015 2 [F,T] h663 = true := rfl
private def h665 : HereWit := (DF 7)
private theorem h665_ok : checkHereWit certSigmaS10Tbl st_2015 2 [F,T,F] h665 = true := rfl
private def h667 : HereWit := (DF 3)
private theorem h667_ok : checkHereWit certSigmaS10Tbl st_2015 2 [F,T,F,F] h667 = true := rfl
private def t668 : ShortTree := PF
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,F,F,F] t668 = true := rfl
private def h670 : HereWit := (DF 9)
private theorem h670_ok : checkHereWit certSigmaS10Tbl st_2015 2 [F,T,F,F,T] h670 = true := rfl
private def t671 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 3)) (SL (DF 7)))) PF) PF)))
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,F,F,T,F] t671 = true := rfl
private def t672 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,F,F,T,T] t672 = true := rfl
private def t669 : ShortTree := SN (some h670) t671 t672
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,F,F,T] t669 = true := checkShortTree_node_of h670_ok t671_ok t672_ok
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,F,F] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t673 : ShortTree := (PL 7 0)
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,F,T] t673 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t673
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,F] t664 = true := checkShortTree_node_of h665_ok t666_ok t673_ok
private def t674 : ShortTree := (PL 7 0)
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T,T] t674 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t674
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F,T] t662 = true := checkShortTree_node_of h663_ok t664_ok t674_ok
private def t659 : ShortTree := SN (some h660) t661 t662
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [F] t659 = true := checkShortTree_node_of h660_ok t661_ok t662_ok
private def t675 : ShortTree := (PL 7 0)
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [T] t675 = true := rfl
private def t658 : ShortTree := SN none t659 t675
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_2015 2 T [] t658 = true := checkShortTree_node_of rfl t659_ok t675_ok
private theorem st_2015_ok : ∃ st mv, certSigmaS10Tbl.get 2015 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2015) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t658) rfl (checkSigmaMove_freeze_of rfl rfl t658_ok)

private def st_2016 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F]] [] [F])] 1)
private def h678 : HereWit := (DF 2)
private theorem h678_ok : checkHereWit certSigmaS10Tbl st_2016 1 [F] h678 = true := rfl
private def t679 : ShortTree := (PL 2 1)
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,F] t679 = true := rfl
private def h681 : HereWit := (DF 4)
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_2016 1 [F,T] h681 = true := rfl
private def h683 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_2016 1 [F,T,F] h683 = true := rfl
private def h685 : HereWit := (DF 2)
private theorem h685_ok : checkHereWit certSigmaS10Tbl st_2016 1 [F,T,F,F] h685 = true := rfl
private def t686 : ShortTree := PF
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,F,F,F] t686 = true := rfl
private def h688 : HereWit := (DF 4)
private theorem h688_ok : checkHereWit certSigmaS10Tbl st_2016 1 [F,T,F,F,T] h688 = true := rfl
private def t689 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,F,F,T,F] t689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,F,F,T,T] t690 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t690
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,F,F,T] t687 = true := checkShortTree_node_of h688_ok t689_ok t690_ok
private def t684 : ShortTree := SN (some h685) t686 t687
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,F,F] t684 = true := checkShortTree_node_of h685_ok t686_ok t687_ok
private def t691 : ShortTree := (PL 4 0)
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,F,T] t691 = true := rfl
private def t682 : ShortTree := SN (some h683) t684 t691
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,F] t682 = true := checkShortTree_node_of h683_ok t684_ok t691_ok
private def t692 : ShortTree := (PL 4 0)
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T,T] t692 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t692
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F,T] t680 = true := checkShortTree_node_of h681_ok t682_ok t692_ok
private def t677 : ShortTree := SN (some h678) t679 t680
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [F] t677 = true := checkShortTree_node_of h678_ok t679_ok t680_ok
private def t693 : ShortTree := (PL 4 0)
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [T] t693 = true := rfl
private def t676 : ShortTree := SN none t677 t693
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2016 1 T [] t676 = true := checkShortTree_node_of rfl t677_ok t693_ok
private theorem st_2016_ok : ∃ st mv, certSigmaS10Tbl.get 2016 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2016) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t676) rfl (checkSigmaMove_freeze_of rfl rfl t676_ok)

private def st_2017 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 1)
private def h696 : HereWit := (DF 2)
private theorem h696_ok : checkHereWit certSigmaS10Tbl st_2017 1 [F] h696 = true := rfl
private def t697 : ShortTree := (PL 2 1)
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,F] t697 = true := rfl
private def h699 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h699_ok : checkHereWit certSigmaS10Tbl st_2017 1 [F,T] h699 = true := rfl
private def h701 : HereWit := (DF 4)
private theorem h701_ok : checkHereWit certSigmaS10Tbl st_2017 1 [F,T,F] h701 = true := rfl
private def h703 : HereWit := (DF 2)
private theorem h703_ok : checkHereWit certSigmaS10Tbl st_2017 1 [F,T,F,F] h703 = true := rfl
private def t704 : ShortTree := PF
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,F,F,F] t704 = true := rfl
private def h706 : HereWit := (DF 4)
private theorem h706_ok : checkHereWit certSigmaS10Tbl st_2017 1 [F,T,F,F,T] h706 = true := rfl
private def t707 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,F,F,T,F] t707 = true := rfl
private def t708 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,F,F,T,T] t708 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t708
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,F,F,T] t705 = true := checkShortTree_node_of h706_ok t707_ok t708_ok
private def t702 : ShortTree := SN (some h703) t704 t705
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,F,F] t702 = true := checkShortTree_node_of h703_ok t704_ok t705_ok
private def t709 : ShortTree := (PL 4 0)
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,F,T] t709 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t709
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,F] t700 = true := checkShortTree_node_of h701_ok t702_ok t709_ok
private def t710 : ShortTree := (PL 4 0)
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T,T] t710 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t710
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t710_ok
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [F] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t711 : ShortTree := (PL 4 0)
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [T] t711 = true := rfl
private def t694 : ShortTree := SN none t695 t711
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_2017 1 T [] t694 = true := checkShortTree_node_of rfl t695_ok t711_ok
private theorem st_2017_ok : ∃ st mv, certSigmaS10Tbl.get 2017 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2017) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t694) rfl (checkSigmaMove_freeze_of rfl rfl t694_ok)

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 2018 sl23 = true := rfl

private def st_2019 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 1)
private def t712 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2019 1 F [] t712 = true := rfl
private theorem st_2019_ok : ∃ st mv, certSigmaS10Tbl.get 2019 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2019) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t712) rfl (checkSigmaMove_freeze_of rfl rfl t712_ok)

private def sl24 : List SigmaMove := [
  (MF 1 T (LS (SW 2652 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 2020 sl24 = true := rfl

private def st_2021 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 1)
private def t714 : ShortTree := (PR 4 0)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [F] t714 = true := rfl
private def h716 : HereWit := (DF 4)
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_2021 1 [T] h716 = true := rfl
private def h718 : HereWit := (DF 4)
private theorem h718_ok : checkHereWit certSigmaS10Tbl st_2021 1 [F,T] h718 = true := rfl
private def h720 : HereWit := (DF 2)
private theorem h720_ok : checkHereWit certSigmaS10Tbl st_2021 1 [F,F,T] h720 = true := rfl
private def t721 : ShortTree := PF
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [F,F,F,T] t721 = true := rfl
private def h723 : HereWit := (DF 4)
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_2021 1 [T,F,F,T] h723 = true := rfl
private def h725 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h725_ok : checkHereWit certSigmaS10Tbl st_2021 1 [F,T,F,F,T] h725 = true := rfl
private def t726 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 4)))) PF) PF)))
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [F,F,T,F,F,T] t726 = true := rfl
private def t727 : ShortTree := PF
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [T,F,T,F,F,T] t727 = true := rfl
private def t724 : ShortTree := SN (some h725) t726 t727
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [F,T,F,F,T] t724 = true := checkShortTree_node_of h725_ok t726_ok t727_ok
private def t728 : ShortTree := (PR 4 0)
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [T,T,F,F,T] t728 = true := rfl
private def t722 : ShortTree := SN (some h723) t724 t728
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [T,F,F,T] t722 = true := checkShortTree_node_of h723_ok t724_ok t728_ok
private def t719 : ShortTree := SN (some h720) t721 t722
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [F,F,T] t719 = true := checkShortTree_node_of h720_ok t721_ok t722_ok
private def t729 : ShortTree := (PR 2 2)
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [T,F,T] t729 = true := rfl
private def t717 : ShortTree := SN (some h718) t719 t729
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [F,T] t717 = true := checkShortTree_node_of h718_ok t719_ok t729_ok
private def t730 : ShortTree := (PR 4 0)
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [T,T] t730 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t730
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [T] t715 = true := checkShortTree_node_of h716_ok t717_ok t730_ok
private def t713 : ShortTree := SN none t714 t715
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_2021 1 F [] t713 = true := checkShortTree_node_of rfl t714_ok t715_ok
private theorem st_2021_ok : ∃ st mv, certSigmaS10Tbl.get 2021 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2021) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t713) rfl (checkSigmaMove_freeze_of rfl rfl t713_ok)

private def st_2022 : SState := (SS [(SF [0] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F]] [] [F])] 1)
private def h733 : HereWit := (DF 2)
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_2022 1 [F] h733 = true := rfl
private def t734 : ShortTree := (PL 2 1)
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,F] t734 = true := rfl
private def h736 : HereWit := (DF 4)
private theorem h736_ok : checkHereWit certSigmaS10Tbl st_2022 1 [F,T] h736 = true := rfl
private def t737 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,T,F] t737 = true := rfl
private def h739 : HereWit := (DF 4)
private theorem h739_ok : checkHereWit certSigmaS10Tbl st_2022 1 [F,T,T] h739 = true := rfl
private def h741 : HereWit := (DF 4)
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_2022 1 [F,T,T,F] h741 = true := rfl
private def t742 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,T,T,F,F] t742 = true := rfl
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,T,T,F,T] t743 = true := rfl
private def t740 : ShortTree := SN (some h741) t742 t743
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,T,T,F] t740 = true := checkShortTree_node_of h741_ok t742_ok t743_ok
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,T,T,T] t744 = true := rfl
private def t738 : ShortTree := SN (some h739) t740 t744
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,T,T] t738 = true := checkShortTree_node_of h739_ok t740_ok t744_ok
private def t735 : ShortTree := SN (some h736) t737 t738
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F,T] t735 = true := checkShortTree_node_of h736_ok t737_ok t738_ok
private def t732 : ShortTree := SN (some h733) t734 t735
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [F] t732 = true := checkShortTree_node_of h733_ok t734_ok t735_ok
private def t745 : ShortTree := (PL 4 0)
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [T] t745 = true := rfl
private def t731 : ShortTree := SN none t732 t745
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2022 1 T [] t731 = true := checkShortTree_node_of rfl t732_ok t745_ok
private theorem st_2022_ok : ∃ st mv, certSigmaS10Tbl.get 2022 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2022) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t731) rfl (checkSigmaMove_freeze_of rfl rfl t731_ok)

private def st_2023 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F]] [] [F])] 1)
private def h748 : HereWit := (DF 2)
private theorem h748_ok : checkHereWit certSigmaS10Tbl st_2023 1 [F] h748 = true := rfl
private def t749 : ShortTree := (PL 2 1)
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_2023 1 T [F,F] t749 = true := rfl
private def h751 : HereWit := (DF 4)
private theorem h751_ok : checkHereWit certSigmaS10Tbl st_2023 1 [F,T] h751 = true := rfl
private def t752 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 2645 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) PF))) PF) PF)))
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_2023 1 T [F,T,F] t752 = true := rfl
private def t753 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 2654 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2655 0 2 0 0 [0,4,1,2,3,6,5,8,7]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2023 1 T [F,T,T] t753 = true := rfl
private def t750 : ShortTree := SN (some h751) t752 t753
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_2023 1 T [F,T] t750 = true := checkShortTree_node_of h751_ok t752_ok t753_ok
private def t747 : ShortTree := SN (some h748) t749 t750
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2023 1 T [F] t747 = true := checkShortTree_node_of h748_ok t749_ok t750_ok
private def t754 : ShortTree := (PL 4 0)
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2023 1 T [T] t754 = true := rfl
private def t746 : ShortTree := SN none t747 t754
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_2023 1 T [] t746 = true := checkShortTree_node_of rfl t747_ok t754_ok
private theorem st_2023_ok : ∃ st mv, certSigmaS10Tbl.get 2023 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2023) (mv := MF 1 T (LS (SW 2653 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t746) rfl (checkSigmaMove_freeze_of rfl rfl t746_ok)

private def st_2024 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t756 : ShortTree := (PR 4 0)
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2024 1 F [F] t756 = true := rfl
private def h758 : HereWit := (DF 4)
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_2024 1 [T] h758 = true := rfl
private def t759 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (HS (SW 2657 0 0 0 0 [0,4,1,2,3]))) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_2024 1 F [F,T] t759 = true := rfl
private def t760 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_2024 1 F [T,T] t760 = true := rfl
private def t757 : ShortTree := SN (some h758) t759 t760
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_2024 1 F [T] t757 = true := checkShortTree_node_of h758_ok t759_ok t760_ok
private def t755 : ShortTree := SN none t756 t757
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_2024 1 F [] t755 = true := checkShortTree_node_of rfl t756_ok t757_ok
private theorem st_2024_ok : ∃ st mv, certSigmaS10Tbl.get 2024 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2024) (mv := MF 1 F (LS (SW 2656 1 0 0 0 [4,5,7,6,0,1,3,2])) t755) rfl (checkSigmaMove_freeze_of rfl rfl t755_ok)

private def st_2025 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def h763 : HereWit := (DF 3)
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_2025 2 [F] h763 = true := rfl
private def t764 : ShortTree := (PR 3 2)
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [F,F] t764 = true := rfl
private def h766 : HereWit := (DF 7)
private theorem h766_ok : checkHereWit certSigmaS10Tbl st_2025 2 [T,F] h766 = true := rfl
private def t767 : ShortTree := (PR 7 0)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [F,T,F] t767 = true := rfl
private def h769 : HereWit := (DF 7)
private theorem h769_ok : checkHereWit certSigmaS10Tbl st_2025 2 [T,T,F] h769 = true := rfl
private def h771 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))
private theorem h771_ok : checkHereWit certSigmaS10Tbl st_2025 2 [F,T,T,F] h771 = true := rfl
private def h773 : HereWit := (DF 3)
private theorem h773_ok : checkHereWit certSigmaS10Tbl st_2025 2 [F,F,T,T,F] h773 = true := rfl
private def t774 : ShortTree := PF
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [F,F,F,T,T,F] t774 = true := rfl
private def h776 : HereWit := (DF 7)
private theorem h776_ok : checkHereWit certSigmaS10Tbl st_2025 2 [T,F,F,T,T,F] h776 = true := rfl
private def t777 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 3)) PF) PF))) PF)
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [F,T,F,F,T,T,F] t777 = true := rfl
private def t778 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [T,T,F,F,T,T,F] t778 = true := rfl
private def t775 : ShortTree := SN (some h776) t777 t778
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [T,F,F,T,T,F] t775 = true := checkShortTree_node_of h776_ok t777_ok t778_ok
private def t772 : ShortTree := SN (some h773) t774 t775
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [F,F,T,T,F] t772 = true := checkShortTree_node_of h773_ok t774_ok t775_ok
private def t779 : ShortTree := (PR 7 0)
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [T,F,T,T,F] t779 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t779
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [F,T,T,F] t770 = true := checkShortTree_node_of h771_ok t772_ok t779_ok
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [T,T,T,F] t780 = true := rfl
private def t768 : ShortTree := SN (some h769) t770 t780
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [T,T,F] t768 = true := checkShortTree_node_of h769_ok t770_ok t780_ok
private def t765 : ShortTree := SN (some h766) t767 t768
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [T,F] t765 = true := checkShortTree_node_of h766_ok t767_ok t768_ok
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [F] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t781 : ShortTree := (PR 7 0)
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [T] t781 = true := rfl
private def t761 : ShortTree := SN none t762 t781
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_2025 2 F [] t761 = true := checkShortTree_node_of rfl t762_ok t781_ok
private theorem st_2025_ok : ∃ st mv, certSigmaS10Tbl.get 2025 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2025) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t761) rfl (checkSigmaMove_freeze_of rfl rfl t761_ok)

private def st_2026 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def t783 : ShortTree := (PR 7 0)
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [F] t783 = true := rfl
private def h785 : HereWit := (DF 7)
private theorem h785_ok : checkHereWit certSigmaS10Tbl st_2026 2 [T] h785 = true := rfl
private def t786 : ShortTree := (PR 7 0)
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [F,T] t786 = true := rfl
private def h788 : HereWit := (DF 7)
private theorem h788_ok : checkHereWit certSigmaS10Tbl st_2026 2 [T,T] h788 = true := rfl
private def h790 : HereWit := (DF 7)
private theorem h790_ok : checkHereWit certSigmaS10Tbl st_2026 2 [F,T,T] h790 = true := rfl
private def h792 : HereWit := (DF 3)
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_2026 2 [F,F,T,T] h792 = true := rfl
private def t793 : ShortTree := PF
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [F,F,F,T,T] t793 = true := rfl
private def h795 : HereWit := (DF 7)
private theorem h795_ok : checkHereWit certSigmaS10Tbl st_2026 2 [T,F,F,T,T] h795 = true := rfl
private def t796 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [F,T,F,F,T,T] t796 = true := rfl
private def t797 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [T,T,F,F,T,T] t797 = true := rfl
private def t794 : ShortTree := SN (some h795) t796 t797
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [T,F,F,T,T] t794 = true := checkShortTree_node_of h795_ok t796_ok t797_ok
private def t791 : ShortTree := SN (some h792) t793 t794
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [F,F,T,T] t791 = true := checkShortTree_node_of h792_ok t793_ok t794_ok
private def t798 : ShortTree := (PR 7 0)
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [T,F,T,T] t798 = true := rfl
private def t789 : ShortTree := SN (some h790) t791 t798
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [F,T,T] t789 = true := checkShortTree_node_of h790_ok t791_ok t798_ok
private def t799 : ShortTree := PF
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [T,T,T] t799 = true := rfl
private def t787 : ShortTree := SN (some h788) t789 t799
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [T,T] t787 = true := checkShortTree_node_of h788_ok t789_ok t799_ok
private def t784 : ShortTree := SN (some h785) t786 t787
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [T] t784 = true := checkShortTree_node_of h785_ok t786_ok t787_ok
private def t782 : ShortTree := SN none t783 t784
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_2026 2 F [] t782 = true := checkShortTree_node_of rfl t783_ok t784_ok
private theorem st_2026_ok : ∃ st mv, certSigmaS10Tbl.get 2026 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2026) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) t782) rfl (checkSigmaMove_freeze_of rfl rfl t782_ok)

private def st_2027 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def h802 : HereWit := (DF 3)
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_2027 2 [F] h802 = true := rfl
private def t803 : ShortTree := (PL 3 1)
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,F] t803 = true := rfl
private def h805 : HereWit := (DF 7)
private theorem h805_ok : checkHereWit certSigmaS10Tbl st_2027 2 [F,T] h805 = true := rfl
private def h807 : HereWit := (DF 7)
private theorem h807_ok : checkHereWit certSigmaS10Tbl st_2027 2 [F,T,F] h807 = true := rfl
private def t808 : ShortTree := (PL 7 0)
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,F,F] t808 = true := rfl
private def h810 : HereWit := (DF 3)
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_2027 2 [F,T,F,T] h810 = true := rfl
private def t811 : ShortTree := PF
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,F,T,F] t811 = true := rfl
private def h813 : HereWit := (DF 7)
private theorem h813_ok : checkHereWit certSigmaS10Tbl st_2027 2 [F,T,F,T,T] h813 = true := rfl
private def t814 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,F,T,T,F] t814 = true := rfl
private def t815 : ShortTree := PF
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,F,T,T,T] t815 = true := rfl
private def t812 : ShortTree := SN (some h813) t814 t815
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,F,T,T] t812 = true := checkShortTree_node_of h813_ok t814_ok t815_ok
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,F,T] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,F] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t816 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T,T] t816 = true := rfl
private def t804 : ShortTree := SN (some h805) t806 t816
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F,T] t804 = true := checkShortTree_node_of h805_ok t806_ok t816_ok
private def t801 : ShortTree := SN (some h802) t803 t804
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [F] t801 = true := checkShortTree_node_of h802_ok t803_ok t804_ok
private def t817 : ShortTree := (PL 7 0)
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [T] t817 = true := rfl
private def t800 : ShortTree := SN none t801 t817
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_2027 2 T [] t800 = true := checkShortTree_node_of rfl t801_ok t817_ok
private theorem st_2027_ok : ∃ st mv, certSigmaS10Tbl.get 2027 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2027) (mv := MF 2 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t800) rfl (checkSigmaMove_freeze_of rfl rfl t800_ok)

private def st_2028 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def h820 : HereWit := (DF 3)
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_2028 2 [F] h820 = true := rfl
private def t821 : ShortTree := (PL 3 1)
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_2028 2 T [F,F] t821 = true := rfl
private def h823 : HereWit := (DF 7)
private theorem h823_ok : checkHereWit certSigmaS10Tbl st_2028 2 [F,T] h823 = true := rfl
private def t824 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2659 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2660 0 1 0 0 [0,3,1,2,7,4,5,6])))) PF) PF))) PF) PF)))
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_2028 2 T [F,T,F] t824 = true := rfl
private def t825 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_2028 2 T [F,T,T] t825 = true := rfl
private def t822 : ShortTree := SN (some h823) t824 t825
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_2028 2 T [F,T] t822 = true := checkShortTree_node_of h823_ok t824_ok t825_ok
private def t819 : ShortTree := SN (some h820) t821 t822
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_2028 2 T [F] t819 = true := checkShortTree_node_of h820_ok t821_ok t822_ok
private def t826 : ShortTree := (PL 7 0)
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_2028 2 T [T] t826 = true := rfl
private def t818 : ShortTree := SN none t819 t826
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_2028 2 T [] t818 = true := checkShortTree_node_of rfl t819_ok t826_ok
private theorem st_2028_ok : ∃ st mv, certSigmaS10Tbl.get 2028 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2028) (mv := MF 2 T (LS (SW 2658 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t818) rfl (checkSigmaMove_freeze_of rfl rfl t818_ok)

private def st_2029 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def t828 : ShortTree := (PR 4 0)
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_2029 1 F [F] t828 = true := rfl
private def h830 : HereWit := (DF 4)
private theorem h830_ok : checkHereWit certSigmaS10Tbl st_2029 1 [T] h830 = true := rfl
private def h832 : HereWit := (DF 4)
private theorem h832_ok : checkHereWit certSigmaS10Tbl st_2029 1 [F,T] h832 = true := rfl
private def t833 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0)))
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_2029 1 F [F,F,T] t833 = true := rfl
private def t834 : ShortTree := (PR 2 2)
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_2029 1 F [T,F,T] t834 = true := rfl
private def t831 : ShortTree := SN (some h832) t833 t834
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_2029 1 F [F,T] t831 = true := checkShortTree_node_of h832_ok t833_ok t834_ok
private def t835 : ShortTree := (PR 4 0)
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_2029 1 F [T,T] t835 = true := rfl
private def t829 : ShortTree := SN (some h830) t831 t835
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_2029 1 F [T] t829 = true := checkShortTree_node_of h830_ok t831_ok t835_ok
private def t827 : ShortTree := SN none t828 t829
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_2029 1 F [] t827 = true := checkShortTree_node_of rfl t828_ok t829_ok
private theorem st_2029_ok : ∃ st mv, certSigmaS10Tbl.get 2029 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2029) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t827) rfl (checkSigmaMove_freeze_of rfl rfl t827_ok)

private def st_2030 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def h838 : HereWit := (DF 2)
private theorem h838_ok : checkHereWit certSigmaS10Tbl st_2030 1 [F] h838 = true := rfl
private def t839 : ShortTree := (PL 2 1)
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,F] t839 = true := rfl
private def h841 : HereWit := (DF 4)
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_2030 1 [F,T] h841 = true := rfl
private def t842 : ShortTree := (PL 4 0)
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,T,F] t842 = true := rfl
private def h844 : HereWit := (DF 4)
private theorem h844_ok : checkHereWit certSigmaS10Tbl st_2030 1 [F,T,T] h844 = true := rfl
private def h846 : HereWit := (DF 4)
private theorem h846_ok : checkHereWit certSigmaS10Tbl st_2030 1 [F,T,T,F] h846 = true := rfl
private def t847 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,T,T,F,F] t847 = true := rfl
private def t848 : ShortTree := PF
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,T,T,F,T] t848 = true := rfl
private def t845 : ShortTree := SN (some h846) t847 t848
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,T,T,F] t845 = true := checkShortTree_node_of h846_ok t847_ok t848_ok
private def t849 : ShortTree := PF
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,T,T,T] t849 = true := rfl
private def t843 : ShortTree := SN (some h844) t845 t849
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,T,T] t843 = true := checkShortTree_node_of h844_ok t845_ok t849_ok
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F,T] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t837 : ShortTree := SN (some h838) t839 t840
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [F] t837 = true := checkShortTree_node_of h838_ok t839_ok t840_ok
private def t850 : ShortTree := (PL 4 0)
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [T] t850 = true := rfl
private def t836 : ShortTree := SN none t837 t850
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_2030 1 T [] t836 = true := checkShortTree_node_of rfl t837_ok t850_ok
private theorem st_2030_ok : ∃ st mv, certSigmaS10Tbl.get 2030 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2030) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t836) rfl (checkSigmaMove_freeze_of rfl rfl t836_ok)

private def st_2031 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 1)
private def t852 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 2662 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_2031 1 T [F] t852 = true := rfl
private def t853 : ShortTree := (PL 4 0)
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_2031 1 T [T] t853 = true := rfl
private def t851 : ShortTree := SN none t852 t853
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_2031 1 T [] t851 = true := checkShortTree_node_of rfl t852_ok t853_ok
private theorem st_2031_ok : ∃ st mv, certSigmaS10Tbl.get 2031 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2031) (mv := MF 1 T (LS (SW 2661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t851) rfl (checkSigmaMove_freeze_of rfl rfl t851_ok)

private def st_2032 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 3)
private def h856 : HereWit := (DF 1)
private theorem h856_ok : checkHereWit certSigmaS10Tbl st_2032 2 [F] h856 = true := rfl
private def t857 : ShortTree := (PL 1 1)
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,F] t857 = true := rfl
private def h859 : HereWit := (DF 7)
private theorem h859_ok : checkHereWit certSigmaS10Tbl st_2032 2 [F,T] h859 = true := rfl
private def t860 : ShortTree := (PL 7 2)
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,T,F] t860 = true := rfl
private def h862_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [3] [] [F,T,T,F] [T,F,T,T,F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,F,T,T,F]] [] [T])] 3)
private def d863_tl : List DesubTree := [(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d863_tl_ok : checkDesubChildren certSigmaS10Tbl h862_st A0 0 F 1 d863_tl = true := rfl
private def d864_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d864_tl_ok : checkDesubChildren certSigmaS10Tbl h862_st (A0.setP 0 0) 1 T 4 d864_tl = true := rfl
private def d865 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d865_ok : checkDesubTree certSigmaS10Tbl h862_st ((A0.setP 0 0).setS 1 3) d865 = true := rfl
private def d864_l3 : List DesubTree := d865 :: d864_tl
private theorem d864_l3_ok : checkDesubChildren certSigmaS10Tbl h862_st (A0.setP 0 0) 1 T 3 d864_l3 = true := checkDesubChildren_cons_of d865_ok d864_tl_ok
private def d866 : DesubTree := (DG 0 0)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl h862_st ((A0.setP 0 0).setS 1 2) d866 = true := rfl
private def d864_l2 : List DesubTree := d866 :: d864_l3
private theorem d864_l2_ok : checkDesubChildren certSigmaS10Tbl h862_st (A0.setP 0 0) 1 T 2 d864_l2 = true := checkDesubChildren_cons_of d866_ok d864_l3_ok
private def d867 : DesubTree := (DG 0 0)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl h862_st ((A0.setP 0 0).setS 1 1) d867 = true := rfl
private def d864_l1 : List DesubTree := d867 :: d864_l2
private theorem d864_l1_ok : checkDesubChildren certSigmaS10Tbl h862_st (A0.setP 0 0) 1 T 1 d864_l1 = true := checkDesubChildren_cons_of d867_ok d864_l2_ok
private def d868 : DesubTree := (DG 0 0)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl h862_st ((A0.setP 0 0).setS 1 0) d868 = true := rfl
private def d864_l0 : List DesubTree := d868 :: d864_l1
private theorem d864_l0_ok : checkDesubChildren certSigmaS10Tbl h862_st (A0.setP 0 0) 1 T 0 d864_l0 = true := checkDesubChildren_cons_of d868_ok d864_l1_ok
private def d864 : DesubTree := BS 1 d864_l0
private theorem d864_ok : checkDesubTree certSigmaS10Tbl h862_st (A0.setP 0 0) d864 = true := checkDesubTree_branchS_of rfl d864_l0_ok
private def d863_l0 : List DesubTree := d864 :: d863_tl
private theorem d863_l0_ok : checkDesubChildren certSigmaS10Tbl h862_st A0 0 F 0 d863_l0 = true := checkDesubChildren_cons_of d864_ok d863_tl_ok
private def d863 : DesubTree := BP 0 d863_l0
private theorem d863_ok : checkDesubTree certSigmaS10Tbl h862_st A0 d863 = true := checkDesubTree_branchP_of rfl d863_l0_ok
private def h862 : HereWit := HD d863
private theorem h862_ok : checkHereWit certSigmaS10Tbl st_2032 2 [F,T,T] h862 = true := checkHereWit_deadDesub_of (st' := h862_st) rfl d863_ok
private def h870_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [3] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,F,T,T,F,F]] [] [T])] 3)
private def d871_tl : List DesubTree := [(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d871_tl_ok : checkDesubChildren certSigmaS10Tbl h870_st A0 0 F 1 d871_tl = true := rfl
private def d872_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d872_tl_ok : checkDesubChildren certSigmaS10Tbl h870_st (A0.setP 0 0) 1 T 4 d872_tl = true := rfl
private def d873 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d873_ok : checkDesubTree certSigmaS10Tbl h870_st ((A0.setP 0 0).setS 1 3) d873 = true := rfl
private def d872_l3 : List DesubTree := d873 :: d872_tl
private theorem d872_l3_ok : checkDesubChildren certSigmaS10Tbl h870_st (A0.setP 0 0) 1 T 3 d872_l3 = true := checkDesubChildren_cons_of d873_ok d872_tl_ok
private def d874 : DesubTree := (DG 0 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl h870_st ((A0.setP 0 0).setS 1 2) d874 = true := rfl
private def d872_l2 : List DesubTree := d874 :: d872_l3
private theorem d872_l2_ok : checkDesubChildren certSigmaS10Tbl h870_st (A0.setP 0 0) 1 T 2 d872_l2 = true := checkDesubChildren_cons_of d874_ok d872_l3_ok
private def d875 : DesubTree := (DG 0 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl h870_st ((A0.setP 0 0).setS 1 1) d875 = true := rfl
private def d872_l1 : List DesubTree := d875 :: d872_l2
private theorem d872_l1_ok : checkDesubChildren certSigmaS10Tbl h870_st (A0.setP 0 0) 1 T 1 d872_l1 = true := checkDesubChildren_cons_of d875_ok d872_l2_ok
private def d876 : DesubTree := (DG 0 0)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl h870_st ((A0.setP 0 0).setS 1 0) d876 = true := rfl
private def d872_l0 : List DesubTree := d876 :: d872_l1
private theorem d872_l0_ok : checkDesubChildren certSigmaS10Tbl h870_st (A0.setP 0 0) 1 T 0 d872_l0 = true := checkDesubChildren_cons_of d876_ok d872_l1_ok
private def d872 : DesubTree := BS 1 d872_l0
private theorem d872_ok : checkDesubTree certSigmaS10Tbl h870_st (A0.setP 0 0) d872 = true := checkDesubTree_branchS_of rfl d872_l0_ok
private def d871_l0 : List DesubTree := d872 :: d871_tl
private theorem d871_l0_ok : checkDesubChildren certSigmaS10Tbl h870_st A0 0 F 0 d871_l0 = true := checkDesubChildren_cons_of d872_ok d871_tl_ok
private def d871 : DesubTree := BP 0 d871_l0
private theorem d871_ok : checkDesubTree certSigmaS10Tbl h870_st A0 d871 = true := checkDesubTree_branchP_of rfl d871_l0_ok
private def h870 : HereWit := HD d871
private theorem h870_ok : checkHereWit certSigmaS10Tbl st_2032 2 [F,T,T,F] h870 = true := checkHereWit_deadDesub_of (st' := h870_st) rfl d871_ok
private def t877 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 2664 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SN (some (DF 7)) (PL 7 2) (PL 1 1)) (PL 1 1)))
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,T,T,F,F] t877 = true := rfl
private def t878 : ShortTree := PF
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,T,T,F,T] t878 = true := rfl
private def t869 : ShortTree := SN (some h870) t877 t878
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,T,T,F] t869 = true := checkShortTree_node_of h870_ok t877_ok t878_ok
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,T,T,T] t879 = true := rfl
private def t861 : ShortTree := SN (some h862) t869 t879
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,T,T] t861 = true := checkShortTree_node_of h862_ok t869_ok t879_ok
private def t858 : ShortTree := SN (some h859) t860 t861
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F,T] t858 = true := checkShortTree_node_of h859_ok t860_ok t861_ok
private def t855 : ShortTree := SN (some h856) t857 t858
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [F] t855 = true := checkShortTree_node_of h856_ok t857_ok t858_ok
private def h881 : HereWit := (HS (SW 3738 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h881_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T] h881 = true := rfl
private def h883_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [0] [] [T,F,F] [F,T,F,F]),(SF [3] [] [T,F,F] [T,T,F,F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F]] [] [T])] 3)
private def d884_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d884_tl_ok : checkDesubChildren certSigmaS10Tbl h883_st A0 0 F 4 d884_tl = true := rfl
private def d885 : DesubTree := (DR 6)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl h883_st (A0.setP 0 3) d885 = true := rfl
private def d884_l3 : List DesubTree := d885 :: d884_tl
private theorem d884_l3_ok : checkDesubChildren certSigmaS10Tbl h883_st A0 0 F 3 d884_l3 = true := checkDesubChildren_cons_of d885_ok d884_tl_ok
private def d886 : DesubTree := (DR 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl h883_st (A0.setP 0 2) d886 = true := rfl
private def d884_l2 : List DesubTree := d886 :: d884_l3
private theorem d884_l2_ok : checkDesubChildren certSigmaS10Tbl h883_st A0 0 F 2 d884_l2 = true := checkDesubChildren_cons_of d886_ok d884_l3_ok
private def d887 : DesubTree := (DR 6)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl h883_st (A0.setP 0 1) d887 = true := rfl
private def d884_l1 : List DesubTree := d887 :: d884_l2
private theorem d884_l1_ok : checkDesubChildren certSigmaS10Tbl h883_st A0 0 F 1 d884_l1 = true := checkDesubChildren_cons_of d887_ok d884_l2_ok
private def d888 : DesubTree := (DR 6)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl h883_st (A0.setP 0 0) d888 = true := rfl
private def d884_l0 : List DesubTree := d888 :: d884_l1
private theorem d884_l0_ok : checkDesubChildren certSigmaS10Tbl h883_st A0 0 F 0 d884_l0 = true := checkDesubChildren_cons_of d888_ok d884_l1_ok
private def d884 : DesubTree := BP 0 d884_l0
private theorem d884_ok : checkDesubTree certSigmaS10Tbl h883_st A0 d884 = true := checkDesubTree_branchP_of rfl d884_l0_ok
private def h883 : HereWit := HD d884
private theorem h883_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F] h883 = true := checkHereWit_deadDesub_of (st' := h883_st) rfl d884_ok
private def h890 : HereWit := (DF 1)
private theorem h890_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F] h890 = true := rfl
private def t891 : ShortTree := PF
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,F] t891 = true := rfl
private def h893 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h893_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T] h893 = true := rfl
private def h895 : HereWit := (DF 1)
private theorem h895_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,F] h895 = true := rfl
private def t896 : ShortTree := (PL 1 1)
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,F] t896 = true := rfl
private def h898 : HereWit := (DF 1)
private theorem h898_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,F,T] h898 = true := rfl
private def t899 : ShortTree := PF
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,F] t899 = true := rfl
private def h901_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [3] [] [T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T,F]] [] [T])] 3)
private def d902_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d902_tl_ok : checkDesubChildren certSigmaS10Tbl h901_st A0 0 F 4 d902_tl = true := rfl
private def d903 : DesubTree := (DR 6)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl h901_st (A0.setP 0 3) d903 = true := rfl
private def d902_l3 : List DesubTree := d903 :: d902_tl
private theorem d902_l3_ok : checkDesubChildren certSigmaS10Tbl h901_st A0 0 F 3 d902_l3 = true := checkDesubChildren_cons_of d903_ok d902_tl_ok
private def d904 : DesubTree := (DR 0)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl h901_st (A0.setP 0 2) d904 = true := rfl
private def d902_l2 : List DesubTree := d904 :: d902_l3
private theorem d902_l2_ok : checkDesubChildren certSigmaS10Tbl h901_st A0 0 F 2 d902_l2 = true := checkDesubChildren_cons_of d904_ok d902_l3_ok
private def d905 : DesubTree := (DR 6)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl h901_st (A0.setP 0 1) d905 = true := rfl
private def d902_l1 : List DesubTree := d905 :: d902_l2
private theorem d902_l1_ok : checkDesubChildren certSigmaS10Tbl h901_st A0 0 F 1 d902_l1 = true := checkDesubChildren_cons_of d905_ok d902_l2_ok
private def d906 : DesubTree := (DR 6)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl h901_st (A0.setP 0 0) d906 = true := rfl
private def d902_l0 : List DesubTree := d906 :: d902_l1
private theorem d902_l0_ok : checkDesubChildren certSigmaS10Tbl h901_st A0 0 F 0 d902_l0 = true := checkDesubChildren_cons_of d906_ok d902_l1_ok
private def d902 : DesubTree := BP 0 d902_l0
private theorem d902_ok : checkDesubTree certSigmaS10Tbl h901_st A0 d902 = true := checkDesubTree_branchP_of rfl d902_l0_ok
private def h901 : HereWit := HD d902
private theorem h901_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,F,T,T] h901 = true := checkHereWit_deadDesub_of (st' := h901_st) rfl d902_ok
private def h908_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T,F,F]] [] [T])] 3)
private def d909_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d909_tl_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 0 F 4 d909_tl = true := rfl
private def d910 : DesubTree := (DR 6)
private theorem d910_ok : checkDesubTree certSigmaS10Tbl h908_st (A0.setP 0 3) d910 = true := rfl
private def d909_l3 : List DesubTree := d910 :: d909_tl
private theorem d909_l3_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 0 F 3 d909_l3 = true := checkDesubChildren_cons_of d910_ok d909_tl_ok
private def d911 : DesubTree := (DR 0)
private theorem d911_ok : checkDesubTree certSigmaS10Tbl h908_st (A0.setP 0 2) d911 = true := rfl
private def d909_l2 : List DesubTree := d911 :: d909_l3
private theorem d909_l2_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 0 F 2 d909_l2 = true := checkDesubChildren_cons_of d911_ok d909_l3_ok
private def d912 : DesubTree := (DR 6)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl h908_st (A0.setP 0 1) d912 = true := rfl
private def d909_l1 : List DesubTree := d912 :: d909_l2
private theorem d909_l1_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 0 F 1 d909_l1 = true := checkDesubChildren_cons_of d912_ok d909_l2_ok
private def d913 : DesubTree := (DR 6)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl h908_st (A0.setP 0 0) d913 = true := rfl
private def d909_l0 : List DesubTree := d913 :: d909_l1
private theorem d909_l0_ok : checkDesubChildren certSigmaS10Tbl h908_st A0 0 F 0 d909_l0 = true := checkDesubChildren_cons_of d913_ok d909_l1_ok
private def d909 : DesubTree := BP 0 d909_l0
private theorem d909_ok : checkDesubTree certSigmaS10Tbl h908_st A0 d909 = true := checkDesubTree_branchP_of rfl d909_l0_ok
private def h908 : HereWit := HD d909
private theorem h908_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,F,T,T,F] h908 = true := checkHereWit_deadDesub_of (st' := h908_st) rfl d909_ok
private def h915 : HereWit := (DF 1)
private theorem h915_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,F,T,T,F,F] h915 = true := rfl
private def t916 : ShortTree := PF
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,F,F] t916 = true := rfl
private def h918 : HereWit := (DF 7)
private theorem h918_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,F,T,T,F,F,T] h918 = true := rfl
private def t919 : ShortTree := (PL 7 2)
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,F,T,F] t919 = true := rfl
private def h921 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h921_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,F,T,T,F,F,T,T] h921 = true := rfl
private def t922 : ShortTree := (SL (HS (SW 2665 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t922_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,F,T,T,F] t922 = true := rfl
private def t923 : ShortTree := PF
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,F,T,T,T] t923 = true := rfl
private def t920 : ShortTree := SN (some h921) t922 t923
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,F,T,T] t920 = true := checkShortTree_node_of h921_ok t922_ok t923_ok
private def t917 : ShortTree := SN (some h918) t919 t920
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,F,T] t917 = true := checkShortTree_node_of h918_ok t919_ok t920_ok
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,F] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def t924 : ShortTree := PF
private theorem t924_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F,T] t924 = true := rfl
private def t907 : ShortTree := SN (some h908) t914 t924
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,F] t907 = true := checkShortTree_node_of h908_ok t914_ok t924_ok
private def t925 : ShortTree := PF
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T,T] t925 = true := rfl
private def t900 : ShortTree := SN (some h901) t907 t925
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T,T] t900 = true := checkShortTree_node_of h901_ok t907_ok t925_ok
private def t897 : ShortTree := SN (some h898) t899 t900
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F,T] t897 = true := checkShortTree_node_of h898_ok t899_ok t900_ok
private def t894 : ShortTree := SN (some h895) t896 t897
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,F] t894 = true := checkShortTree_node_of h895_ok t896_ok t897_ok
private def h927 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h927_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,T] h927 = true := rfl
private def h929 : HereWit := (HS (SW 2666 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h929_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,T,F] h929 = true := rfl
private def h931 : HereWit := (DF 1)
private theorem h931_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,T,F,F] h931 = true := rfl
private def t932 : ShortTree := PF
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,F] t932 = true := rfl
private def h934 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h934_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,T,F,F,T] h934 = true := rfl
private def h936 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h936_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,T,F,F,T,F] h936 = true := rfl
private def h938 : HereWit := (DF 1)
private theorem h938_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,T,F,F,T,F,F] h938 = true := rfl
private def t939 : ShortTree := PF
private theorem t939_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,F,F,F] t939 = true := rfl
private def h941 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h941_ok : checkHereWit certSigmaS10Tbl st_2032 2 [T,F,F,T,T,F,F,T,F,F,T] h941 = true := rfl
private def t942 : ShortTree := (SL (DF 1))
private theorem t942_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,F,F,T,F] t942 = true := rfl
private def t943 : ShortTree := (PL 1 1)
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,F,F,T,T] t943 = true := rfl
private def t940 : ShortTree := SN (some h941) t942 t943
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,F,F,T] t940 = true := checkShortTree_node_of h941_ok t942_ok t943_ok
private def t937 : ShortTree := SN (some h938) t939 t940
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,F,F] t937 = true := checkShortTree_node_of h938_ok t939_ok t940_ok
private def t944 : ShortTree := PF
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,F,T] t944 = true := rfl
private def t935 : ShortTree := SN (some h936) t937 t944
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,F] t935 = true := checkShortTree_node_of h936_ok t937_ok t944_ok
private def t945 : ShortTree := PF
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T,T] t945 = true := rfl
private def t933 : ShortTree := SN (some h934) t935 t945
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F,T] t933 = true := checkShortTree_node_of h934_ok t935_ok t945_ok
private def t930 : ShortTree := SN (some h931) t932 t933
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,F] t930 = true := checkShortTree_node_of h931_ok t932_ok t933_ok
private def t946 : ShortTree := PF
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F,T] t946 = true := rfl
private def t928 : ShortTree := SN (some h929) t930 t946
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,F] t928 = true := checkShortTree_node_of h929_ok t930_ok t946_ok
private def t947 : ShortTree := PF
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T,T] t947 = true := rfl
private def t926 : ShortTree := SN (some h927) t928 t947
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T,T] t926 = true := checkShortTree_node_of h927_ok t928_ok t947_ok
private def t892 : ShortTree := SN (some h893) t894 t926
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F,T] t892 = true := checkShortTree_node_of h893_ok t894_ok t926_ok
private def t889 : ShortTree := SN (some h890) t891 t892
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,F] t889 = true := checkShortTree_node_of h890_ok t891_ok t892_ok
private def t948 : ShortTree := (PL 7 2)
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F,T] t948 = true := rfl
private def t882 : ShortTree := SN (some h883) t889 t948
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,F] t882 = true := checkShortTree_node_of h883_ok t889_ok t948_ok
private def t949 : ShortTree := (PL 7 2)
private theorem t949_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T,T] t949 = true := rfl
private def t880 : ShortTree := SN (some h881) t882 t949
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [T] t880 = true := checkShortTree_node_of h881_ok t882_ok t949_ok
private def t854 : ShortTree := SN none t855 t880
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_2032 2 T [] t854 = true := checkShortTree_node_of rfl t855_ok t880_ok
private theorem st_2032_ok : ∃ st mv, certSigmaS10Tbl.get 2032 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2032) (mv := MF 2 T (LS (SW 2663 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t854) rfl (checkSigmaMove_freeze_of rfl rfl t854_ok)

private def st_2033 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F] [T,F,T,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F]] [] [T])] 1)
private def lst_2033 : SState := ⟨st_2033.frags, setBit4 st_2033.lmask 1⟩
private def d950_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d950_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2033 A0 0 F 1 d950_tl = true := rfl
private def d951_tl : List DesubTree := [(DG 2 0),(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d951_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2033 (A0.setP 0 0) 1 T 4 d951_tl = true := rfl
private def d952 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d952_ok : checkDesubTree certSigmaS10Tbl lst_2033 ((A0.setP 0 0).setS 1 3) d952 = true := rfl
private def d951_l3 : List DesubTree := d952 :: d951_tl
private theorem d951_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2033 (A0.setP 0 0) 1 T 3 d951_l3 = true := checkDesubChildren_cons_of d952_ok d951_tl_ok
private def d953 : DesubTree := (DG 2 0)
private theorem d953_ok : checkDesubTree certSigmaS10Tbl lst_2033 ((A0.setP 0 0).setS 1 2) d953 = true := rfl
private def d951_l2 : List DesubTree := d953 :: d951_l3
private theorem d951_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2033 (A0.setP 0 0) 1 T 2 d951_l2 = true := checkDesubChildren_cons_of d953_ok d951_l3_ok
private def d954 : DesubTree := (DG 2 0)
private theorem d954_ok : checkDesubTree certSigmaS10Tbl lst_2033 ((A0.setP 0 0).setS 1 1) d954 = true := rfl
private def d951_l1 : List DesubTree := d954 :: d951_l2
private theorem d951_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2033 (A0.setP 0 0) 1 T 1 d951_l1 = true := checkDesubChildren_cons_of d954_ok d951_l2_ok
private def d955 : DesubTree := (DG 2 0)
private theorem d955_ok : checkDesubTree certSigmaS10Tbl lst_2033 ((A0.setP 0 0).setS 1 0) d955 = true := rfl
private def d951_l0 : List DesubTree := d955 :: d951_l1
private theorem d951_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2033 (A0.setP 0 0) 1 T 0 d951_l0 = true := checkDesubChildren_cons_of d955_ok d951_l1_ok
private def d951 : DesubTree := BS 1 d951_l0
private theorem d951_ok : checkDesubTree certSigmaS10Tbl lst_2033 (A0.setP 0 0) d951 = true := checkDesubTree_branchS_of rfl d951_l0_ok
private def d950_l0 : List DesubTree := d951 :: d950_tl
private theorem d950_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2033 A0 0 F 0 d950_l0 = true := checkDesubChildren_cons_of d951_ok d950_tl_ok
private def d950 : DesubTree := BP 0 d950_l0
private theorem d950_ok : checkDesubTree certSigmaS10Tbl lst_2033 A0 d950 = true := checkDesubTree_branchP_of rfl d950_l0_ok
private def t957 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 6)) (PL 6 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t957_ok : checkShortTree certSigmaS10Tbl st_2033 1 T [F] t957 = true := rfl
private def t958 : ShortTree := (PL 4 0)
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_2033 1 T [T] t958 = true := rfl
private def t956 : ShortTree := SN none t957 t958
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_2033 1 T [] t956 = true := checkShortTree_node_of rfl t957_ok t958_ok
private theorem st_2033_ok : ∃ st mv, certSigmaS10Tbl.get 2033 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2033) (mv := MF 1 T (LD d950) t956) rfl (checkSigmaMove_freeze_of rfl d950_ok t956_ok)

private def st_2034 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T])] 1)
private def h961 : HereWit := (DF 7)
private theorem h961_ok : checkHereWit certSigmaS10Tbl st_2034 2 [F] h961 = true := rfl
private def h963 : HereWit := (DF 3)
private theorem h963_ok : checkHereWit certSigmaS10Tbl st_2034 2 [F,F] h963 = true := rfl
private def t964 : ShortTree := PF
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [F,F,F] t964 = true := rfl
private def h966 : HereWit := (DF 9)
private theorem h966_ok : checkHereWit certSigmaS10Tbl st_2034 2 [T,F,F] h966 = true := rfl
private def h968 : HereWit := (DF 7)
private theorem h968_ok : checkHereWit certSigmaS10Tbl st_2034 2 [F,T,F,F] h968 = true := rfl
private def h970 : HereWit := (DF 3)
private theorem h970_ok : checkHereWit certSigmaS10Tbl st_2034 2 [F,F,T,F,F] h970 = true := rfl
private def t971 : ShortTree := PF
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [F,F,F,T,F,F] t971 = true := rfl
private def h973 : HereWit := (DF 3)
private theorem h973_ok : checkHereWit certSigmaS10Tbl st_2034 2 [T,F,F,T,F,F] h973 = true := rfl
private def t974 : ShortTree := PF
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [F,T,F,F,T,F,F] t974 = true := rfl
private def t975 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 3)) PF) (SN (some (DF 7)) (SL (DF 3)) PF))) PF) PF)
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [T,T,F,F,T,F,F] t975 = true := rfl
private def t972 : ShortTree := SN (some h973) t974 t975
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [T,F,F,T,F,F] t972 = true := checkShortTree_node_of h973_ok t974_ok t975_ok
private def t969 : ShortTree := SN (some h970) t971 t972
private theorem t969_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [F,F,T,F,F] t969 = true := checkShortTree_node_of h970_ok t971_ok t972_ok
private def t976 : ShortTree := PF
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [T,F,T,F,F] t976 = true := rfl
private def t967 : ShortTree := SN (some h968) t969 t976
private theorem t967_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [F,T,F,F] t967 = true := checkShortTree_node_of h968_ok t969_ok t976_ok
private def t977 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [T,T,F,F] t977 = true := rfl
private def t965 : ShortTree := SN (some h966) t967 t977
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [T,F,F] t965 = true := checkShortTree_node_of h966_ok t967_ok t977_ok
private def t962 : ShortTree := SN (some h963) t964 t965
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [F,F] t962 = true := checkShortTree_node_of h963_ok t964_ok t965_ok
private def t978 : ShortTree := (PR 7 0)
private theorem t978_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [T,F] t978 = true := rfl
private def t960 : ShortTree := SN (some h961) t962 t978
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [F] t960 = true := checkShortTree_node_of h961_ok t962_ok t978_ok
private def t979 : ShortTree := (PR 7 0)
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [T] t979 = true := rfl
private def t959 : ShortTree := SN none t960 t979
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_2034 2 F [] t959 = true := checkShortTree_node_of rfl t960_ok t979_ok
private theorem st_2034_ok : ∃ st mv, certSigmaS10Tbl.get 2034 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2034) (mv := MF 2 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t959) rfl (checkSigmaMove_freeze_of rfl rfl t959_ok)

private def sl25 : List SigmaMove := [
  (MF 1 T (LS (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (PL 4 0) (PL 6 2))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 2035 sl25 = true := rfl

private def st_2036 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def t980 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (PL 4 0) (PL 6 2)))
private theorem t980_ok : checkShortTree certSigmaS10Tbl st_2036 1 T [] t980 = true := rfl
private theorem st_2036_ok : ∃ st mv, certSigmaS10Tbl.get 2036 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2036) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t980) rfl (checkSigmaMove_freeze_of rfl rfl t980_ok)

private def st_2037 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F] [T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T])] 1)
private def lst_2037 : SState := ⟨st_2037.frags, setBit4 st_2037.lmask 1⟩
private def d981_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d981_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2037 A0 0 F 4 d981_tl = true := rfl
private def d982 : DesubTree := (DR 0)
private theorem d982_ok : checkDesubTree certSigmaS10Tbl lst_2037 (A0.setP 0 3) d982 = true := rfl
private def d981_l3 : List DesubTree := d982 :: d981_tl
private theorem d981_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2037 A0 0 F 3 d981_l3 = true := checkDesubChildren_cons_of d982_ok d981_tl_ok
private def d983 : DesubTree := (DR 0)
private theorem d983_ok : checkDesubTree certSigmaS10Tbl lst_2037 (A0.setP 0 2) d983 = true := rfl
private def d981_l2 : List DesubTree := d983 :: d981_l3
private theorem d981_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2037 A0 0 F 2 d981_l2 = true := checkDesubChildren_cons_of d983_ok d981_l3_ok
private def d984 : DesubTree := (DR 0)
private theorem d984_ok : checkDesubTree certSigmaS10Tbl lst_2037 (A0.setP 0 1) d984 = true := rfl
private def d981_l1 : List DesubTree := d984 :: d981_l2
private theorem d981_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2037 A0 0 F 1 d981_l1 = true := checkDesubChildren_cons_of d984_ok d981_l2_ok
private def d985 : DesubTree := (DR 0)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl lst_2037 (A0.setP 0 0) d985 = true := rfl
private def d981_l0 : List DesubTree := d985 :: d981_l1
private theorem d981_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2037 A0 0 F 0 d981_l0 = true := checkDesubChildren_cons_of d985_ok d981_l1_ok
private def d981 : DesubTree := BP 0 d981_l0
private theorem d981_ok : checkDesubTree certSigmaS10Tbl lst_2037 A0 d981 = true := checkDesubTree_branchP_of rfl d981_l0_ok
private def h988 : HereWit := (DF 2)
private theorem h988_ok : checkHereWit certSigmaS10Tbl st_2037 1 [F] h988 = true := rfl
private def t989 : ShortTree := (PR 2 2)
private theorem t989_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [F,F] t989 = true := rfl
private def h991 : HereWit := (DF 4)
private theorem h991_ok : checkHereWit certSigmaS10Tbl st_2037 1 [T,F] h991 = true := rfl
private def t992 : ShortTree := (PR 4 0)
private theorem t992_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [F,T,F] t992 = true := rfl
private def h994 : HereWit := (DF 6)
private theorem h994_ok : checkHereWit certSigmaS10Tbl st_2037 1 [T,T,F] h994 = true := rfl
private def h996 : HereWit := (DF 4)
private theorem h996_ok : checkHereWit certSigmaS10Tbl st_2037 1 [F,T,T,F] h996 = true := rfl
private def h998 : HereWit := (DF 2)
private theorem h998_ok : checkHereWit certSigmaS10Tbl st_2037 1 [F,F,T,T,F] h998 = true := rfl
private def t999 : ShortTree := PF
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [F,F,F,T,T,F] t999 = true := rfl
private def h1001 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h1001_ok : checkHereWit certSigmaS10Tbl st_2037 1 [T,F,F,T,T,F] h1001 = true := rfl
private def t1002 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF)
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [F,T,F,F,T,T,F] t1002 = true := rfl
private def t1003 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 4),(DL 0),(DL 4)])))) PF) PF)) PF)
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [T,T,F,F,T,T,F] t1003 = true := rfl
private def t1000 : ShortTree := SN (some h1001) t1002 t1003
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [T,F,F,T,T,F] t1000 = true := checkShortTree_node_of h1001_ok t1002_ok t1003_ok
private def t997 : ShortTree := SN (some h998) t999 t1000
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [F,F,T,T,F] t997 = true := checkShortTree_node_of h998_ok t999_ok t1000_ok
private def t1004 : ShortTree := (PR 4 0)
private theorem t1004_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [T,F,T,T,F] t1004 = true := rfl
private def t995 : ShortTree := SN (some h996) t997 t1004
private theorem t995_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [F,T,T,F] t995 = true := checkShortTree_node_of h996_ok t997_ok t1004_ok
private def t1005 : ShortTree := PF
private theorem t1005_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [T,T,T,F] t1005 = true := rfl
private def t993 : ShortTree := SN (some h994) t995 t1005
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [T,T,F] t993 = true := checkShortTree_node_of h994_ok t995_ok t1005_ok
private def t990 : ShortTree := SN (some h991) t992 t993
private theorem t990_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [T,F] t990 = true := checkShortTree_node_of h991_ok t992_ok t993_ok
private def t987 : ShortTree := SN (some h988) t989 t990
private theorem t987_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [F] t987 = true := checkShortTree_node_of h988_ok t989_ok t990_ok
private def t1006 : ShortTree := (PR 4 0)
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [T] t1006 = true := rfl
private def t986 : ShortTree := SN none t987 t1006
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_2037 1 F [] t986 = true := checkShortTree_node_of rfl t987_ok t1006_ok
private theorem st_2037_ok : ∃ st mv, certSigmaS10Tbl.get 2037 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2037) (mv := MF 1 F (LD d981) t986) rfl (checkSigmaMove_freeze_of rfl d981_ok t986_ok)

private def st_2038 : SState := (SS [(SF [0] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T])] 1)
private def t1007 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (PL 4 0) (PL 6 2)))
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_2038 1 T [] t1007 = true := rfl
private theorem st_2038_ok : ∃ st mv, certSigmaS10Tbl.get 2038 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2038) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t1007) rfl (checkSigmaMove_freeze_of rfl rfl t1007_ok)

private def st_2039 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [T])] 1)
private def t1008 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 4 0))
private theorem t1008_ok : checkShortTree certSigmaS10Tbl st_2039 1 T [] t1008 = true := rfl
private theorem st_2039_ok : ∃ st mv, certSigmaS10Tbl.get 2039 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2039) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t1008) rfl (checkSigmaMove_freeze_of rfl rfl t1008_ok)

private def sl26 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 6 2)) (PL 6 2)))),
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 2040 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 1 F (LS (SW 2668 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 2042 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 2043 sl28 = true := rfl

private def st_2044 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 1)
private def t1009 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 2670 0 2 0 0 [4,0,2,1,3,5,6,7,8])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t1009_ok : checkShortTree certSigmaS10Tbl st_2044 1 F [] t1009 = true := rfl
private theorem st_2044_ok : ∃ st mv, certSigmaS10Tbl.get 2044 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2044) (mv := MF 1 F (LS (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t1009) rfl (checkSigmaMove_freeze_of rfl rfl t1009_ok)

theorem sigmaS10P21_ok :
    ∀ i, 1932 ≤ i → i < 2045 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1992
  · 
    by_cases h1 : i < 1964
    · 
      by_cases h2 : i < 1947
      · 
        by_cases h3 : i < 1939
        · 
          by_cases h4 : i < 1936
          · 
            by_cases h5 : i < 1933
            · exact (by omega : 1932 = i) ▸ st_1932_ok
            · 
              by_cases h6 : i < 1934
              · exact (by omega : 1933 = i) ▸ st_1933_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1936; omega)
          · 
            by_cases h7 : i < 1937
            · exact (by omega : 1936 = i) ▸ st_1936_ok
            · 
              by_cases h8 : i < 1938
              · exact (by omega : 1937 = i) ▸ st_1937_ok
              · exact (by omega : 1938 = i) ▸ st_1938_ok
        · 
          by_cases h9 : i < 1943
          · 
            by_cases h10 : i < 1940
            · exact (by omega : 1939 = i) ▸ st_1939_ok
            · 
              by_cases h11 : i < 1942
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1942; omega)
              · exact (by omega : 1942 = i) ▸ st_1942_ok
          · 
            by_cases h12 : i < 1945
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1945; omega)
            · 
              by_cases h13 : i < 1946
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1946; omega)
              · exact (by omega : 1946 = i) ▸ st_1946_ok
      · 
        by_cases h14 : i < 1954
        · 
          by_cases h15 : i < 1950
          · 
            by_cases h16 : i < 1948
            · exact (by omega : 1947 = i) ▸ st_1947_ok
            · 
              by_cases h17 : i < 1949
              · exact (by omega : 1948 = i) ▸ st_1948_ok
              · exact (by omega : 1949 = i) ▸ st_1949_ok
          · 
            by_cases h18 : i < 1952
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1952; omega)
            · 
              by_cases h19 : i < 1953
              · exact (by omega : 1952 = i) ▸ st_1952_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1954; omega)
        · 
          by_cases h20 : i < 1958
          · 
            by_cases h21 : i < 1955
            · exact (by omega : 1954 = i) ▸ st_1954_ok
            · 
              by_cases h22 : i < 1957
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1957; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1958; omega)
          · 
            by_cases h23 : i < 1960
            · 
              by_cases h24 : i < 1959
              · exact (by omega : 1958 = i) ▸ st_1958_ok
              · exact (by omega : 1959 = i) ▸ st_1959_ok
            · 
              by_cases h25 : i < 1961
              · exact (by omega : 1960 = i) ▸ st_1960_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1964; omega)
    · 
      by_cases h26 : i < 1978
      · 
        by_cases h27 : i < 1970
        · 
          by_cases h28 : i < 1967
          · 
            by_cases h29 : i < 1965
            · exact (by omega : 1964 = i) ▸ st_1964_ok
            · 
              by_cases h30 : i < 1966
              · exact (by omega : 1965 = i) ▸ st_1965_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1967; omega)
          · 
            by_cases h31 : i < 1968
            · exact (by omega : 1967 = i) ▸ st_1967_ok
            · 
              by_cases h32 : i < 1969
              · exact (by omega : 1968 = i) ▸ st_1968_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1970; omega)
        · 
          by_cases h33 : i < 1974
          · 
            by_cases h34 : i < 1971
            · exact (by omega : 1970 = i) ▸ st_1970_ok
            · 
              by_cases h35 : i < 1972
              · exact (by omega : 1971 = i) ▸ st_1971_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1974; omega)
          · 
            by_cases h36 : i < 1976
            · 
              by_cases h37 : i < 1975
              · exact (by omega : 1974 = i) ▸ st_1974_ok
              · exact (by omega : 1975 = i) ▸ st_1975_ok
            · 
              by_cases h38 : i < 1977
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1977; omega)
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1978; omega)
      · 
        by_cases h39 : i < 1985
        · 
          by_cases h40 : i < 1982
          · 
            by_cases h41 : i < 1980
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1980; omega)
            · 
              by_cases h42 : i < 1981
              · exact (by omega : 1980 = i) ▸ st_1980_ok
              · exact (by omega : 1981 = i) ▸ st_1981_ok
          · 
            by_cases h43 : i < 1983
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1983; omega)
            · 
              by_cases h44 : i < 1984
              · exact (by omega : 1983 = i) ▸ st_1983_ok
              · exact (by omega : 1984 = i) ▸ st_1984_ok
        · 
          by_cases h45 : i < 1988
          · 
            by_cases h46 : i < 1986
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1986; omega)
            · 
              by_cases h47 : i < 1987
              · exact (by omega : 1986 = i) ▸ st_1986_ok
              · exact (by omega : 1987 = i) ▸ st_1987_ok
          · 
            by_cases h48 : i < 1990
            · 
              by_cases h49 : i < 1989
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1989; omega)
              · exact (by omega : 1989 = i) ▸ st_1989_ok
            · 
              by_cases h50 : i < 1991
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1991; omega)
              · exact (by omega : 1991 = i) ▸ st_1991_ok
  · 
    by_cases h51 : i < 2018
    · 
      by_cases h52 : i < 2005
      · 
        by_cases h53 : i < 1998
        · 
          by_cases h54 : i < 1995
          · 
            by_cases h55 : i < 1993
            · exact (by omega : 1992 = i) ▸ st_1992_ok
            · 
              by_cases h56 : i < 1994
              · exact (by omega : 1993 = i) ▸ st_1993_ok
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1995; omega)
          · 
            by_cases h57 : i < 1996
            · exact (by omega : 1995 = i) ▸ st_1995_ok
            · 
              by_cases h58 : i < 1997
              · exact (by omega : 1996 = i) ▸ st_1996_ok
              · exact (by omega : 1997 = i) ▸ st_1997_ok
        · 
          by_cases h59 : i < 2001
          · 
            by_cases h60 : i < 1999
            · exact (by omega : 1998 = i) ▸ st_1998_ok
            · 
              by_cases h61 : i < 2000
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 2000; omega)
              · exact (by omega : 2000 = i) ▸ st_2000_ok
          · 
            by_cases h62 : i < 2003
            · 
              by_cases h63 : i < 2002
              · exact (by omega : 2001 = i) ▸ st_2001_ok
              · exact (by omega : 2002 = i) ▸ st_2002_ok
            · 
              by_cases h64 : i < 2004
              · exact (by omega : 2003 = i) ▸ st_2003_ok
              · exact (by omega : 2004 = i) ▸ st_2004_ok
      · 
        by_cases h65 : i < 2011
        · 
          by_cases h66 : i < 2008
          · 
            by_cases h67 : i < 2006
            · exact (by omega : 2005 = i) ▸ st_2005_ok
            · 
              by_cases h68 : i < 2007
              · exact (by omega : 2006 = i) ▸ st_2006_ok
              · exact (by omega : 2007 = i) ▸ st_2007_ok
          · 
            by_cases h69 : i < 2009
            · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 2009; omega)
            · 
              by_cases h70 : i < 2010
              · exact (by omega : 2009 = i) ▸ st_2009_ok
              · exact (by omega : 2010 = i) ▸ st_2010_ok
        · 
          by_cases h71 : i < 2014
          · 
            by_cases h72 : i < 2012
            · exact (by omega : 2011 = i) ▸ st_2011_ok
            · 
              by_cases h73 : i < 2013
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 2013; omega)
              · exact (by omega : 2013 = i) ▸ st_2013_ok
          · 
            by_cases h74 : i < 2016
            · 
              by_cases h75 : i < 2015
              · exact (by omega : 2014 = i) ▸ st_2014_ok
              · exact (by omega : 2015 = i) ▸ st_2015_ok
            · 
              by_cases h76 : i < 2017
              · exact (by omega : 2016 = i) ▸ st_2016_ok
              · exact (by omega : 2017 = i) ▸ st_2017_ok
    · 
      by_cases h77 : i < 2031
      · 
        by_cases h78 : i < 2024
        · 
          by_cases h79 : i < 2021
          · 
            by_cases h80 : i < 2019
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 2019; omega)
            · 
              by_cases h81 : i < 2020
              · exact (by omega : 2019 = i) ▸ st_2019_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 2021; omega)
          · 
            by_cases h82 : i < 2022
            · exact (by omega : 2021 = i) ▸ st_2021_ok
            · 
              by_cases h83 : i < 2023
              · exact (by omega : 2022 = i) ▸ st_2022_ok
              · exact (by omega : 2023 = i) ▸ st_2023_ok
        · 
          by_cases h84 : i < 2027
          · 
            by_cases h85 : i < 2025
            · exact (by omega : 2024 = i) ▸ st_2024_ok
            · 
              by_cases h86 : i < 2026
              · exact (by omega : 2025 = i) ▸ st_2025_ok
              · exact (by omega : 2026 = i) ▸ st_2026_ok
          · 
            by_cases h87 : i < 2029
            · 
              by_cases h88 : i < 2028
              · exact (by omega : 2027 = i) ▸ st_2027_ok
              · exact (by omega : 2028 = i) ▸ st_2028_ok
            · 
              by_cases h89 : i < 2030
              · exact (by omega : 2029 = i) ▸ st_2029_ok
              · exact (by omega : 2030 = i) ▸ st_2030_ok
      · 
        by_cases h90 : i < 2037
        · 
          by_cases h91 : i < 2034
          · 
            by_cases h92 : i < 2032
            · exact (by omega : 2031 = i) ▸ st_2031_ok
            · 
              by_cases h93 : i < 2033
              · exact (by omega : 2032 = i) ▸ st_2032_ok
              · exact (by omega : 2033 = i) ▸ st_2033_ok
          · 
            by_cases h94 : i < 2035
            · exact (by omega : 2034 = i) ▸ st_2034_ok
            · 
              by_cases h95 : i < 2036
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 2036; omega)
              · exact (by omega : 2036 = i) ▸ st_2036_ok
        · 
          by_cases h96 : i < 2040
          · 
            by_cases h97 : i < 2038
            · exact (by omega : 2037 = i) ▸ st_2037_ok
            · 
              by_cases h98 : i < 2039
              · exact (by omega : 2038 = i) ▸ st_2038_ok
              · exact (by omega : 2039 = i) ▸ st_2039_ok
          · 
            by_cases h99 : i < 2043
            · 
              by_cases h100 : i < 2042
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 2042; omega)
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 2043; omega)
            · 
              by_cases h101 : i < 2044
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 2044; omega)
              · exact (by omega : 2044 = i) ▸ st_2044_ok

end SigmaS10P21

end XYXAvoid
