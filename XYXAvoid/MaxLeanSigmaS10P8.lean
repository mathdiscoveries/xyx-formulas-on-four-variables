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
# Pure-Kernel `W_sigma` Verification Part 8 for `S10` (states 504..594)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P8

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
  (MF 2 T (LS (SW 574 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 504 sl0 = true := rfl

private def st_505 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T]] [] [])] 3)
private def h2 : HereWit := (DF 7)
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_505 2 [F] h2 = true := rfl
private def h4 : HereWit := (DF 7)
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_505 2 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_505 2 T [F,F,F] t5 = true := rfl
private def h7 : HereWit := (DF 7)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_505 2 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_505 2 T [F,F,T,F] t8 = true := rfl
private def t9 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 576 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)) PF) PF)
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_505 2 T [F,F,T,T] t9 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_505 2 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_505 2 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def t10 : ShortTree := (PL 7 0)
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_505 2 T [F,T] t10 = true := rfl
private def t1 : ShortTree := SN (some h2) t3 t10
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_505 2 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t10_ok
private def t11 : ShortTree := (PL 7 0)
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_505 2 T [T] t11 = true := rfl
private def t0 : ShortTree := SN none t1 t11
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_505 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t11_ok
private theorem st_505_ok : ∃ st mv, certSigmaS10Tbl.get 505 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_505) (mv := MF 2 T (LS (SW 575 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_506 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [])] 3)
private def t12 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 578 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_506 2 T [] t12 = true := rfl
private theorem st_506_ok : ∃ st mv, certSigmaS10Tbl.get 506 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_506) (mv := MF 2 T (LS (SW 577 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t12) rfl (checkSigmaMove_freeze_of rfl rfl t12_ok)

private def st_507 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T]] [] [])] 3)
private def h15 : HereWit := (DF 7)
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_507 2 [F] h15 = true := rfl
private def h17 : HereWit := (DF 7)
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_507 2 [F,F] h17 = true := rfl
private def t18 : ShortTree := PF
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_507 2 T [F,F,F] t18 = true := rfl
private def h20 : HereWit := (DF 7)
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_507 2 [F,F,T] h20 = true := rfl
private def t21 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (HS (SW 576 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (HS (SW 578 1 0 0 0 [7,6,5,4,0,2,3,1]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_507 2 T [F,F,T,F] t21 = true := rfl
private def t22 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_507 2 T [F,F,T,T] t22 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t22
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_507 2 T [F,F,T] t19 = true := checkShortTree_node_of h20_ok t21_ok t22_ok
private def t16 : ShortTree := SN (some h17) t18 t19
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_507 2 T [F,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t19_ok
private def t23 : ShortTree := (PL 7 0)
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_507 2 T [F,T] t23 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t23
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_507 2 T [F] t14 = true := checkShortTree_node_of h15_ok t16_ok t23_ok
private def t24 : ShortTree := (PL 7 0)
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_507 2 T [T] t24 = true := rfl
private def t13 : ShortTree := SN none t14 t24
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_507 2 T [] t13 = true := checkShortTree_node_of rfl t14_ok t24_ok
private theorem st_507_ok : ∃ st mv, certSigmaS10Tbl.get 507 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_507) (mv := MF 2 T (LS (SW 579 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t13) rfl (checkSigmaMove_freeze_of rfl rfl t13_ok)

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 580 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 508 sl1 = true := rfl

private def st_509 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F]] [] [])] 3)
private def h27 : HereWit := (DF 7)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_509 2 [F] h27 = true := rfl
private def t28 : ShortTree := (PL 7 0)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_509 2 T [F,F] t28 = true := rfl
private def h30 : HereWit := (DF 7)
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_509 2 [F,T] h30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) PF)))
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_509 2 T [F,T,F] t31 = true := rfl
private def t32 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HS (SW 582 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_509 2 T [F,T,T] t32 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t32
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_509 2 T [F,T] t29 = true := checkShortTree_node_of h30_ok t31_ok t32_ok
private def t26 : ShortTree := SN (some h27) t28 t29
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_509 2 T [F] t26 = true := checkShortTree_node_of h27_ok t28_ok t29_ok
private def t33 : ShortTree := (PL 7 0)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_509 2 T [T] t33 = true := rfl
private def t25 : ShortTree := SN none t26 t33
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_509 2 T [] t25 = true := checkShortTree_node_of rfl t26_ok t33_ok
private theorem st_509_ok : ∃ st mv, certSigmaS10Tbl.get 509 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_509) (mv := MF 2 T (LS (SW 581 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t25) rfl (checkSigmaMove_freeze_of rfl rfl t25_ok)

private def st_510 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [])] 3)
private def t35 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HS (SW 584 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) (PL 7 0)) (PL 7 0))) PF) PF)))
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_510 2 T [F] t35 = true := rfl
private def t36 : ShortTree := (PL 7 0)
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_510 2 T [T] t36 = true := rfl
private def t34 : ShortTree := SN none t35 t36
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_510 2 T [] t34 = true := checkShortTree_node_of rfl t35_ok t36_ok
private theorem st_510_ok : ∃ st mv, certSigmaS10Tbl.get 510 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_510) (mv := MF 2 T (LS (SW 583 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t34) rfl (checkSigmaMove_freeze_of rfl rfl t34_ok)

private def st_511 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T]] [] [])] 3)
private def h39 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_511 2 [F] h39 = true := rfl
private def t40 : ShortTree := (PR 7 0)
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,F] t40 = true := rfl
private def h42 : HereWit := (DF 7)
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_511 2 [T,F] h42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF))) (PR 7 0)) PF))) PF)
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,T,F] t43 = true := rfl
private def h45 : HereWit := (DF 7)
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_511 2 [T,T,F] h45 = true := rfl
private def h47 : HereWit := (DF 9)
private theorem h47_ok : checkHereWit certSigmaS10Tbl st_511 2 [F,T,T,F] h47 = true := rfl
private def t48 : ShortTree := (PR 7 0)
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,F,T,T,F] t48 = true := rfl
private def h50 : HereWit := (DF 7)
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_511 2 [T,F,T,T,F] h50 = true := rfl
private def h52 : HereWit := (DF 7)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_511 2 [F,T,F,T,T,F] h52 = true := rfl
private def h54 : HereWit := (HD (BP 1 [(BS 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_511 2 [F,F,T,F,T,T,F] h54 = true := rfl
private def t55 : ShortTree := PF
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,F,F,T,F,T,T,F] t55 = true := rfl
private def t56 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,F,F,T,F,T,T,F] t56 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,F,T,F,T,T,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,F,T,F,T,T,F] t57 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t57
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,T,F,T,T,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t57_ok
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,T,F,T,T,F] t58 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t58
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,F,T,T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t58_ok
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,T,T,F] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,T,T,F] t59 = true := rfl
private def t44 : ShortTree := SN (some h45) t46 t59
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,T,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t59_ok
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def h61 : HereWit := (DF 7)
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_511 2 [T] h61 = true := rfl
private def h63 : HereWit := (DF 7)
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_511 2 [F,T] h63 = true := rfl
private def h65 : HereWit := (DF 9)
private theorem h65_ok : checkHereWit certSigmaS10Tbl st_511 2 [F,F,T] h65 = true := rfl
private def t66 : ShortTree := PF
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,F,F,T] t66 = true := rfl
private def h68 : HereWit := (DF 7)
private theorem h68_ok : checkHereWit certSigmaS10Tbl st_511 2 [T,F,F,T] h68 = true := rfl
private def t69 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 586 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) PF)
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,T,F,F,T] t69 = true := rfl
private def t70 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (PR 7 0))) PF) PF)) PF)
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,T,F,F,T] t70 = true := rfl
private def t67 : ShortTree := SN (some h68) t69 t70
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,F,F,T] t67 = true := checkShortTree_node_of h68_ok t69_ok t70_ok
private def t64 : ShortTree := SN (some h65) t66 t67
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,F,T] t64 = true := checkShortTree_node_of h65_ok t66_ok t67_ok
private def t71 : ShortTree := (PR 7 0)
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,F,T] t71 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t71
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_511 2 F [F,T] t62 = true := checkShortTree_node_of h63_ok t64_ok t71_ok
private def t72 : ShortTree := (PR 7 0)
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T,T] t72 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t72
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_511 2 F [T] t60 = true := checkShortTree_node_of h61_ok t62_ok t72_ok
private def t37 : ShortTree := SN none t38 t60
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_511 2 F [] t37 = true := checkShortTree_node_of rfl t38_ok t60_ok
private theorem st_511_ok : ∃ st mv, certSigmaS10Tbl.get 511 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_511) (mv := MF 2 F (LS (SW 585 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t37) rfl (checkSigmaMove_freeze_of rfl rfl t37_ok)

private def st_512 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F]] [] [])] 3)
private def h75 : HereWit := (DF 7)
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_512 2 [F] h75 = true := rfl
private def t76 : ShortTree := (PL 7 0)
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_512 2 T [F,F] t76 = true := rfl
private def h78 : HereWit := (DF 9)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_512 2 [F,T] h78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HS (SW 582 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (HS (SW 584 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) PF)))
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_512 2 T [F,T,F] t79 = true := rfl
private def t80 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_512 2 T [F,T,T] t80 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_512 2 T [F,T] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_512 2 T [F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def h82 : HereWit := (DF 7)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_512 2 [T] h82 = true := rfl
private def t83 : ShortTree := (PL 7 0)
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,F] t83 = true := rfl
private def h85 : HereWit := (DF 7)
private theorem h85_ok : checkHereWit certSigmaS10Tbl st_512 2 [T,T] h85 = true := rfl
private def h87 : HereWit := (DF 9)
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_512 2 [T,T,F] h87 = true := rfl
private def h89 : HereWit := (DF 7)
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_512 2 [T,T,F,F] h89 = true := rfl
private def t90 : ShortTree := PF
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,F,F,F] t90 = true := rfl
private def h92 : HereWit := (DF 7)
private theorem h92_ok : checkHereWit certSigmaS10Tbl st_512 2 [T,T,F,F,T] h92 = true := rfl
private def t93 : ShortTree := (PL 7 0)
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,F,F,T,F] t93 = true := rfl
private def t94 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (HD (BP 1 [(DR 7),(DR 7),(DR 7),(DR 7),(BS 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DR 7),(DR 7),(DR 7),(DR 7)])))) PF) PF)) PF) PF)
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,F,F,T,T] t94 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t94
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,F,F,T] t91 = true := checkShortTree_node_of h92_ok t93_ok t94_ok
private def t88 : ShortTree := SN (some h89) t90 t91
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,F,F] t88 = true := checkShortTree_node_of h89_ok t90_ok t91_ok
private def t95 : ShortTree := PF
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,F,T] t95 = true := rfl
private def t86 : ShortTree := SN (some h87) t88 t95
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,F] t86 = true := checkShortTree_node_of h87_ok t88_ok t95_ok
private def t96 : ShortTree := PF
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T,T] t96 = true := rfl
private def t84 : ShortTree := SN (some h85) t86 t96
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T,T] t84 = true := checkShortTree_node_of h85_ok t86_ok t96_ok
private def t81 : ShortTree := SN (some h82) t83 t84
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_512 2 T [T] t81 = true := checkShortTree_node_of h82_ok t83_ok t84_ok
private def t73 : ShortTree := SN none t74 t81
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_512 2 T [] t73 = true := checkShortTree_node_of rfl t74_ok t81_ok
private theorem st_512_ok : ∃ st mv, certSigmaS10Tbl.get 512 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_512) (mv := MF 2 T (LS (SW 587 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t73) rfl (checkSigmaMove_freeze_of rfl rfl t73_ok)

private def st_513 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [])] 3)
private def t97 : ShortTree := (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 589 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0)))
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_513 2 F [] t97 = true := rfl
private theorem st_513_ok : ∃ st mv, certSigmaS10Tbl.get 513 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_513) (mv := MF 2 F (LS (SW 588 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t97) rfl (checkSigmaMove_freeze_of rfl rfl t97_ok)

private def st_514 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T]] [] [])] 3)
private def t99 : ShortTree := (PR 7 0)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_514 2 F [F] t99 = true := rfl
private def h101 : HereWit := (DF 7)
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_514 2 [T] h101 = true := rfl
private def h103 : HereWit := (DF 7)
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_514 2 [F,T] h103 = true := rfl
private def h105 : HereWit := (DF 7)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_514 2 [F,F,T] h105 = true := rfl
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_514 2 F [F,F,F,T] t106 = true := rfl
private def h108 : HereWit := (DF 7)
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_514 2 [T,F,F,T] h108 = true := rfl
private def t109 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_514 2 F [F,T,F,F,T] t109 = true := rfl
private def t110 : ShortTree := (SN (some (DF 7)) (SN (some (HS (SW 586 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (SN (some (DF 7)) (SL (HS (SW 589 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF))) PF) PF)) PF)
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_514 2 F [T,T,F,F,T] t110 = true := rfl
private def t107 : ShortTree := SN (some h108) t109 t110
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_514 2 F [T,F,F,T] t107 = true := checkShortTree_node_of h108_ok t109_ok t110_ok
private def t104 : ShortTree := SN (some h105) t106 t107
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_514 2 F [F,F,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t107_ok
private def t111 : ShortTree := (PR 7 0)
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_514 2 F [T,F,T] t111 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t111
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_514 2 F [F,T] t102 = true := checkShortTree_node_of h103_ok t104_ok t111_ok
private def t112 : ShortTree := (PR 7 0)
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_514 2 F [T,T] t112 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t112
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_514 2 F [T] t100 = true := checkShortTree_node_of h101_ok t102_ok t112_ok
private def t98 : ShortTree := SN none t99 t100
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_514 2 F [] t98 = true := checkShortTree_node_of rfl t99_ok t100_ok
private theorem st_514_ok : ∃ st mv, certSigmaS10Tbl.get 514 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_514) (mv := MF 2 F (LS (SW 590 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t98) rfl (checkSigmaMove_freeze_of rfl rfl t98_ok)

private def st_515 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T]] [] [])] 3)
private def t114 : ShortTree := (PL 7 0)
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_515 2 T [F] t114 = true := rfl
private def h116 : HereWit := (DF 7)
private theorem h116_ok : checkHereWit certSigmaS10Tbl st_515 2 [T] h116 = true := rfl
private def h118 : HereWit := (DF 7)
private theorem h118_ok : checkHereWit certSigmaS10Tbl st_515 2 [T,F] h118 = true := rfl
private def h120 : HereWit := (DF 7)
private theorem h120_ok : checkHereWit certSigmaS10Tbl st_515 2 [T,F,F] h120 = true := rfl
private def t121 : ShortTree := PF
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,F,F,F] t121 = true := rfl
private def h123 : HereWit := (DF 7)
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_515 2 [T,F,F,T] h123 = true := rfl
private def t124 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)))
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,F,F,T,F] t124 = true := rfl
private def t125 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HS (SW 592 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,F,F,T,T] t125 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t125
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,F,F,T] t122 = true := checkShortTree_node_of h123_ok t124_ok t125_ok
private def t119 : ShortTree := SN (some h120) t121 t122
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,F,F] t119 = true := checkShortTree_node_of h120_ok t121_ok t122_ok
private def t126 : ShortTree := (PL 7 0)
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,F,T] t126 = true := rfl
private def t117 : ShortTree := SN (some h118) t119 t126
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,F] t117 = true := checkShortTree_node_of h118_ok t119_ok t126_ok
private def t127 : ShortTree := (PL 7 0)
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T,T] t127 = true := rfl
private def t115 : ShortTree := SN (some h116) t117 t127
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_515 2 T [T] t115 = true := checkShortTree_node_of h116_ok t117_ok t127_ok
private def t113 : ShortTree := SN none t114 t115
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_515 2 T [] t113 = true := checkShortTree_node_of rfl t114_ok t115_ok
private theorem st_515_ok : ∃ st mv, certSigmaS10Tbl.get 515 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_515) (mv := MF 2 T (LS (SW 591 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t113) rfl (checkSigmaMove_freeze_of rfl rfl t113_ok)

private def st_516 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [])] 3)
private def t128 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HS (SW 594 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0)))
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_516 2 T [] t128 = true := rfl
private theorem st_516_ok : ∃ st mv, certSigmaS10Tbl.get 516 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_516) (mv := MF 2 T (LS (SW 593 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t128) rfl (checkSigmaMove_freeze_of rfl rfl t128_ok)

private def st_517 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F]] [] [])] 3)
private def t130 : ShortTree := (PL 7 0)
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_517 2 T [F] t130 = true := rfl
private def h132 : HereWit := (DF 7)
private theorem h132_ok : checkHereWit certSigmaS10Tbl st_517 2 [T] h132 = true := rfl
private def h134 : HereWit := (DF 7)
private theorem h134_ok : checkHereWit certSigmaS10Tbl st_517 2 [T,F] h134 = true := rfl
private def h136 : HereWit := (DF 7)
private theorem h136_ok : checkHereWit certSigmaS10Tbl st_517 2 [T,F,F] h136 = true := rfl
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,F,F,F] t137 = true := rfl
private def h139 : HereWit := (DF 7)
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_517 2 [T,F,F,T] h139 = true := rfl
private def t140 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 592 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 594 1 0 0 0 [7,6,5,4,0,2,3,1])))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)))
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,F,F,T,F] t140 = true := rfl
private def t141 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (PL 7 0))) PF) PF)) PF) PF)
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,F,F,T,T] t141 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t141
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,F,F,T] t138 = true := checkShortTree_node_of h139_ok t140_ok t141_ok
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,F,F] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def t142 : ShortTree := (PL 7 0)
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,F,T] t142 = true := rfl
private def t133 : ShortTree := SN (some h134) t135 t142
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,F] t133 = true := checkShortTree_node_of h134_ok t135_ok t142_ok
private def t143 : ShortTree := (PL 7 0)
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T,T] t143 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t143
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_517 2 T [T] t131 = true := checkShortTree_node_of h132_ok t133_ok t143_ok
private def t129 : ShortTree := SN none t130 t131
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_517 2 T [] t129 = true := checkShortTree_node_of rfl t130_ok t131_ok
private theorem st_517_ok : ∃ st mv, certSigmaS10Tbl.get 517 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_517) (mv := MF 2 T (LS (SW 595 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t129) rfl (checkSigmaMove_freeze_of rfl rfl t129_ok)

private def st_518 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F]] [] [])] 3)
private def h146 : HereWit := (DF 7)
private theorem h146_ok : checkHereWit certSigmaS10Tbl st_518 2 [F] h146 = true := rfl
private def h148 : HereWit := (DF 7)
private theorem h148_ok : checkHereWit certSigmaS10Tbl st_518 2 [F,F] h148 = true := rfl
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_518 2 F [F,F,F] t149 = true := rfl
private def h151 : HereWit := (DF 7)
private theorem h151_ok : checkHereWit certSigmaS10Tbl st_518 2 [T,F,F] h151 = true := rfl
private def t152 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (HS (SW 597 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_518 2 F [F,T,F,F] t152 = true := rfl
private def t153 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_518 2 F [T,T,F,F] t153 = true := rfl
private def t150 : ShortTree := SN (some h151) t152 t153
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_518 2 F [T,F,F] t150 = true := checkShortTree_node_of h151_ok t152_ok t153_ok
private def t147 : ShortTree := SN (some h148) t149 t150
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_518 2 F [F,F] t147 = true := checkShortTree_node_of h148_ok t149_ok t150_ok
private def t154 : ShortTree := (PR 7 0)
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_518 2 F [T,F] t154 = true := rfl
private def t145 : ShortTree := SN (some h146) t147 t154
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_518 2 F [F] t145 = true := checkShortTree_node_of h146_ok t147_ok t154_ok
private def t155 : ShortTree := (PR 7 0)
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_518 2 F [T] t155 = true := rfl
private def t144 : ShortTree := SN none t145 t155
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_518 2 F [] t144 = true := checkShortTree_node_of rfl t145_ok t155_ok
private theorem st_518_ok : ∃ st mv, certSigmaS10Tbl.get 518 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_518) (mv := MF 2 F (LS (SW 596 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t144) rfl (checkSigmaMove_freeze_of rfl rfl t144_ok)

private def st_519 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [])] 3)
private def t156 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (HS (SW 599 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0))
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_519 2 F [] t156 = true := rfl
private theorem st_519_ok : ∃ st mv, certSigmaS10Tbl.get 519 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_519) (mv := MF 2 F (LS (SW 598 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t156) rfl (checkSigmaMove_freeze_of rfl rfl t156_ok)

private def st_520 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F]] [] [])] 3)
private def h159 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h159_ok : checkHereWit certSigmaS10Tbl st_520 2 [F] h159 = true := rfl
private def h161 : HereWit := (DF 7)
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_520 2 [F,F] h161 = true := rfl
private def t162 : ShortTree := PF
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F,F,F] t162 = true := rfl
private def h164 : HereWit := (DF 7)
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_520 2 [T,F,F] h164 = true := rfl
private def t165 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 9)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F,T,F,F] t165 = true := rfl
private def h167 : HereWit := (DF 9)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_520 2 [T,T,F,F] h167 = true := rfl
private def h169 : HereWit := (DF 7)
private theorem h169_ok : checkHereWit certSigmaS10Tbl st_520 2 [F,T,T,F,F] h169 = true := rfl
private def t170 : ShortTree := (PR 7 0)
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F,F,T,T,F,F] t170 = true := rfl
private def h172 : HereWit := (DF 7)
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_520 2 [T,F,T,T,F,F] h172 = true := rfl
private def h174 : HereWit := (HD (BP 1 [(DR 7),(BS 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_520 2 [F,T,F,T,T,F,F] h174 = true := rfl
private def t175 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF)))
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F,F,T,F,T,T,F,F] t175 = true := rfl
private def t176 : ShortTree := PF
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T,F,T,F,T,T,F,F] t176 = true := rfl
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F,T,F,T,T,F,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t177 : ShortTree := PF
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T,T,F,T,T,F,F] t177 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t177
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T,F,T,T,F,F] t171 = true := checkShortTree_node_of h172_ok t173_ok t177_ok
private def t168 : ShortTree := SN (some h169) t170 t171
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F,T,T,F,F] t168 = true := checkShortTree_node_of h169_ok t170_ok t171_ok
private def t178 : ShortTree := PF
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T,T,T,F,F] t178 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t178
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T,T,F,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t178_ok
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T,F,F] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F,F] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t179 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) (PR 7 0))) PF) (PR 7 0))
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T,F] t179 = true := rfl
private def t158 : ShortTree := SN (some h159) t160 t179
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_520 2 F [F] t158 = true := checkShortTree_node_of h159_ok t160_ok t179_ok
private def t180 : ShortTree := (PR 7 0)
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_520 2 F [T] t180 = true := rfl
private def t157 : ShortTree := SN none t158 t180
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_520 2 F [] t157 = true := checkShortTree_node_of rfl t158_ok t180_ok
private theorem st_520_ok : ∃ st mv, certSigmaS10Tbl.get 520 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_520) (mv := MF 2 F (LS (SW 600 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t157) rfl (checkSigmaMove_freeze_of rfl rfl t157_ok)

private def st_521 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F]] [] [])] 3)
private def h183 : HereWit := (DF 7)
private theorem h183_ok : checkHereWit certSigmaS10Tbl st_521 2 [F] h183 = true := rfl
private def h185 : HereWit := (DF 7)
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_521 2 [F,F] h185 = true := rfl
private def t186 : ShortTree := PF
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_521 2 F [F,F,F] t186 = true := rfl
private def h188 : HereWit := (DF 7)
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_521 2 [T,F,F] h188 = true := rfl
private def t189 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_521 2 F [F,T,F,F] t189 = true := rfl
private def t190 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 597 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 599 1 0 0 0 [7,6,5,4,0,2,3,1])))) PF))) PF) PF)) PF)
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_521 2 F [T,T,F,F] t190 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t190
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_521 2 F [T,F,F] t187 = true := checkShortTree_node_of h188_ok t189_ok t190_ok
private def t184 : ShortTree := SN (some h185) t186 t187
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_521 2 F [F,F] t184 = true := checkShortTree_node_of h185_ok t186_ok t187_ok
private def t191 : ShortTree := (PR 7 0)
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_521 2 F [T,F] t191 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t191
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_521 2 F [F] t182 = true := checkShortTree_node_of h183_ok t184_ok t191_ok
private def t192 : ShortTree := (PR 7 0)
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_521 2 F [T] t192 = true := rfl
private def t181 : ShortTree := SN none t182 t192
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_521 2 F [] t181 = true := checkShortTree_node_of rfl t182_ok t192_ok
private theorem st_521_ok : ∃ st mv, certSigmaS10Tbl.get 521 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_521) (mv := MF 2 F (LS (SW 601 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t181) rfl (checkSigmaMove_freeze_of rfl rfl t181_ok)

private def st_522 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] [])] 1)
private def t194 : ShortTree := (SN (some (DF 4)) (PR 4 0) (PR 5 0))
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_522 1 F [F] t194 = true := rfl
private def h196 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 4),(DL 0),(DL 4),(DL 1),(DL 0),(DL 1),(DL 4),(DL 1)]))
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_522 1 [T] h196 = true := rfl
private def h198 : HereWit := (HS (SW 527 0 0 0 0 [0,4,1,3,2]))
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_522 1 [F,T] h198 = true := rfl
private def h200 : HereWit := (DF 4)
private theorem h200_ok : checkHereWit certSigmaS10Tbl st_522 1 [F,F,T] h200 = true := rfl
private def t201 : ShortTree := PF
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_522 1 F [F,F,F,T] t201 = true := rfl
private def h203 : HereWit := (DF 5)
private theorem h203_ok : checkHereWit certSigmaS10Tbl st_522 1 [T,F,F,T] h203 = true := rfl
private def t204 : ShortTree := (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 4),(DL 0),(DL 4),(DL 1),(DL 0),(DL 1),(DL 4),(DL 1)]))))) PF) PF))) PF)
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_522 1 F [F,T,F,F,T] t204 = true := rfl
private def t205 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 4),(DL 0),(DL 4),(DL 1),(DL 0),(DL 1),(DL 4),(DL 1)]))) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 7)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_522 1 F [T,T,F,F,T] t205 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_522 1 F [T,F,F,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_522 1 F [F,F,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t206 : ShortTree := (PR 4 0)
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_522 1 F [T,F,T] t206 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t206
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_522 1 F [F,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t206_ok
private def t207 : ShortTree := (PR 5 0)
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_522 1 F [T,T] t207 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t207
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_522 1 F [T] t195 = true := checkShortTree_node_of h196_ok t197_ok t207_ok
private def t193 : ShortTree := SN none t194 t195
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_522 1 F [] t193 = true := checkShortTree_node_of rfl t194_ok t195_ok
private theorem st_522_ok : ∃ st mv, certSigmaS10Tbl.get 522 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_522) (mv := MF 1 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t193) rfl (checkSigmaMove_freeze_of rfl rfl t193_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 0) (PL 1 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 2 0)) (PR 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 523 sl2 = true := rfl

private def st_525 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] [])] 1)
private def t209 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 4),(DL 0),(DL 1),(DL 1),(DL 1)]))) (SN (some (DF 4)) PF (SN (some (DF 7)) (SN (some (DF 5)) (PL 5 0) (PL 4 0)) (PL 4 0))) PF) PF)))
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_525 1 T [F] t209 = true := rfl
private def h211 : HereWit := (DF 5)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_525 1 [T] h211 = true := rfl
private def h213 : HereWit := (HS (SW 538 0 0 0 0 [0,1,4,2,3]))
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_525 1 [T,F] h213 = true := rfl
private def h215 : HereWit := (DF 4)
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_525 1 [T,F,F] h215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,F,F,F] t216 = true := rfl
private def h218 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 4),(DL 0),(DL 1),(DL 1),(DL 1)]))
private theorem h218_ok : checkHereWit certSigmaS10Tbl st_525 1 [T,F,F,T] h218 = true := rfl
private def t219 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SL (DF 7)) PF))) PF) PF)))
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,F,F,T,F] t219 = true := rfl
private def t220 : ShortTree := (SN (some (DF 5)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 4),(DL 0),(DL 1),(DL 1),(DL 1)]))) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,F,F,T,T] t220 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,F,F,T] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,F,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t221 : ShortTree := (PL 5 0)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,F,T] t221 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t221
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t221_ok
private def t222 : ShortTree := (PL 5 0)
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T,T] t222 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t222
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_525 1 T [T] t210 = true := checkShortTree_node_of h211_ok t212_ok t222_ok
private def t208 : ShortTree := SN none t209 t210
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_525 1 T [] t208 = true := checkShortTree_node_of rfl t209_ok t210_ok
private theorem st_525_ok : ∃ st mv, certSigmaS10Tbl.get 525 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_525) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(DR 4)]),(DL 0),(DL 1),(DL 1),(DL 1)])) t208) rfl (checkSigmaMove_freeze_of rfl rfl t208_ok)

private def st_526 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T] [F,T]),(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,0] [[F,T,T,F,F,T]] [] [])] 0)
private def t223 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 4)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 2 0) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) (PL 0 0) (PL 2 0)) (PL 2 0))) (PL 1 0)) (PL 1 0)))
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_526 0 T [] t223 = true := rfl
private theorem st_526_ok : ∃ st mv, certSigmaS10Tbl.get 526 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_526) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) t223) rfl (checkSigmaMove_freeze_of rfl rfl t223_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 0) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (PL 2 0))) (PL 2 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 527 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (PL 2 0))) (PL 2 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 529 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 2 T (LS (SW 602 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 530 sl5 = true := rfl

private def st_531 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T]] [] [])] 3)
private def h226 : HereWit := (DF 7)
private theorem h226_ok : checkHereWit certSigmaS10Tbl st_531 2 [F] h226 = true := rfl
private def h228 : HereWit := (DF 7)
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_531 2 [F,F] h228 = true := rfl
private def t229 : ShortTree := PF
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_531 2 T [F,F,F] t229 = true := rfl
private def h231 : HereWit := (DF 7)
private theorem h231_ok : checkHereWit certSigmaS10Tbl st_531 2 [F,F,T] h231 = true := rfl
private def t232 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_531 2 T [F,F,T,F] t232 = true := rfl
private def t233 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 604 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)) PF) PF)
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_531 2 T [F,F,T,T] t233 = true := rfl
private def t230 : ShortTree := SN (some h231) t232 t233
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_531 2 T [F,F,T] t230 = true := checkShortTree_node_of h231_ok t232_ok t233_ok
private def t227 : ShortTree := SN (some h228) t229 t230
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_531 2 T [F,F] t227 = true := checkShortTree_node_of h228_ok t229_ok t230_ok
private def t234 : ShortTree := (PL 7 0)
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_531 2 T [F,T] t234 = true := rfl
private def t225 : ShortTree := SN (some h226) t227 t234
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_531 2 T [F] t225 = true := checkShortTree_node_of h226_ok t227_ok t234_ok
private def t235 : ShortTree := (PL 7 0)
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_531 2 T [T] t235 = true := rfl
private def t224 : ShortTree := SN none t225 t235
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_531 2 T [] t224 = true := checkShortTree_node_of rfl t225_ok t235_ok
private theorem st_531_ok : ∃ st mv, certSigmaS10Tbl.get 531 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_531) (mv := MF 2 T (LS (SW 603 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t224) rfl (checkSigmaMove_freeze_of rfl rfl t224_ok)

private def st_532 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 1)
private def h238 : HereWit := (DF 5)
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_532 1 [F] h238 = true := rfl
private def h240 : HereWit := (DF 5)
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_532 1 [F,F] h240 = true := rfl
private def t241 : ShortTree := PF
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_532 1 T [F,F,F] t241 = true := rfl
private def h243 : HereWit := (DF 5)
private theorem h243_ok : checkHereWit certSigmaS10Tbl st_532 1 [F,F,T] h243 = true := rfl
private def t244 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 5)) PF) PF))) PF) PF)))
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_532 1 T [F,F,T,F] t244 = true := rfl
private def t245 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_532 1 T [F,F,T,T] t245 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t245
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_532 1 T [F,F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t245_ok
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_532 1 T [F,F] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t246 : ShortTree := (PL 5 0)
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_532 1 T [F,T] t246 = true := rfl
private def t237 : ShortTree := SN (some h238) t239 t246
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_532 1 T [F] t237 = true := checkShortTree_node_of h238_ok t239_ok t246_ok
private def t247 : ShortTree := (PL 5 0)
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_532 1 T [T] t247 = true := rfl
private def t236 : ShortTree := SN none t237 t247
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_532 1 T [] t236 = true := checkShortTree_node_of rfl t237_ok t247_ok
private theorem st_532_ok : ∃ st mv, certSigmaS10Tbl.get 532 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_532) (mv := MF 1 T (LS (SW 605 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t236) rfl (checkSigmaMove_freeze_of rfl rfl t236_ok)

private def st_533 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 1)
private def h250 : HereWit := (DF 4)
private theorem h250_ok : checkHereWit certSigmaS10Tbl st_533 1 [F] h250 = true := rfl
private def h252 : HereWit := (DF 4)
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_533 1 [F,F] h252 = true := rfl
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_533 1 T [F,F,F] t253 = true := rfl
private def h255 : HereWit := (DF 4)
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_533 1 [F,F,T] h255 = true := rfl
private def t256 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_533 1 T [F,F,T,F] t256 = true := rfl
private def t257 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_533 1 T [F,F,T,T] t257 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t257
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_533 1 T [F,F,T] t254 = true := checkShortTree_node_of h255_ok t256_ok t257_ok
private def t251 : ShortTree := SN (some h252) t253 t254
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_533 1 T [F,F] t251 = true := checkShortTree_node_of h252_ok t253_ok t254_ok
private def t258 : ShortTree := (PL 4 0)
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_533 1 T [F,T] t258 = true := rfl
private def t249 : ShortTree := SN (some h250) t251 t258
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_533 1 T [F] t249 = true := checkShortTree_node_of h250_ok t251_ok t258_ok
private def t259 : ShortTree := (PL 4 0)
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_533 1 T [T] t259 = true := rfl
private def t248 : ShortTree := SN none t249 t259
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_533 1 T [] t248 = true := checkShortTree_node_of rfl t249_ok t259_ok
private theorem st_533_ok : ∃ st mv, certSigmaS10Tbl.get 533 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_533) (mv := MF 1 T (LS (SW 606 0 1 0 0 [0,1,2,3,4,5,6,7])) t248) rfl (checkSigmaMove_freeze_of rfl rfl t248_ok)

private def st_534 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [])] 3)
private def t260 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 608 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_534 2 T [] t260 = true := rfl
private theorem st_534_ok : ∃ st mv, certSigmaS10Tbl.get 534 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_534) (mv := MF 2 T (LS (SW 607 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t260) rfl (checkSigmaMove_freeze_of rfl rfl t260_ok)

private def sl6 : List SigmaMove := [
  (MF 1 T (LS (SW 609 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 535 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 610 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 5 0))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 536 sl7 = true := rfl

private def st_537 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T]] [] [])] 3)
private def h263 : HereWit := (DF 7)
private theorem h263_ok : checkHereWit certSigmaS10Tbl st_537 2 [F] h263 = true := rfl
private def h265 : HereWit := (DF 7)
private theorem h265_ok : checkHereWit certSigmaS10Tbl st_537 2 [F,F] h265 = true := rfl
private def t266 : ShortTree := PF
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_537 2 T [F,F,F] t266 = true := rfl
private def h268 : HereWit := (DF 7)
private theorem h268_ok : checkHereWit certSigmaS10Tbl st_537 2 [F,F,T] h268 = true := rfl
private def t269 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (HS (SW 612 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (HS (SW 613 1 0 0 0 [7,4,6,5,0,2,3,1]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_537 2 T [F,F,T,F] t269 = true := rfl
private def t270 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_537 2 T [F,F,T,T] t270 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_537 2 T [F,F,T] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t264 : ShortTree := SN (some h265) t266 t267
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_537 2 T [F,F] t264 = true := checkShortTree_node_of h265_ok t266_ok t267_ok
private def t271 : ShortTree := (PL 7 0)
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_537 2 T [F,T] t271 = true := rfl
private def t262 : ShortTree := SN (some h263) t264 t271
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_537 2 T [F] t262 = true := checkShortTree_node_of h263_ok t264_ok t271_ok
private def t272 : ShortTree := (PL 7 0)
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_537 2 T [T] t272 = true := rfl
private def t261 : ShortTree := SN none t262 t272
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_537 2 T [] t261 = true := checkShortTree_node_of rfl t262_ok t272_ok
private theorem st_537_ok : ∃ st mv, certSigmaS10Tbl.get 537 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_537) (mv := MF 2 T (LS (SW 611 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t261) rfl (checkSigmaMove_freeze_of rfl rfl t261_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 0) (PL 1 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 538 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 2 T (LS (SW 614 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 539 sl9 = true := rfl

private def st_540 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F]] [] [])] 3)
private def h275 : HereWit := (DF 7)
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_540 2 [F] h275 = true := rfl
private def t276 : ShortTree := (PL 7 0)
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_540 2 T [F,F] t276 = true := rfl
private def h278 : HereWit := (DF 7)
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_540 2 [F,T] h278 = true := rfl
private def t279 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) PF)))
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_540 2 T [F,T,F] t279 = true := rfl
private def t280 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HS (SW 616 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_540 2 T [F,T,T] t280 = true := rfl
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_540 2 T [F,T] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_540 2 T [F] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def t281 : ShortTree := (PL 7 0)
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_540 2 T [T] t281 = true := rfl
private def t273 : ShortTree := SN none t274 t281
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_540 2 T [] t273 = true := checkShortTree_node_of rfl t274_ok t281_ok
private theorem st_540_ok : ∃ st mv, certSigmaS10Tbl.get 540 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_540) (mv := MF 2 T (LS (SW 615 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t273) rfl (checkSigmaMove_freeze_of rfl rfl t273_ok)

private def st_541 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 1)
private def h284 : HereWit := (DF 5)
private theorem h284_ok : checkHereWit certSigmaS10Tbl st_541 1 [F] h284 = true := rfl
private def t285 : ShortTree := (PL 5 0)
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_541 1 T [F,F] t285 = true := rfl
private def h287 : HereWit := (DF 5)
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_541 1 [F,T] h287 = true := rfl
private def t288 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) PF) PF))) PF) PF)))
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_541 1 T [F,T,F] t288 = true := rfl
private def t289 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (DF 5)))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF)
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_541 1 T [F,T,T] t289 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t289
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_541 1 T [F,T] t286 = true := checkShortTree_node_of h287_ok t288_ok t289_ok
private def t283 : ShortTree := SN (some h284) t285 t286
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_541 1 T [F] t283 = true := checkShortTree_node_of h284_ok t285_ok t286_ok
private def t290 : ShortTree := (PL 5 0)
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_541 1 T [T] t290 = true := rfl
private def t282 : ShortTree := SN none t283 t290
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_541 1 T [] t282 = true := checkShortTree_node_of rfl t283_ok t290_ok
private theorem st_541_ok : ∃ st mv, certSigmaS10Tbl.get 541 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_541) (mv := MF 1 T (LS (SW 617 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t282) rfl (checkSigmaMove_freeze_of rfl rfl t282_ok)

private def st_542 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 1)
private def h293 : HereWit := (DF 4)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_542 1 [F] h293 = true := rfl
private def t294 : ShortTree := (PL 4 0)
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_542 1 T [F,F] t294 = true := rfl
private def h296 : HereWit := (DF 4)
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_542 1 [F,T] h296 = true := rfl
private def t297 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_542 1 T [F,T,F] t297 = true := rfl
private def t298 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_542 1 T [F,T,T] t298 = true := rfl
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_542 1 T [F,T] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_542 1 T [F] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t299 : ShortTree := (PL 4 0)
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_542 1 T [T] t299 = true := rfl
private def t291 : ShortTree := SN none t292 t299
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_542 1 T [] t291 = true := checkShortTree_node_of rfl t292_ok t299_ok
private theorem st_542_ok : ∃ st mv, certSigmaS10Tbl.get 542 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_542) (mv := MF 1 T (LS (SW 618 0 1 0 0 [0,1,2,3,4,5,6,7])) t291) rfl (checkSigmaMove_freeze_of rfl rfl t291_ok)

private def st_543 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [])] 3)
private def t301 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HS (SW 620 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) (PL 7 0)) (PL 7 0))) PF) PF)))
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_543 2 T [F] t301 = true := rfl
private def t302 : ShortTree := (PL 7 0)
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_543 2 T [T] t302 = true := rfl
private def t300 : ShortTree := SN none t301 t302
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_543 2 T [] t300 = true := checkShortTree_node_of rfl t301_ok t302_ok
private theorem st_543_ok : ∃ st mv, certSigmaS10Tbl.get 543 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_543) (mv := MF 2 T (LS (SW 619 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t300) rfl (checkSigmaMove_freeze_of rfl rfl t300_ok)

private def sl10 : List SigmaMove := [
  (MF 1 T (LS (SW 621 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (DF 5)))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))) (PL 5 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 544 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 1 T (LS (SW 622 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 4 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 545 sl11 = true := rfl

private def st_546 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] [])] 3)
private def h305 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_546 2 [F] h305 = true := rfl
private def t306 : ShortTree := (PR 7 0)
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F] t306 = true := rfl
private def h308 : HereWit := (DF 7)
private theorem h308_ok : checkHereWit certSigmaS10Tbl st_546 2 [T,F] h308 = true := rfl
private def h310 : HereWit := (DF 7)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_546 2 [F,T,F] h310 = true := rfl
private def h312 : HereWit := (DF 7)
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_546 2 [F,F,T,F] h312 = true := rfl
private def t313 : ShortTree := PF
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F,F,T,F] t313 = true := rfl
private def h315 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h315_ok : checkHereWit certSigmaS10Tbl st_546 2 [T,F,F,T,F] h315 = true := rfl
private def t316 : ShortTree := (PR 7 0)
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,T,F,F,T,F] t316 = true := rfl
private def t317 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 7))) PF))) (PR 7 0)) PF)
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,T,F,F,T,F] t317 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F,F,T,F] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F,T,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t318 : ShortTree := PF
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F,T,F] t318 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t318
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,T,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t318_ok
private def h320 : HereWit := (DF 7)
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_546 2 [T,T,F] h320 = true := rfl
private def h322 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h322_ok : checkHereWit certSigmaS10Tbl st_546 2 [F,T,T,F] h322 = true := rfl
private def t323 : ShortTree := (PR 7 0)
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F,T,T,F] t323 = true := rfl
private def h325 : HereWit := (DF 7)
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_546 2 [T,F,T,T,F] h325 = true := rfl
private def h327 : HereWit := (DF 7)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_546 2 [F,T,F,T,T,F] h327 = true := rfl
private def h329 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_546 2 [F,F,T,F,T,T,F] h329 = true := rfl
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F,F,T,F,T,T,F] t330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F,F,T,F,T,T,F] t331 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F,T,F,T,T,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F,T,F,T,T,F] t332 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t332
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,T,F,T,T,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t332_ok
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,T,F,T,T,F] t333 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t333
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F,T,T,F] t324 = true := checkShortTree_node_of h325_ok t326_ok t333_ok
private def t321 : ShortTree := SN (some h322) t323 t324
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,T,T,F] t321 = true := checkShortTree_node_of h322_ok t323_ok t324_ok
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,T,T,F] t334 = true := rfl
private def t319 : ShortTree := SN (some h320) t321 t334
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,T,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t334_ok
private def t307 : ShortTree := SN (some h308) t309 t319
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F] t307 = true := checkShortTree_node_of h308_ok t309_ok t319_ok
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def h336 : HereWit := (DF 7)
private theorem h336_ok : checkHereWit certSigmaS10Tbl st_546 2 [T] h336 = true := rfl
private def h338 : HereWit := (DF 7)
private theorem h338_ok : checkHereWit certSigmaS10Tbl st_546 2 [F,T] h338 = true := rfl
private def h340 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_546 2 [F,F,T] h340 = true := rfl
private def t341 : ShortTree := PF
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F,F,T] t341 = true := rfl
private def h343 : HereWit := (DF 7)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_546 2 [T,F,F,T] h343 = true := rfl
private def t344 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 557 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) PF)
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,T,F,F,T] t344 = true := rfl
private def t345 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (PR 7 0))) PF) PF)) PF)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,T,F,F,T] t345 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F,F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,F,T] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t346 : ShortTree := (PR 7 0)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,F,T] t346 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t346
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_546 2 F [F,T] t337 = true := checkShortTree_node_of h338_ok t339_ok t346_ok
private def t347 : ShortTree := (PR 7 0)
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T,T] t347 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t347
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_546 2 F [T] t335 = true := checkShortTree_node_of h336_ok t337_ok t347_ok
private def t303 : ShortTree := SN none t304 t335
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_546 2 F [] t303 = true := checkShortTree_node_of rfl t304_ok t335_ok
private theorem st_546_ok : ∃ st mv, certSigmaS10Tbl.get 546 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_546) (mv := MF 2 F (LS (SW 623 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t303) rfl (checkSigmaMove_freeze_of rfl rfl t303_ok)

private def st_547 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 1)
private def t349 : ShortTree := (PR 5 0)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_547 1 F [F] t349 = true := rfl
private def h351 : HereWit := (DF 4)
private theorem h351_ok : checkHereWit certSigmaS10Tbl st_547 1 [T] h351 = true := rfl
private def h353 : HereWit := (DF 4)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_547 1 [F,T] h353 = true := rfl
private def h355 : HereWit := (DF 5)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_547 1 [F,F,T] h355 = true := rfl
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_547 1 F [F,F,F,T] t356 = true := rfl
private def h358 : HereWit := (DF 4)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_547 1 [T,F,F,T] h358 = true := rfl
private def t359 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_547 1 F [F,T,F,F,T] t359 = true := rfl
private def t360 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_547 1 F [T,T,F,F,T] t360 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_547 1 F [T,F,F,T] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_547 1 F [F,F,T] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t361 : ShortTree := (PR 4 0)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_547 1 F [T,F,T] t361 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t361
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_547 1 F [F,T] t352 = true := checkShortTree_node_of h353_ok t354_ok t361_ok
private def t362 : ShortTree := (PR 4 0)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_547 1 F [T,T] t362 = true := rfl
private def t350 : ShortTree := SN (some h351) t352 t362
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_547 1 F [T] t350 = true := checkShortTree_node_of h351_ok t352_ok t362_ok
private def t348 : ShortTree := SN none t349 t350
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_547 1 F [] t348 = true := checkShortTree_node_of rfl t349_ok t350_ok
private theorem st_547_ok : ∃ st mv, certSigmaS10Tbl.get 547 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_547) (mv := MF 1 F (LS (SW 624 1 0 0 0 [4,5,7,6,0,3,1,2])) t348) rfl (checkSigmaMove_freeze_of rfl rfl t348_ok)

private def st_548 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 1)
private def t364 : ShortTree := (PR 5 0)
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_548 1 F [F] t364 = true := rfl
private def h366 : HereWit := (DF 4)
private theorem h366_ok : checkHereWit certSigmaS10Tbl st_548 1 [T] h366 = true := rfl
private def h368 : HereWit := (DF 4)
private theorem h368_ok : checkHereWit certSigmaS10Tbl st_548 1 [F,T] h368 = true := rfl
private def h370 : HereWit := (DF 5)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_548 1 [F,F,T] h370 = true := rfl
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_548 1 F [F,F,F,T] t371 = true := rfl
private def h373 : HereWit := (DF 4)
private theorem h373_ok : checkHereWit certSigmaS10Tbl st_548 1 [T,F,F,T] h373 = true := rfl
private def t374 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_548 1 F [F,T,F,F,T] t374 = true := rfl
private def t375 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_548 1 F [T,T,F,F,T] t375 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t375
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_548 1 F [T,F,F,T] t372 = true := checkShortTree_node_of h373_ok t374_ok t375_ok
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_548 1 F [F,F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t376 : ShortTree := (PR 4 0)
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_548 1 F [T,F,T] t376 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t376
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_548 1 F [F,T] t367 = true := checkShortTree_node_of h368_ok t369_ok t376_ok
private def t377 : ShortTree := (PR 4 0)
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_548 1 F [T,T] t377 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t377
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_548 1 F [T] t365 = true := checkShortTree_node_of h366_ok t367_ok t377_ok
private def t363 : ShortTree := SN none t364 t365
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_548 1 F [] t363 = true := checkShortTree_node_of rfl t364_ok t365_ok
private theorem st_548_ok : ∃ st mv, certSigmaS10Tbl.get 548 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_548) (mv := MF 1 F (LS (SW 625 0 1 0 0 [0,1,2,3,4,5,6,7])) t363) rfl (checkSigmaMove_freeze_of rfl rfl t363_ok)

private def st_549 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] [])] 3)
private def h380 : HereWit := (DF 7)
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_549 2 [F] h380 = true := rfl
private def t381 : ShortTree := (PL 7 0)
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_549 2 T [F,F] t381 = true := rfl
private def h383 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_549 2 [F,T] h383 = true := rfl
private def t384 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HS (SW 541 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (HS (SW 544 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) PF)))
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_549 2 T [F,T,F] t384 = true := rfl
private def t385 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 7)))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_549 2 T [F,T,T] t385 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_549 2 T [F,T] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_549 2 T [F] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def h387 : HereWit := (DF 7)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_549 2 [T] h387 = true := rfl
private def t388 : ShortTree := (PL 7 0)
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,F] t388 = true := rfl
private def h390 : HereWit := (DF 7)
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_549 2 [T,T] h390 = true := rfl
private def h392 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_549 2 [T,T,F] h392 = true := rfl
private def h394 : HereWit := (DF 7)
private theorem h394_ok : checkHereWit certSigmaS10Tbl st_549 2 [T,T,F,F] h394 = true := rfl
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,F,F] t395 = true := rfl
private def h397 : HereWit := (DF 7)
private theorem h397_ok : checkHereWit certSigmaS10Tbl st_549 2 [T,T,F,F,T] h397 = true := rfl
private def t398 : ShortTree := (PL 7 0)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,F,T,F] t398 = true := rfl
private def h400 : HereWit := (DF 7)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_549 2 [T,T,F,F,T,T] h400 = true := rfl
private def t401 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)])))) PF) PF)) PF)
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,F,T,T,F] t401 = true := rfl
private def t402 : ShortTree := PF
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,F,T,T,T] t402 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,F,T,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,F,T] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,F] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t403 : ShortTree := PF
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F,T] t403 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t403
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,F] t391 = true := checkShortTree_node_of h392_ok t393_ok t403_ok
private def t404 : ShortTree := PF
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T,T] t404 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t404
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t404_ok
private def t386 : ShortTree := SN (some h387) t388 t389
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_549 2 T [T] t386 = true := checkShortTree_node_of h387_ok t388_ok t389_ok
private def t378 : ShortTree := SN none t379 t386
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_549 2 T [] t378 = true := checkShortTree_node_of rfl t379_ok t386_ok
private theorem st_549_ok : ∃ st mv, certSigmaS10Tbl.get 549 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_549) (mv := MF 2 T (LS (SW 626 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t378) rfl (checkSigmaMove_freeze_of rfl rfl t378_ok)

private def st_550 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] [])] 1)
private def h407 : HereWit := (DF 4)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_550 1 [F] h407 = true := rfl
private def t408 : ShortTree := (PL 4 0)
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_550 1 T [F,F] t408 = true := rfl
private def h410 : HereWit := (DF 4)
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_550 1 [F,T] h410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_550 1 T [F,T,F] t411 = true := rfl
private def t412 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_550 1 T [F,T,T] t412 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_550 1 T [F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_550 1 T [F] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t413 : ShortTree := (PL 4 0)
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_550 1 T [T] t413 = true := rfl
private def t405 : ShortTree := SN none t406 t413
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_550 1 T [] t405 = true := checkShortTree_node_of rfl t406_ok t413_ok
private theorem st_550_ok : ∃ st mv, certSigmaS10Tbl.get 550 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_550) (mv := MF 1 T (LS (SW 627 1 0 0 0 [4,5,7,6,0,3,1,2])) t405) rfl (checkSigmaMove_freeze_of rfl rfl t405_ok)

private def sl12 : List SigmaMove := [
  (MF 1 T (LS (SW 628 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 4 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 551 sl12 = true := rfl

private def st_552 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [])] 3)
private def t414 : ShortTree := (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 630 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0)))
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_552 2 F [] t414 = true := rfl
private theorem st_552_ok : ∃ st mv, certSigmaS10Tbl.get 552 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_552) (mv := MF 2 F (LS (SW 629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t414) rfl (checkSigmaMove_freeze_of rfl rfl t414_ok)

private def sl13 : List SigmaMove := [
  (MF 1 T (LS (SW 631 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 5)) PF) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 553 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 1 T (LS (SW 632 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 2),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 2 0) (PL 1 0))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 554 sl14 = true := rfl

private def st_556 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T]] [] [])] 3)
private def t416 : ShortTree := (PR 7 0)
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_556 2 F [F] t416 = true := rfl
private def h418 : HereWit := (DF 7)
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_556 2 [T] h418 = true := rfl
private def h420 : HereWit := (DF 7)
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_556 2 [F,T] h420 = true := rfl
private def h422 : HereWit := (DF 7)
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_556 2 [F,F,T] h422 = true := rfl
private def t423 : ShortTree := PF
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_556 2 F [F,F,F,T] t423 = true := rfl
private def h425 : HereWit := (DF 7)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_556 2 [T,F,F,T] h425 = true := rfl
private def t426 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_556 2 F [F,T,F,F,T] t426 = true := rfl
private def t427 : ShortTree := (SN (some (DF 7)) (SN (some (HS (SW 634 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (SN (some (DF 7)) (SL (HS (SW 635 1 0 0 0 [7,4,6,5,0,2,3,1]))) PF))) PF) PF)) PF)
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_556 2 F [T,T,F,F,T] t427 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_556 2 F [T,F,F,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_556 2 F [F,F,T] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t428 : ShortTree := (PR 7 0)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_556 2 F [T,F,T] t428 = true := rfl
private def t419 : ShortTree := SN (some h420) t421 t428
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_556 2 F [F,T] t419 = true := checkShortTree_node_of h420_ok t421_ok t428_ok
private def t429 : ShortTree := (PR 7 0)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_556 2 F [T,T] t429 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t429
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_556 2 F [T] t417 = true := checkShortTree_node_of h418_ok t419_ok t429_ok
private def t415 : ShortTree := SN none t416 t417
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_556 2 F [] t415 = true := checkShortTree_node_of rfl t416_ok t417_ok
private theorem st_556_ok : ∃ st mv, certSigmaS10Tbl.get 556 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_556) (mv := MF 2 F (LS (SW 633 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t415) rfl (checkSigmaMove_freeze_of rfl rfl t415_ok)

private def st_557 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 1)
private def t431 : ShortTree := (PR 6 0)
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_557 1 F [F] t431 = true := rfl
private def h433 : HereWit := (DF 5)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_557 1 [T] h433 = true := rfl
private def h435 : HereWit := (DF 5)
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_557 1 [F,T] h435 = true := rfl
private def h437 : HereWit := (DF 6)
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_557 1 [F,F,T] h437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_557 1 F [F,F,F,T] t438 = true := rfl
private def h440 : HereWit := (DF 5)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_557 1 [T,F,F,T] h440 = true := rfl
private def t441 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (SL (DF 5)))) PF) PF))) PF)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_557 1 F [F,T,F,F,T] t441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 5)) PF) (PR 5 0))) PF) PF)) PF)
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_557 1 F [T,T,F,F,T] t442 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_557 1 F [T,F,F,T] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_557 1 F [F,F,T] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t443 : ShortTree := (PR 5 0)
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_557 1 F [T,F,T] t443 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t443
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_557 1 F [F,T] t434 = true := checkShortTree_node_of h435_ok t436_ok t443_ok
private def t444 : ShortTree := (PR 5 0)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_557 1 F [T,T] t444 = true := rfl
private def t432 : ShortTree := SN (some h433) t434 t444
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_557 1 F [T] t432 = true := checkShortTree_node_of h433_ok t434_ok t444_ok
private def t430 : ShortTree := SN none t431 t432
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_557 1 F [] t430 = true := checkShortTree_node_of rfl t431_ok t432_ok
private theorem st_557_ok : ∃ st mv, certSigmaS10Tbl.get 557 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_557) (mv := MF 1 F (LS (SW 636 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t430) rfl (checkSigmaMove_freeze_of rfl rfl t430_ok)

private def st_558 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T]] [] [])] 3)
private def t446 : ShortTree := (PL 7 0)
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_558 2 T [F] t446 = true := rfl
private def h448 : HereWit := (DF 7)
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_558 2 [T] h448 = true := rfl
private def h450 : HereWit := (DF 7)
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_558 2 [T,F] h450 = true := rfl
private def h452 : HereWit := (DF 7)
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_558 2 [T,F,F] h452 = true := rfl
private def t453 : ShortTree := PF
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,F,F,F] t453 = true := rfl
private def h455 : HereWit := (DF 7)
private theorem h455_ok : checkHereWit certSigmaS10Tbl st_558 2 [T,F,F,T] h455 = true := rfl
private def t456 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)))
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,F,F,T,F] t456 = true := rfl
private def t457 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HS (SW 638 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,F,F,T,T] t457 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t457
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,F,F,T] t454 = true := checkShortTree_node_of h455_ok t456_ok t457_ok
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,F,F] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t458 : ShortTree := (PL 7 0)
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,F,T] t458 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t458
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,F] t449 = true := checkShortTree_node_of h450_ok t451_ok t458_ok
private def t459 : ShortTree := (PL 7 0)
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T,T] t459 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t459
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_558 2 T [T] t447 = true := checkShortTree_node_of h448_ok t449_ok t459_ok
private def t445 : ShortTree := SN none t446 t447
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_558 2 T [] t445 = true := checkShortTree_node_of rfl t446_ok t447_ok
private theorem st_558_ok : ∃ st mv, certSigmaS10Tbl.get 558 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_558) (mv := MF 2 T (LS (SW 637 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t445) rfl (checkSigmaMove_freeze_of rfl rfl t445_ok)

private def st_559 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 1)
private def t461 : ShortTree := (PL 5 0)
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_559 1 T [F] t461 = true := rfl
private def h463 : HereWit := (DF 5)
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_559 1 [T] h463 = true := rfl
private def h465 : HereWit := (DF 5)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_559 1 [T,F] h465 = true := rfl
private def h467 : HereWit := (DF 5)
private theorem h467_ok : checkHereWit certSigmaS10Tbl st_559 1 [T,F,F] h467 = true := rfl
private def t468 : ShortTree := PF
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,F,F,F] t468 = true := rfl
private def h470 : HereWit := (DF 5)
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_559 1 [T,F,F,T] h470 = true := rfl
private def t471 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF)))
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,F,F,T,F] t471 = true := rfl
private def t472 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (DF 5)) (PL 6 0))) PF) PF)) PF) PF)
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,F,F,T,T] t472 = true := rfl
private def t469 : ShortTree := SN (some h470) t471 t472
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,F,F,T] t469 = true := checkShortTree_node_of h470_ok t471_ok t472_ok
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,F,F] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def t473 : ShortTree := (PL 5 0)
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,F,T] t473 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t473
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,F] t464 = true := checkShortTree_node_of h465_ok t466_ok t473_ok
private def t474 : ShortTree := (PL 5 0)
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T,T] t474 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t474
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_559 1 T [T] t462 = true := checkShortTree_node_of h463_ok t464_ok t474_ok
private def t460 : ShortTree := SN none t461 t462
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_559 1 T [] t460 = true := checkShortTree_node_of rfl t461_ok t462_ok
private theorem st_559_ok : ∃ st mv, certSigmaS10Tbl.get 559 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_559) (mv := MF 1 T (LS (SW 639 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t460) rfl (checkSigmaMove_freeze_of rfl rfl t460_ok)

private def st_560 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 1)
private def t476 : ShortTree := (PL 4 0)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_560 1 T [F] t476 = true := rfl
private def h478 : HereWit := (DF 4)
private theorem h478_ok : checkHereWit certSigmaS10Tbl st_560 1 [T] h478 = true := rfl
private def h480 : HereWit := (DF 4)
private theorem h480_ok : checkHereWit certSigmaS10Tbl st_560 1 [T,F] h480 = true := rfl
private def h482 : HereWit := (DF 4)
private theorem h482_ok : checkHereWit certSigmaS10Tbl st_560 1 [T,F,F] h482 = true := rfl
private def t483 : ShortTree := PF
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,F,F,F] t483 = true := rfl
private def h485 : HereWit := (DF 4)
private theorem h485_ok : checkHereWit certSigmaS10Tbl st_560 1 [T,F,F,T] h485 = true := rfl
private def t486 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,F,F,T,F] t486 = true := rfl
private def t487 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 5 0))) PF) PF)) PF) PF)
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,F,F,T,T] t487 = true := rfl
private def t484 : ShortTree := SN (some h485) t486 t487
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,F,F,T] t484 = true := checkShortTree_node_of h485_ok t486_ok t487_ok
private def t481 : ShortTree := SN (some h482) t483 t484
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,F,F] t481 = true := checkShortTree_node_of h482_ok t483_ok t484_ok
private def t488 : ShortTree := (PL 4 0)
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,F,T] t488 = true := rfl
private def t479 : ShortTree := SN (some h480) t481 t488
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,F] t479 = true := checkShortTree_node_of h480_ok t481_ok t488_ok
private def t489 : ShortTree := (PL 4 0)
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T,T] t489 = true := rfl
private def t477 : ShortTree := SN (some h478) t479 t489
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_560 1 T [T] t477 = true := checkShortTree_node_of h478_ok t479_ok t489_ok
private def t475 : ShortTree := SN none t476 t477
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_560 1 T [] t475 = true := checkShortTree_node_of rfl t476_ok t477_ok
private theorem st_560_ok : ∃ st mv, certSigmaS10Tbl.get 560 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_560) (mv := MF 1 T (LS (SW 640 0 1 0 0 [0,1,2,3,4,5,6,7])) t475) rfl (checkSigmaMove_freeze_of rfl rfl t475_ok)

private def st_561 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [])] 3)
private def t490 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HS (SW 642 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0)))
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_561 2 T [] t490 = true := rfl
private theorem st_561_ok : ∃ st mv, certSigmaS10Tbl.get 561 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_561) (mv := MF 2 T (LS (SW 641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t490) rfl (checkSigmaMove_freeze_of rfl rfl t490_ok)

private def sl15 : List SigmaMove := [
  (MF 1 T (LS (SW 643 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (DF 5)) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 562 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 1 T (LS (SW 644 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 5 0))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 563 sl16 = true := rfl

private def st_564 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F]] [] [])] 3)
private def t492 : ShortTree := (PL 7 0)
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_564 2 T [F] t492 = true := rfl
private def h494 : HereWit := (DF 7)
private theorem h494_ok : checkHereWit certSigmaS10Tbl st_564 2 [T] h494 = true := rfl
private def h496 : HereWit := (DF 7)
private theorem h496_ok : checkHereWit certSigmaS10Tbl st_564 2 [T,F] h496 = true := rfl
private def h498 : HereWit := (DF 7)
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_564 2 [T,F,F] h498 = true := rfl
private def t499 : ShortTree := PF
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,F,F,F] t499 = true := rfl
private def h501 : HereWit := (DF 7)
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_564 2 [T,F,F,T] h501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 646 1 0 0 0 [7,4,6,5,0,2,3,1]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 647 1 0 0 0 [7,4,6,5,0,2,3,1])))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)))
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,F,F,T,F] t502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (PL 7 0))) PF) PF)) PF) PF)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,F,F,T,T] t503 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,F,F,T] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t497 : ShortTree := SN (some h498) t499 t500
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,F,F] t497 = true := checkShortTree_node_of h498_ok t499_ok t500_ok
private def t504 : ShortTree := (PL 7 0)
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,F,T] t504 = true := rfl
private def t495 : ShortTree := SN (some h496) t497 t504
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,F] t495 = true := checkShortTree_node_of h496_ok t497_ok t504_ok
private def t505 : ShortTree := (PL 7 0)
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T,T] t505 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t505
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_564 2 T [T] t493 = true := checkShortTree_node_of h494_ok t495_ok t505_ok
private def t491 : ShortTree := SN none t492 t493
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_564 2 T [] t491 = true := checkShortTree_node_of rfl t492_ok t493_ok
private theorem st_564_ok : ∃ st mv, certSigmaS10Tbl.get 564 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_564) (mv := MF 2 T (LS (SW 645 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t491) rfl (checkSigmaMove_freeze_of rfl rfl t491_ok)

private def st_565 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F]] [] [])] 3)
private def h508 : HereWit := (DF 7)
private theorem h508_ok : checkHereWit certSigmaS10Tbl st_565 2 [F] h508 = true := rfl
private def h510 : HereWit := (DF 7)
private theorem h510_ok : checkHereWit certSigmaS10Tbl st_565 2 [F,F] h510 = true := rfl
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_565 2 F [F,F,F] t511 = true := rfl
private def h513 : HereWit := (DF 7)
private theorem h513_ok : checkHereWit certSigmaS10Tbl st_565 2 [T,F,F] h513 = true := rfl
private def t514 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (HS (SW 649 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_565 2 F [F,T,F,F] t514 = true := rfl
private def t515 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_565 2 F [T,T,F,F] t515 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t515
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_565 2 F [T,F,F] t512 = true := checkShortTree_node_of h513_ok t514_ok t515_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_565 2 F [F,F] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t516 : ShortTree := (PR 7 0)
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_565 2 F [T,F] t516 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t516
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_565 2 F [F] t507 = true := checkShortTree_node_of h508_ok t509_ok t516_ok
private def t517 : ShortTree := (PR 7 0)
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_565 2 F [T] t517 = true := rfl
private def t506 : ShortTree := SN none t507 t517
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_565 2 F [] t506 = true := checkShortTree_node_of rfl t507_ok t517_ok
private theorem st_565_ok : ∃ st mv, certSigmaS10Tbl.get 565 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_565) (mv := MF 2 F (LS (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t506) rfl (checkSigmaMove_freeze_of rfl rfl t506_ok)

private def st_566 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 1)
private def h520 : HereWit := (DF 5)
private theorem h520_ok : checkHereWit certSigmaS10Tbl st_566 1 [F] h520 = true := rfl
private def h522 : HereWit := (DF 5)
private theorem h522_ok : checkHereWit certSigmaS10Tbl st_566 1 [F,F] h522 = true := rfl
private def t523 : ShortTree := PF
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_566 1 F [F,F,F] t523 = true := rfl
private def h525 : HereWit := (DF 5)
private theorem h525_ok : checkHereWit certSigmaS10Tbl st_566 1 [T,F,F] h525 = true := rfl
private def t526 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_566 1 F [F,T,F,F] t526 = true := rfl
private def t527 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_566 1 F [T,T,F,F] t527 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t527
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_566 1 F [T,F,F] t524 = true := checkShortTree_node_of h525_ok t526_ok t527_ok
private def t521 : ShortTree := SN (some h522) t523 t524
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_566 1 F [F,F] t521 = true := checkShortTree_node_of h522_ok t523_ok t524_ok
private def t528 : ShortTree := (PR 5 0)
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_566 1 F [T,F] t528 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t528
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_566 1 F [F] t519 = true := checkShortTree_node_of h520_ok t521_ok t528_ok
private def t529 : ShortTree := (PR 5 0)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_566 1 F [T] t529 = true := rfl
private def t518 : ShortTree := SN none t519 t529
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_566 1 F [] t518 = true := checkShortTree_node_of rfl t519_ok t529_ok
private theorem st_566_ok : ∃ st mv, certSigmaS10Tbl.get 566 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_566) (mv := MF 1 F (LS (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def st_567 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 1)
private def h532 : HereWit := (DF 4)
private theorem h532_ok : checkHereWit certSigmaS10Tbl st_567 1 [F] h532 = true := rfl
private def h534 : HereWit := (DF 4)
private theorem h534_ok : checkHereWit certSigmaS10Tbl st_567 1 [F,F] h534 = true := rfl
private def t535 : ShortTree := PF
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_567 1 F [F,F,F] t535 = true := rfl
private def h537 : HereWit := (DF 4)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_567 1 [T,F,F] h537 = true := rfl
private def t538 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_567 1 F [F,T,F,F] t538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_567 1 F [T,T,F,F] t539 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_567 1 F [T,F,F] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t533 : ShortTree := SN (some h534) t535 t536
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_567 1 F [F,F] t533 = true := checkShortTree_node_of h534_ok t535_ok t536_ok
private def t540 : ShortTree := (PR 4 0)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_567 1 F [T,F] t540 = true := rfl
private def t531 : ShortTree := SN (some h532) t533 t540
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_567 1 F [F] t531 = true := checkShortTree_node_of h532_ok t533_ok t540_ok
private def t541 : ShortTree := (PR 4 0)
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_567 1 F [T] t541 = true := rfl
private def t530 : ShortTree := SN none t531 t541
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_567 1 F [] t530 = true := checkShortTree_node_of rfl t531_ok t541_ok
private theorem st_567_ok : ∃ st mv, certSigmaS10Tbl.get 567 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_567) (mv := MF 1 F (LS (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])) t530) rfl (checkSigmaMove_freeze_of rfl rfl t530_ok)

private def st_568 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [])] 3)
private def t542 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (HS (SW 653 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0))
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_568 2 F [] t542 = true := rfl
private theorem st_568_ok : ∃ st mv, certSigmaS10Tbl.get 568 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_568) (mv := MF 2 F (LS (SW 652 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t542) rfl (checkSigmaMove_freeze_of rfl rfl t542_ok)

private def sl17 : List SigmaMove := [
  (MF 1 T (LS (SW 654 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 569 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 1 T (LS (SW 655 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 570 sl18 = true := rfl

private def st_571 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] [])] 3)
private def h545 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_571 2 [F] h545 = true := rfl
private def h547 : HereWit := (DF 7)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_571 2 [F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_571 2 F [F,F,F] t548 = true := rfl
private def h550 : HereWit := (DF 7)
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_571 2 [T,F,F] h550 = true := rfl
private def t551 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_571 2 F [F,T,F,F] t551 = true := rfl
private def h553 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_571 2 [T,T,F,F] h553 = true := rfl
private def t554 : ShortTree := (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF))) PF) PF))
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_571 2 F [F,T,T,F,F] t554 = true := rfl
private def t555 : ShortTree := PF
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_571 2 F [T,T,T,F,F] t555 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_571 2 F [T,T,F,F] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_571 2 F [T,F,F] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_571 2 F [F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def h557 : HereWit := (DF 7)
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_571 2 [T,F] h557 = true := rfl
private def h559 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h559_ok : checkHereWit certSigmaS10Tbl st_571 2 [F,T,F] h559 = true := rfl
private def t560 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) PF) (PR 7 0)))
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_571 2 F [F,F,T,F] t560 = true := rfl
private def t561 : ShortTree := PF
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_571 2 F [T,F,T,F] t561 = true := rfl
private def t558 : ShortTree := SN (some h559) t560 t561
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_571 2 F [F,T,F] t558 = true := checkShortTree_node_of h559_ok t560_ok t561_ok
private def t562 : ShortTree := (PR 7 0)
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_571 2 F [T,T,F] t562 = true := rfl
private def t556 : ShortTree := SN (some h557) t558 t562
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_571 2 F [T,F] t556 = true := checkShortTree_node_of h557_ok t558_ok t562_ok
private def t544 : ShortTree := SN (some h545) t546 t556
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_571 2 F [F] t544 = true := checkShortTree_node_of h545_ok t546_ok t556_ok
private def t563 : ShortTree := (PR 7 0)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_571 2 F [T] t563 = true := rfl
private def t543 : ShortTree := SN none t544 t563
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_571 2 F [] t543 = true := checkShortTree_node_of rfl t544_ok t563_ok
private theorem st_571_ok : ∃ st mv, certSigmaS10Tbl.get 571 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_571) (mv := MF 2 F (LS (SW 656 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def st_572 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F]] [] [])] 3)
private def h566 : HereWit := (DF 7)
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_572 2 [F] h566 = true := rfl
private def h568 : HereWit := (DF 7)
private theorem h568_ok : checkHereWit certSigmaS10Tbl st_572 2 [F,F] h568 = true := rfl
private def t569 : ShortTree := PF
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_572 2 F [F,F,F] t569 = true := rfl
private def h571 : HereWit := (DF 7)
private theorem h571_ok : checkHereWit certSigmaS10Tbl st_572 2 [T,F,F] h571 = true := rfl
private def t572 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_572 2 F [F,T,F,F] t572 = true := rfl
private def t573 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 658 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 659 1 0 0 0 [7,4,6,5,0,2,3,1])))) PF))) PF) PF)) PF)
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_572 2 F [T,T,F,F] t573 = true := rfl
private def t570 : ShortTree := SN (some h571) t572 t573
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_572 2 F [T,F,F] t570 = true := checkShortTree_node_of h571_ok t572_ok t573_ok
private def t567 : ShortTree := SN (some h568) t569 t570
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_572 2 F [F,F] t567 = true := checkShortTree_node_of h568_ok t569_ok t570_ok
private def t574 : ShortTree := (PR 7 0)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_572 2 F [T,F] t574 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t574
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_572 2 F [F] t565 = true := checkShortTree_node_of h566_ok t567_ok t574_ok
private def t575 : ShortTree := (PR 7 0)
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_572 2 F [T] t575 = true := rfl
private def t564 : ShortTree := SN none t565 t575
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_572 2 F [] t564 = true := checkShortTree_node_of rfl t565_ok t575_ok
private theorem st_572_ok : ∃ st mv, certSigmaS10Tbl.get 572 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_572) (mv := MF 2 F (LS (SW 657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t564) rfl (checkSigmaMove_freeze_of rfl rfl t564_ok)

private def st_573 : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,3,2] [[],[]] [] []),(SF [3,1,3] [[],[]] [] []),(SF [3,2,3] [[],[]] [] [])] 15)
private def d576_tl : List DesubTree := []
private theorem d576_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 9 d576_tl = true := rfl
private def d577_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d577_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 7 d577_tl = true := rfl
private def d578_tl : List DesubTree := []
private theorem d578_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 9 d578_tl = true := rfl
private def d579_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d579_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 7 d579_tl = true := rfl
private def d580_tl : List DesubTree := []
private theorem d580_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 9 d580_tl = true := rfl
private def d581_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 7 d581_tl = true := rfl
private def d582 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 678 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 679 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 6) d582 = true := rfl
private def d581_l6 : List DesubTree := d582 :: d581_tl
private theorem d581_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 6 d581_l6 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d583 : DesubTree := (DG 0 1)
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 5) d583 = true := rfl
private def d581_l5 : List DesubTree := d583 :: d581_l6
private theorem d581_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 5 d581_l5 = true := checkDesubChildren_cons_of d583_ok d581_l6_ok
private def d584 : DesubTree := (DG 0 1)
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 4) d584 = true := rfl
private def d581_l4 : List DesubTree := d584 :: d581_l5
private theorem d581_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 4 d581_l4 = true := checkDesubChildren_cons_of d584_ok d581_l5_ok
private def d585 : DesubTree := (DG 0 1)
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 3) d585 = true := rfl
private def d581_l3 : List DesubTree := d585 :: d581_l4
private theorem d581_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 3 d581_l3 = true := checkDesubChildren_cons_of d585_ok d581_l4_ok
private def d586 : DesubTree := (DG 0 1)
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 2) d586 = true := rfl
private def d581_l2 : List DesubTree := d586 :: d581_l3
private theorem d581_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 2 d581_l2 = true := checkDesubChildren_cons_of d586_ok d581_l3_ok
private def d587 : DesubTree := (DG 0 1)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 1) d587 = true := rfl
private def d581_l1 : List DesubTree := d587 :: d581_l2
private theorem d581_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 1 d581_l1 = true := checkDesubChildren_cons_of d587_ok d581_l2_ok
private def d588 : DesubTree := (DG 0 1)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 0) d588 = true := rfl
private def d581_l0 : List DesubTree := d588 :: d581_l1
private theorem d581_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 0 d581_l0 = true := checkDesubChildren_cons_of d588_ok d581_l1_ok
private def d581 : DesubTree := BS 0 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 8) d581 = true := checkDesubTree_branchS_of rfl d581_l0_ok
private def d580_l8 : List DesubTree := d581 :: d580_tl
private theorem d580_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 8 d580_l8 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d589 : DesubTree := (DG 4 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 7) d589 = true := rfl
private def d580_l7 : List DesubTree := d589 :: d580_l8
private theorem d580_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 7 d580_l7 = true := checkDesubChildren_cons_of d589_ok d580_l8_ok
private def d590 : DesubTree := (DG 4 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 6) d590 = true := rfl
private def d580_l6 : List DesubTree := d590 :: d580_l7
private theorem d580_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 6 d580_l6 = true := checkDesubChildren_cons_of d590_ok d580_l7_ok
private def d591_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d591_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 7 d591_tl = true := rfl
private def d592 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 675 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 676 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 6) d592 = true := rfl
private def d591_l6 : List DesubTree := d592 :: d591_tl
private theorem d591_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 6 d591_l6 = true := checkDesubChildren_cons_of d592_ok d591_tl_ok
private def d593 : DesubTree := (DG 0 1)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 5) d593 = true := rfl
private def d591_l5 : List DesubTree := d593 :: d591_l6
private theorem d591_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 5 d591_l5 = true := checkDesubChildren_cons_of d593_ok d591_l6_ok
private def d594 : DesubTree := (DG 0 1)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 4) d594 = true := rfl
private def d591_l4 : List DesubTree := d594 :: d591_l5
private theorem d591_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 4 d591_l4 = true := checkDesubChildren_cons_of d594_ok d591_l5_ok
private def d595 : DesubTree := (DG 0 1)
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 3) d595 = true := rfl
private def d591_l3 : List DesubTree := d595 :: d591_l4
private theorem d591_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 3 d591_l3 = true := checkDesubChildren_cons_of d595_ok d591_l4_ok
private def d596 : DesubTree := (DG 0 1)
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 2) d596 = true := rfl
private def d591_l2 : List DesubTree := d596 :: d591_l3
private theorem d591_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 2 d591_l2 = true := checkDesubChildren_cons_of d596_ok d591_l3_ok
private def d597 : DesubTree := (DG 0 1)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 1) d597 = true := rfl
private def d591_l1 : List DesubTree := d597 :: d591_l2
private theorem d591_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 1 d591_l1 = true := checkDesubChildren_cons_of d597_ok d591_l2_ok
private def d598 : DesubTree := (DG 0 1)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 0) d598 = true := rfl
private def d591_l0 : List DesubTree := d598 :: d591_l1
private theorem d591_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 0 d591_l0 = true := checkDesubChildren_cons_of d598_ok d591_l1_ok
private def d591 : DesubTree := BS 0 d591_l0
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 5) d591 = true := checkDesubTree_branchS_of rfl d591_l0_ok
private def d580_l5 : List DesubTree := d591 :: d580_l6
private theorem d580_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 5 d580_l5 = true := checkDesubChildren_cons_of d591_ok d580_l6_ok
private def d599 : DesubTree := (DG 4 0)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 4) d599 = true := rfl
private def d580_l4 : List DesubTree := d599 :: d580_l5
private theorem d580_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 4 d580_l4 = true := checkDesubChildren_cons_of d599_ok d580_l5_ok
private def d600 : DesubTree := (DG 4 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 3) d600 = true := rfl
private def d580_l3 : List DesubTree := d600 :: d580_l4
private theorem d580_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 3 d580_l3 = true := checkDesubChildren_cons_of d600_ok d580_l4_ok
private def d601 : DesubTree := (DG 4 0)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 2) d601 = true := rfl
private def d580_l2 : List DesubTree := d601 :: d580_l3
private theorem d580_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 2 d580_l2 = true := checkDesubChildren_cons_of d601_ok d580_l3_ok
private def d602 : DesubTree := (DG 4 0)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 1) d602 = true := rfl
private def d580_l1 : List DesubTree := d602 :: d580_l2
private theorem d580_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 1 d580_l1 = true := checkDesubChildren_cons_of d602_ok d580_l2_ok
private def d603 : DesubTree := (DG 4 0)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6).setP 1 0) d603 = true := rfl
private def d580_l0 : List DesubTree := d603 :: d580_l1
private theorem d580_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) 1 F 0 d580_l0 = true := checkDesubChildren_cons_of d603_ok d580_l1_ok
private def d580 : DesubTree := BP 1 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 6) d580 = true := checkDesubTree_branchP_of rfl d580_l0_ok
private def d579_l6 : List DesubTree := d580 :: d579_tl
private theorem d579_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 6 d579_l6 = true := checkDesubChildren_cons_of d580_ok d579_tl_ok
private def d604 : DesubTree := (DG 1 0)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 5) d604 = true := rfl
private def d579_l5 : List DesubTree := d604 :: d579_l6
private theorem d579_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 5 d579_l5 = true := checkDesubChildren_cons_of d604_ok d579_l6_ok
private def d605 : DesubTree := (DG 1 0)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 4) d605 = true := rfl
private def d579_l4 : List DesubTree := d605 :: d579_l5
private theorem d579_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 4 d579_l4 = true := checkDesubChildren_cons_of d605_ok d579_l5_ok
private def d606 : DesubTree := (DG 1 0)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 3) d606 = true := rfl
private def d579_l3 : List DesubTree := d606 :: d579_l4
private theorem d579_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 3 d579_l3 = true := checkDesubChildren_cons_of d606_ok d579_l4_ok
private def d607 : DesubTree := (DG 1 0)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 2) d607 = true := rfl
private def d579_l2 : List DesubTree := d607 :: d579_l3
private theorem d579_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 2 d579_l2 = true := checkDesubChildren_cons_of d607_ok d579_l3_ok
private def d608 : DesubTree := (DG 1 0)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 1) d608 = true := rfl
private def d579_l1 : List DesubTree := d608 :: d579_l2
private theorem d579_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 1 d579_l1 = true := checkDesubChildren_cons_of d608_ok d579_l2_ok
private def d609 : DesubTree := (DG 1 0)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 8).setS 2 0) d609 = true := rfl
private def d579_l0 : List DesubTree := d609 :: d579_l1
private theorem d579_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) 2 T 0 d579_l0 = true := checkDesubChildren_cons_of d609_ok d579_l1_ok
private def d579 : DesubTree := BS 2 d579_l0
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 8) d579 = true := checkDesubTree_branchS_of rfl d579_l0_ok
private def d578_l8 : List DesubTree := d579 :: d578_tl
private theorem d578_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 8 d578_l8 = true := checkDesubChildren_cons_of d579_ok d578_tl_ok
private def d610 : DesubTree := (DG 5 1)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 7) d610 = true := rfl
private def d578_l7 : List DesubTree := d610 :: d578_l8
private theorem d578_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 7 d578_l7 = true := checkDesubChildren_cons_of d610_ok d578_l8_ok
private def d611 : DesubTree := (DG 5 1)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 6) d611 = true := rfl
private def d578_l6 : List DesubTree := d611 :: d578_l7
private theorem d578_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 6 d578_l6 = true := checkDesubChildren_cons_of d611_ok d578_l7_ok
private def d612_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d612_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 7 d612_tl = true := rfl
private def d613_tl : List DesubTree := []
private theorem d613_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 9 d613_tl = true := rfl
private def d614_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d614_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 7 d614_tl = true := rfl
private def d615 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 677 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 678 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 6) d615 = true := rfl
private def d614_l6 : List DesubTree := d615 :: d614_tl
private theorem d614_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 6 d614_l6 = true := checkDesubChildren_cons_of d615_ok d614_tl_ok
private def d616 : DesubTree := (DG 0 1)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 5) d616 = true := rfl
private def d614_l5 : List DesubTree := d616 :: d614_l6
private theorem d614_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 5 d614_l5 = true := checkDesubChildren_cons_of d616_ok d614_l6_ok
private def d617 : DesubTree := (DG 0 1)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 4) d617 = true := rfl
private def d614_l4 : List DesubTree := d617 :: d614_l5
private theorem d614_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 4 d614_l4 = true := checkDesubChildren_cons_of d617_ok d614_l5_ok
private def d618 : DesubTree := (DG 0 1)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 3) d618 = true := rfl
private def d614_l3 : List DesubTree := d618 :: d614_l4
private theorem d614_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 3 d614_l3 = true := checkDesubChildren_cons_of d618_ok d614_l4_ok
private def d619 : DesubTree := (DG 0 1)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 2) d619 = true := rfl
private def d614_l2 : List DesubTree := d619 :: d614_l3
private theorem d614_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 2 d614_l2 = true := checkDesubChildren_cons_of d619_ok d614_l3_ok
private def d620 : DesubTree := (DG 0 1)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 1) d620 = true := rfl
private def d614_l1 : List DesubTree := d620 :: d614_l2
private theorem d614_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 1 d614_l1 = true := checkDesubChildren_cons_of d620_ok d614_l2_ok
private def d621 : DesubTree := (DG 0 1)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 0) d621 = true := rfl
private def d614_l0 : List DesubTree := d621 :: d614_l1
private theorem d614_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 0 d614_l0 = true := checkDesubChildren_cons_of d621_ok d614_l1_ok
private def d614 : DesubTree := BS 0 d614_l0
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 8) d614 = true := checkDesubTree_branchS_of rfl d614_l0_ok
private def d613_l8 : List DesubTree := d614 :: d613_tl
private theorem d613_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 8 d613_l8 = true := checkDesubChildren_cons_of d614_ok d613_tl_ok
private def d622 : DesubTree := (DG 4 0)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 7) d622 = true := rfl
private def d613_l7 : List DesubTree := d622 :: d613_l8
private theorem d613_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 7 d613_l7 = true := checkDesubChildren_cons_of d622_ok d613_l8_ok
private def d623 : DesubTree := (DG 4 0)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 6) d623 = true := rfl
private def d613_l6 : List DesubTree := d623 :: d613_l7
private theorem d613_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 6 d613_l6 = true := checkDesubChildren_cons_of d623_ok d613_l7_ok
private def d624_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d624_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 7 d624_tl = true := rfl
private def d625 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 672 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 673 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 6) d625 = true := rfl
private def d624_l6 : List DesubTree := d625 :: d624_tl
private theorem d624_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 6 d624_l6 = true := checkDesubChildren_cons_of d625_ok d624_tl_ok
private def d626 : DesubTree := (DG 0 1)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 5) d626 = true := rfl
private def d624_l5 : List DesubTree := d626 :: d624_l6
private theorem d624_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 5 d624_l5 = true := checkDesubChildren_cons_of d626_ok d624_l6_ok
private def d627 : DesubTree := (DG 0 1)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 4) d627 = true := rfl
private def d624_l4 : List DesubTree := d627 :: d624_l5
private theorem d624_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 4 d624_l4 = true := checkDesubChildren_cons_of d627_ok d624_l5_ok
private def d628 : DesubTree := (DG 0 1)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 3) d628 = true := rfl
private def d624_l3 : List DesubTree := d628 :: d624_l4
private theorem d624_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 3 d624_l3 = true := checkDesubChildren_cons_of d628_ok d624_l4_ok
private def d629 : DesubTree := (DG 0 1)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 2) d629 = true := rfl
private def d624_l2 : List DesubTree := d629 :: d624_l3
private theorem d624_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 2 d624_l2 = true := checkDesubChildren_cons_of d629_ok d624_l3_ok
private def d630 : DesubTree := (DG 0 1)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 1) d630 = true := rfl
private def d624_l1 : List DesubTree := d630 :: d624_l2
private theorem d624_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 1 d624_l1 = true := checkDesubChildren_cons_of d630_ok d624_l2_ok
private def d631 : DesubTree := (DG 0 1)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 0) d631 = true := rfl
private def d624_l0 : List DesubTree := d631 :: d624_l1
private theorem d624_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 0 d624_l0 = true := checkDesubChildren_cons_of d631_ok d624_l1_ok
private def d624 : DesubTree := BS 0 d624_l0
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 5) d624 = true := checkDesubTree_branchS_of rfl d624_l0_ok
private def d613_l5 : List DesubTree := d624 :: d613_l6
private theorem d613_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 5 d613_l5 = true := checkDesubChildren_cons_of d624_ok d613_l6_ok
private def d632 : DesubTree := (DG 4 0)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 4) d632 = true := rfl
private def d613_l4 : List DesubTree := d632 :: d613_l5
private theorem d613_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 4 d613_l4 = true := checkDesubChildren_cons_of d632_ok d613_l5_ok
private def d633 : DesubTree := (DG 4 0)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 3) d633 = true := rfl
private def d613_l3 : List DesubTree := d633 :: d613_l4
private theorem d613_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 3 d613_l3 = true := checkDesubChildren_cons_of d633_ok d613_l4_ok
private def d634 : DesubTree := (DG 4 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 2) d634 = true := rfl
private def d613_l2 : List DesubTree := d634 :: d613_l3
private theorem d613_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 2 d613_l2 = true := checkDesubChildren_cons_of d634_ok d613_l3_ok
private def d635 : DesubTree := (DG 4 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 1) d635 = true := rfl
private def d613_l1 : List DesubTree := d635 :: d613_l2
private theorem d613_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 1 d613_l1 = true := checkDesubChildren_cons_of d635_ok d613_l2_ok
private def d636 : DesubTree := (DG 4 0)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6).setP 1 0) d636 = true := rfl
private def d613_l0 : List DesubTree := d636 :: d613_l1
private theorem d613_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) 1 F 0 d613_l0 = true := checkDesubChildren_cons_of d636_ok d613_l1_ok
private def d613 : DesubTree := BP 1 d613_l0
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 6) d613 = true := checkDesubTree_branchP_of rfl d613_l0_ok
private def d612_l6 : List DesubTree := d613 :: d612_tl
private theorem d612_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 6 d612_l6 = true := checkDesubChildren_cons_of d613_ok d612_tl_ok
private def d637 : DesubTree := (DG 1 0)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 5) d637 = true := rfl
private def d612_l5 : List DesubTree := d637 :: d612_l6
private theorem d612_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 5 d612_l5 = true := checkDesubChildren_cons_of d637_ok d612_l6_ok
private def d638 : DesubTree := (DG 1 0)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 4) d638 = true := rfl
private def d612_l4 : List DesubTree := d638 :: d612_l5
private theorem d612_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 4 d612_l4 = true := checkDesubChildren_cons_of d638_ok d612_l5_ok
private def d639 : DesubTree := (DG 1 0)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 3) d639 = true := rfl
private def d612_l3 : List DesubTree := d639 :: d612_l4
private theorem d612_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 3 d612_l3 = true := checkDesubChildren_cons_of d639_ok d612_l4_ok
private def d640 : DesubTree := (DG 1 0)
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 2) d640 = true := rfl
private def d612_l2 : List DesubTree := d640 :: d612_l3
private theorem d612_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 2 d612_l2 = true := checkDesubChildren_cons_of d640_ok d612_l3_ok
private def d641 : DesubTree := (DG 1 0)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 1) d641 = true := rfl
private def d612_l1 : List DesubTree := d641 :: d612_l2
private theorem d612_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 1 d612_l1 = true := checkDesubChildren_cons_of d641_ok d612_l2_ok
private def d642 : DesubTree := (DG 1 0)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 8).setS 1 6).setP 3 5).setS 2 0) d642 = true := rfl
private def d612_l0 : List DesubTree := d642 :: d612_l1
private theorem d612_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) 2 T 0 d612_l0 = true := checkDesubChildren_cons_of d642_ok d612_l1_ok
private def d612 : DesubTree := BS 2 d612_l0
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 5) d612 = true := checkDesubTree_branchS_of rfl d612_l0_ok
private def d578_l5 : List DesubTree := d612 :: d578_l6
private theorem d578_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 5 d578_l5 = true := checkDesubChildren_cons_of d612_ok d578_l6_ok
private def d643 : DesubTree := (DG 5 1)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 4) d643 = true := rfl
private def d578_l4 : List DesubTree := d643 :: d578_l5
private theorem d578_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 4 d578_l4 = true := checkDesubChildren_cons_of d643_ok d578_l5_ok
private def d644 : DesubTree := (DG 5 1)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 3) d644 = true := rfl
private def d578_l3 : List DesubTree := d644 :: d578_l4
private theorem d578_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 3 d578_l3 = true := checkDesubChildren_cons_of d644_ok d578_l4_ok
private def d645 : DesubTree := (DG 5 1)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 2) d645 = true := rfl
private def d578_l2 : List DesubTree := d645 :: d578_l3
private theorem d578_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 2 d578_l2 = true := checkDesubChildren_cons_of d645_ok d578_l3_ok
private def d646 : DesubTree := (DG 5 1)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 1) d646 = true := rfl
private def d578_l1 : List DesubTree := d646 :: d578_l2
private theorem d578_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 1 d578_l1 = true := checkDesubChildren_cons_of d646_ok d578_l2_ok
private def d647 : DesubTree := (DG 5 1)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 8).setS 1 6).setP 3 0) d647 = true := rfl
private def d578_l0 : List DesubTree := d647 :: d578_l1
private theorem d578_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) 3 F 0 d578_l0 = true := checkDesubChildren_cons_of d647_ok d578_l1_ok
private def d578 : DesubTree := BP 3 d578_l0
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 6) d578 = true := checkDesubTree_branchP_of rfl d578_l0_ok
private def d577_l6 : List DesubTree := d578 :: d577_tl
private theorem d577_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 6 d577_l6 = true := checkDesubChildren_cons_of d578_ok d577_tl_ok
private def d648 : DesubTree := (DG 0 0)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 5) d648 = true := rfl
private def d577_l5 : List DesubTree := d648 :: d577_l6
private theorem d577_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 5 d577_l5 = true := checkDesubChildren_cons_of d648_ok d577_l6_ok
private def d649 : DesubTree := (DG 0 0)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 4) d649 = true := rfl
private def d577_l4 : List DesubTree := d649 :: d577_l5
private theorem d577_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 4 d577_l4 = true := checkDesubChildren_cons_of d649_ok d577_l5_ok
private def d650 : DesubTree := (DG 0 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 3) d650 = true := rfl
private def d577_l3 : List DesubTree := d650 :: d577_l4
private theorem d577_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 3 d577_l3 = true := checkDesubChildren_cons_of d650_ok d577_l4_ok
private def d651 : DesubTree := (DG 0 0)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 2) d651 = true := rfl
private def d577_l2 : List DesubTree := d651 :: d577_l3
private theorem d577_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 2 d577_l2 = true := checkDesubChildren_cons_of d651_ok d577_l3_ok
private def d652 : DesubTree := (DG 0 0)
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 1) d652 = true := rfl
private def d577_l1 : List DesubTree := d652 :: d577_l2
private theorem d577_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 1 d577_l1 = true := checkDesubChildren_cons_of d652_ok d577_l2_ok
private def d653 : DesubTree := (DG 0 0)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 8).setS 1 0) d653 = true := rfl
private def d577_l0 : List DesubTree := d653 :: d577_l1
private theorem d577_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 8) 1 T 0 d577_l0 = true := checkDesubChildren_cons_of d653_ok d577_l1_ok
private def d577 : DesubTree := BS 1 d577_l0
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 8) d577 = true := checkDesubTree_branchS_of rfl d577_l0_ok
private def d576_l8 : List DesubTree := d577 :: d576_tl
private theorem d576_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 8 d576_l8 = true := checkDesubChildren_cons_of d577_ok d576_tl_ok
private def d654_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 7) 1 T 3 d654_tl = true := rfl
private def d655_tl : List DesubTree := [(DG 5 1)]
private theorem d655_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 8 d655_tl = true := rfl
private def d656_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 7) 2 T 3 d656_tl = true := rfl
private def d657_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0)]
private theorem d657_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 7).setS 1 2).setP 3 7).setS 2 2) 1 F 0 d657_tl = true := rfl
private def d657 : DesubTree := BP 1 d657_tl
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 7).setS 1 2).setP 3 7).setS 2 2) d657 = true := checkDesubTree_branchP_of rfl d657_tl_ok
private def d656_l2 : List DesubTree := d657 :: d656_tl
private theorem d656_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 7) 2 T 2 d656_l2 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d658 : DesubTree := (DG 1 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 7).setS 1 2).setP 3 7).setS 2 1) d658 = true := rfl
private def d656_l1 : List DesubTree := d658 :: d656_l2
private theorem d656_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 7) 2 T 1 d656_l1 = true := checkDesubChildren_cons_of d658_ok d656_l2_ok
private def d659 : DesubTree := (DG 1 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 7).setS 1 2).setP 3 7).setS 2 0) d659 = true := rfl
private def d656_l0 : List DesubTree := d659 :: d656_l1
private theorem d656_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 7) 2 T 0 d656_l0 = true := checkDesubChildren_cons_of d659_ok d656_l1_ok
private def d656 : DesubTree := BS 2 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 7) d656 = true := checkDesubTree_branchS_of rfl d656_l0_ok
private def d655_l7 : List DesubTree := d656 :: d655_tl
private theorem d655_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 7 d655_l7 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d660 : DesubTree := (DG 5 1)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 6) d660 = true := rfl
private def d655_l6 : List DesubTree := d660 :: d655_l7
private theorem d655_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 6 d655_l6 = true := checkDesubChildren_cons_of d660_ok d655_l7_ok
private def d661 : DesubTree := (DG 5 1)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 5) d661 = true := rfl
private def d655_l5 : List DesubTree := d661 :: d655_l6
private theorem d655_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 5 d655_l5 = true := checkDesubChildren_cons_of d661_ok d655_l6_ok
private def d662 : DesubTree := (DG 5 1)
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 4) d662 = true := rfl
private def d655_l4 : List DesubTree := d662 :: d655_l5
private theorem d655_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 4 d655_l4 = true := checkDesubChildren_cons_of d662_ok d655_l5_ok
private def d663 : DesubTree := (DG 5 1)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 3) d663 = true := rfl
private def d655_l3 : List DesubTree := d663 :: d655_l4
private theorem d655_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 3 d655_l3 = true := checkDesubChildren_cons_of d663_ok d655_l4_ok
private def d664 : DesubTree := (DG 5 1)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 2) d664 = true := rfl
private def d655_l2 : List DesubTree := d664 :: d655_l3
private theorem d655_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 2 d655_l2 = true := checkDesubChildren_cons_of d664_ok d655_l3_ok
private def d665 : DesubTree := (DG 5 1)
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 1) d665 = true := rfl
private def d655_l1 : List DesubTree := d665 :: d655_l2
private theorem d655_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 1 d655_l1 = true := checkDesubChildren_cons_of d665_ok d655_l2_ok
private def d666 : DesubTree := (DG 5 1)
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 7).setS 1 2).setP 3 0) d666 = true := rfl
private def d655_l0 : List DesubTree := d666 :: d655_l1
private theorem d655_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) 3 F 0 d655_l0 = true := checkDesubChildren_cons_of d666_ok d655_l1_ok
private def d655 : DesubTree := BP 3 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 2) d655 = true := checkDesubTree_branchP_of rfl d655_l0_ok
private def d654_l2 : List DesubTree := d655 :: d654_tl
private theorem d654_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 7) 1 T 2 d654_l2 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d667 : DesubTree := (DG 0 0)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 1) d667 = true := rfl
private def d654_l1 : List DesubTree := d667 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 7) 1 T 1 d654_l1 = true := checkDesubChildren_cons_of d667_ok d654_l2_ok
private def d668 : DesubTree := (DG 0 0)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 7).setS 1 0) d668 = true := rfl
private def d654_l0 : List DesubTree := d668 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 7) 1 T 0 d654_l0 = true := checkDesubChildren_cons_of d668_ok d654_l1_ok
private def d654 : DesubTree := BS 1 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 7) d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def d576_l7 : List DesubTree := d654 :: d576_l8
private theorem d576_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 7 d576_l7 = true := checkDesubChildren_cons_of d654_ok d576_l8_ok
private def d669_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d669_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 6) 1 T 2 d669_tl = true := rfl
private def d670_tl : List DesubTree := [(DG 5 1),(DG 5 1)]
private theorem d670_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 7 d670_tl = true := rfl
private def d671_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d671_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 6) 2 T 2 d671_tl = true := rfl
private def d672_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0)]
private theorem d672_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 6).setS 1 1).setP 3 6).setS 2 1) 1 F 0 d672_tl = true := rfl
private def d672 : DesubTree := BP 1 d672_tl
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 6).setS 1 1).setP 3 6).setS 2 1) d672 = true := checkDesubTree_branchP_of rfl d672_tl_ok
private def d671_l1 : List DesubTree := d672 :: d671_tl
private theorem d671_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 6) 2 T 1 d671_l1 = true := checkDesubChildren_cons_of d672_ok d671_tl_ok
private def d673 : DesubTree := (DG 1 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 6).setS 1 1).setP 3 6).setS 2 0) d673 = true := rfl
private def d671_l0 : List DesubTree := d673 :: d671_l1
private theorem d671_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 6) 2 T 0 d671_l0 = true := checkDesubChildren_cons_of d673_ok d671_l1_ok
private def d671 : DesubTree := BS 2 d671_l0
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 6) d671 = true := checkDesubTree_branchS_of rfl d671_l0_ok
private def d670_l6 : List DesubTree := d671 :: d670_tl
private theorem d670_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 6 d670_l6 = true := checkDesubChildren_cons_of d671_ok d670_tl_ok
private def d674 : DesubTree := (DG 5 1)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 5) d674 = true := rfl
private def d670_l5 : List DesubTree := d674 :: d670_l6
private theorem d670_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 5 d670_l5 = true := checkDesubChildren_cons_of d674_ok d670_l6_ok
private def d675 : DesubTree := (DG 5 1)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 4) d675 = true := rfl
private def d670_l4 : List DesubTree := d675 :: d670_l5
private theorem d670_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 4 d670_l4 = true := checkDesubChildren_cons_of d675_ok d670_l5_ok
private def d676 : DesubTree := (DG 5 1)
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 3) d676 = true := rfl
private def d670_l3 : List DesubTree := d676 :: d670_l4
private theorem d670_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 3 d670_l3 = true := checkDesubChildren_cons_of d676_ok d670_l4_ok
private def d677 : DesubTree := (DG 5 1)
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 2) d677 = true := rfl
private def d670_l2 : List DesubTree := d677 :: d670_l3
private theorem d670_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 2 d670_l2 = true := checkDesubChildren_cons_of d677_ok d670_l3_ok
private def d678 : DesubTree := (DG 5 1)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 1) d678 = true := rfl
private def d670_l1 : List DesubTree := d678 :: d670_l2
private theorem d670_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 1 d670_l1 = true := checkDesubChildren_cons_of d678_ok d670_l2_ok
private def d679 : DesubTree := (DG 5 1)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 6).setS 1 1).setP 3 0) d679 = true := rfl
private def d670_l0 : List DesubTree := d679 :: d670_l1
private theorem d670_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) 3 F 0 d670_l0 = true := checkDesubChildren_cons_of d679_ok d670_l1_ok
private def d670 : DesubTree := BP 3 d670_l0
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 1) d670 = true := checkDesubTree_branchP_of rfl d670_l0_ok
private def d669_l1 : List DesubTree := d670 :: d669_tl
private theorem d669_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 6) 1 T 1 d669_l1 = true := checkDesubChildren_cons_of d670_ok d669_tl_ok
private def d680 : DesubTree := (DG 0 0)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 6).setS 1 0) d680 = true := rfl
private def d669_l0 : List DesubTree := d680 :: d669_l1
private theorem d669_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 6) 1 T 0 d669_l0 = true := checkDesubChildren_cons_of d680_ok d669_l1_ok
private def d669 : DesubTree := BS 1 d669_l0
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 6) d669 = true := checkDesubTree_branchS_of rfl d669_l0_ok
private def d576_l6 : List DesubTree := d669 :: d576_l7
private theorem d576_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 6 d576_l6 = true := checkDesubChildren_cons_of d669_ok d576_l7_ok
private def d681_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 7 d681_tl = true := rfl
private def d682_tl : List DesubTree := []
private theorem d682_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 9 d682_tl = true := rfl
private def d683_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d683_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 7 d683_tl = true := rfl
private def d684_tl : List DesubTree := []
private theorem d684_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 9 d684_tl = true := rfl
private def d685_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d685_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 7 d685_tl = true := rfl
private def d686 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 673 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 676 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 6) d686 = true := rfl
private def d685_l6 : List DesubTree := d686 :: d685_tl
private theorem d685_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 6 d685_l6 = true := checkDesubChildren_cons_of d686_ok d685_tl_ok
private def d687 : DesubTree := (DG 0 1)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 5) d687 = true := rfl
private def d685_l5 : List DesubTree := d687 :: d685_l6
private theorem d685_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 5 d685_l5 = true := checkDesubChildren_cons_of d687_ok d685_l6_ok
private def d688 : DesubTree := (DG 0 1)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 4) d688 = true := rfl
private def d685_l4 : List DesubTree := d688 :: d685_l5
private theorem d685_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 4 d685_l4 = true := checkDesubChildren_cons_of d688_ok d685_l5_ok
private def d689 : DesubTree := (DG 0 1)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 3) d689 = true := rfl
private def d685_l3 : List DesubTree := d689 :: d685_l4
private theorem d685_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 3 d685_l3 = true := checkDesubChildren_cons_of d689_ok d685_l4_ok
private def d690 : DesubTree := (DG 0 1)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 2) d690 = true := rfl
private def d685_l2 : List DesubTree := d690 :: d685_l3
private theorem d685_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 2 d685_l2 = true := checkDesubChildren_cons_of d690_ok d685_l3_ok
private def d691 : DesubTree := (DG 0 1)
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 1) d691 = true := rfl
private def d685_l1 : List DesubTree := d691 :: d685_l2
private theorem d685_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 1 d685_l1 = true := checkDesubChildren_cons_of d691_ok d685_l2_ok
private def d692 : DesubTree := (DG 0 1)
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8).setS 0 0) d692 = true := rfl
private def d685_l0 : List DesubTree := d692 :: d685_l1
private theorem d685_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) 0 T 0 d685_l0 = true := checkDesubChildren_cons_of d692_ok d685_l1_ok
private def d685 : DesubTree := BS 0 d685_l0
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 8) d685 = true := checkDesubTree_branchS_of rfl d685_l0_ok
private def d684_l8 : List DesubTree := d685 :: d684_tl
private theorem d684_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 8 d684_l8 = true := checkDesubChildren_cons_of d685_ok d684_tl_ok
private def d693 : DesubTree := (DG 4 0)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 7) d693 = true := rfl
private def d684_l7 : List DesubTree := d693 :: d684_l8
private theorem d684_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 7 d684_l7 = true := checkDesubChildren_cons_of d693_ok d684_l8_ok
private def d694 : DesubTree := (DG 4 0)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 6) d694 = true := rfl
private def d684_l6 : List DesubTree := d694 :: d684_l7
private theorem d684_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 6 d684_l6 = true := checkDesubChildren_cons_of d694_ok d684_l7_ok
private def d695_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d695_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 7 d695_tl = true := rfl
private def d696 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 671 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 674 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 6) d696 = true := rfl
private def d695_l6 : List DesubTree := d696 :: d695_tl
private theorem d695_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 6 d695_l6 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d697 : DesubTree := (DG 0 1)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 5) d697 = true := rfl
private def d695_l5 : List DesubTree := d697 :: d695_l6
private theorem d695_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 5 d695_l5 = true := checkDesubChildren_cons_of d697_ok d695_l6_ok
private def d698 : DesubTree := (DG 0 1)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 4) d698 = true := rfl
private def d695_l4 : List DesubTree := d698 :: d695_l5
private theorem d695_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 4 d695_l4 = true := checkDesubChildren_cons_of d698_ok d695_l5_ok
private def d699 : DesubTree := (DG 0 1)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 3) d699 = true := rfl
private def d695_l3 : List DesubTree := d699 :: d695_l4
private theorem d695_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 3 d695_l3 = true := checkDesubChildren_cons_of d699_ok d695_l4_ok
private def d700 : DesubTree := (DG 0 1)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 2) d700 = true := rfl
private def d695_l2 : List DesubTree := d700 :: d695_l3
private theorem d695_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 2 d695_l2 = true := checkDesubChildren_cons_of d700_ok d695_l3_ok
private def d701 : DesubTree := (DG 0 1)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 1) d701 = true := rfl
private def d695_l1 : List DesubTree := d701 :: d695_l2
private theorem d695_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 1 d695_l1 = true := checkDesubChildren_cons_of d701_ok d695_l2_ok
private def d702 : DesubTree := (DG 0 1)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5).setS 0 0) d702 = true := rfl
private def d695_l0 : List DesubTree := d702 :: d695_l1
private theorem d695_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) 0 T 0 d695_l0 = true := checkDesubChildren_cons_of d702_ok d695_l1_ok
private def d695 : DesubTree := BS 0 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 5) d695 = true := checkDesubTree_branchS_of rfl d695_l0_ok
private def d684_l5 : List DesubTree := d695 :: d684_l6
private theorem d684_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 5 d684_l5 = true := checkDesubChildren_cons_of d695_ok d684_l6_ok
private def d703 : DesubTree := (DG 4 0)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 4) d703 = true := rfl
private def d684_l4 : List DesubTree := d703 :: d684_l5
private theorem d684_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 4 d684_l4 = true := checkDesubChildren_cons_of d703_ok d684_l5_ok
private def d704 : DesubTree := (DG 4 0)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 3) d704 = true := rfl
private def d684_l3 : List DesubTree := d704 :: d684_l4
private theorem d684_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 3 d684_l3 = true := checkDesubChildren_cons_of d704_ok d684_l4_ok
private def d705 : DesubTree := (DG 4 0)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 2) d705 = true := rfl
private def d684_l2 : List DesubTree := d705 :: d684_l3
private theorem d684_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 2 d684_l2 = true := checkDesubChildren_cons_of d705_ok d684_l3_ok
private def d706 : DesubTree := (DG 4 0)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 1) d706 = true := rfl
private def d684_l1 : List DesubTree := d706 :: d684_l2
private theorem d684_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 1 d684_l1 = true := checkDesubChildren_cons_of d706_ok d684_l2_ok
private def d707 : DesubTree := (DG 4 0)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6).setP 1 0) d707 = true := rfl
private def d684_l0 : List DesubTree := d707 :: d684_l1
private theorem d684_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) 1 F 0 d684_l0 = true := checkDesubChildren_cons_of d707_ok d684_l1_ok
private def d684 : DesubTree := BP 1 d684_l0
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 6) d684 = true := checkDesubTree_branchP_of rfl d684_l0_ok
private def d683_l6 : List DesubTree := d684 :: d683_tl
private theorem d683_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 6 d683_l6 = true := checkDesubChildren_cons_of d684_ok d683_tl_ok
private def d708 : DesubTree := (DG 1 0)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 5) d708 = true := rfl
private def d683_l5 : List DesubTree := d708 :: d683_l6
private theorem d683_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 5 d683_l5 = true := checkDesubChildren_cons_of d708_ok d683_l6_ok
private def d709 : DesubTree := (DG 1 0)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 4) d709 = true := rfl
private def d683_l4 : List DesubTree := d709 :: d683_l5
private theorem d683_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 4 d683_l4 = true := checkDesubChildren_cons_of d709_ok d683_l5_ok
private def d710 : DesubTree := (DG 1 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 3) d710 = true := rfl
private def d683_l3 : List DesubTree := d710 :: d683_l4
private theorem d683_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 3 d683_l3 = true := checkDesubChildren_cons_of d710_ok d683_l4_ok
private def d711 : DesubTree := (DG 1 0)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 2) d711 = true := rfl
private def d683_l2 : List DesubTree := d711 :: d683_l3
private theorem d683_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 2 d683_l2 = true := checkDesubChildren_cons_of d711_ok d683_l3_ok
private def d712 : DesubTree := (DG 1 0)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 1) d712 = true := rfl
private def d683_l1 : List DesubTree := d712 :: d683_l2
private theorem d683_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 1 d683_l1 = true := checkDesubChildren_cons_of d712_ok d683_l2_ok
private def d713 : DesubTree := (DG 1 0)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 8).setS 2 0) d713 = true := rfl
private def d683_l0 : List DesubTree := d713 :: d683_l1
private theorem d683_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) 2 T 0 d683_l0 = true := checkDesubChildren_cons_of d713_ok d683_l1_ok
private def d683 : DesubTree := BS 2 d683_l0
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 8) d683 = true := checkDesubTree_branchS_of rfl d683_l0_ok
private def d682_l8 : List DesubTree := d683 :: d682_tl
private theorem d682_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 8 d682_l8 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d714 : DesubTree := (DG 5 1)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 7) d714 = true := rfl
private def d682_l7 : List DesubTree := d714 :: d682_l8
private theorem d682_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 7 d682_l7 = true := checkDesubChildren_cons_of d714_ok d682_l8_ok
private def d715 : DesubTree := (DG 5 1)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 6) d715 = true := rfl
private def d682_l6 : List DesubTree := d715 :: d682_l7
private theorem d682_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 6 d682_l6 = true := checkDesubChildren_cons_of d715_ok d682_l7_ok
private def d716_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d716_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 7 d716_tl = true := rfl
private def d717_tl : List DesubTree := []
private theorem d717_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 9 d717_tl = true := rfl
private def d718_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 7 d718_tl = true := rfl
private def d719 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 672 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 675 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 6) d719 = true := rfl
private def d718_l6 : List DesubTree := d719 :: d718_tl
private theorem d718_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 6 d718_l6 = true := checkDesubChildren_cons_of d719_ok d718_tl_ok
private def d720 : DesubTree := (DG 0 1)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 5) d720 = true := rfl
private def d718_l5 : List DesubTree := d720 :: d718_l6
private theorem d718_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 5 d718_l5 = true := checkDesubChildren_cons_of d720_ok d718_l6_ok
private def d721 : DesubTree := (DG 0 1)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 4) d721 = true := rfl
private def d718_l4 : List DesubTree := d721 :: d718_l5
private theorem d718_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 4 d718_l4 = true := checkDesubChildren_cons_of d721_ok d718_l5_ok
private def d722 : DesubTree := (DG 0 1)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 3) d722 = true := rfl
private def d718_l3 : List DesubTree := d722 :: d718_l4
private theorem d718_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 3 d718_l3 = true := checkDesubChildren_cons_of d722_ok d718_l4_ok
private def d723 : DesubTree := (DG 0 1)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 2) d723 = true := rfl
private def d718_l2 : List DesubTree := d723 :: d718_l3
private theorem d718_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 2 d718_l2 = true := checkDesubChildren_cons_of d723_ok d718_l3_ok
private def d724 : DesubTree := (DG 0 1)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 1) d724 = true := rfl
private def d718_l1 : List DesubTree := d724 :: d718_l2
private theorem d718_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 1 d718_l1 = true := checkDesubChildren_cons_of d724_ok d718_l2_ok
private def d725 : DesubTree := (DG 0 1)
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8).setS 0 0) d725 = true := rfl
private def d718_l0 : List DesubTree := d725 :: d718_l1
private theorem d718_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) 0 T 0 d718_l0 = true := checkDesubChildren_cons_of d725_ok d718_l1_ok
private def d718 : DesubTree := BS 0 d718_l0
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 8) d718 = true := checkDesubTree_branchS_of rfl d718_l0_ok
private def d717_l8 : List DesubTree := d718 :: d717_tl
private theorem d717_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 8 d717_l8 = true := checkDesubChildren_cons_of d718_ok d717_tl_ok
private def d726 : DesubTree := (DG 4 0)
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 7) d726 = true := rfl
private def d717_l7 : List DesubTree := d726 :: d717_l8
private theorem d717_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 7 d717_l7 = true := checkDesubChildren_cons_of d726_ok d717_l8_ok
private def d727 : DesubTree := (DG 4 0)
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 6) d727 = true := rfl
private def d717_l6 : List DesubTree := d727 :: d717_l7
private theorem d717_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 6 d717_l6 = true := checkDesubChildren_cons_of d727_ok d717_l7_ok
private def d728_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d728_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 7 d728_tl = true := rfl
private def d729 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 670 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 671 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 6) d729 = true := rfl
private def d728_l6 : List DesubTree := d729 :: d728_tl
private theorem d728_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 6 d728_l6 = true := checkDesubChildren_cons_of d729_ok d728_tl_ok
private def d730 : DesubTree := (DG 0 1)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 5) d730 = true := rfl
private def d728_l5 : List DesubTree := d730 :: d728_l6
private theorem d728_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 5 d728_l5 = true := checkDesubChildren_cons_of d730_ok d728_l6_ok
private def d731 : DesubTree := (DG 0 1)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 4) d731 = true := rfl
private def d728_l4 : List DesubTree := d731 :: d728_l5
private theorem d728_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 4 d728_l4 = true := checkDesubChildren_cons_of d731_ok d728_l5_ok
private def d732 : DesubTree := (DG 0 1)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 3) d732 = true := rfl
private def d728_l3 : List DesubTree := d732 :: d728_l4
private theorem d728_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 3 d728_l3 = true := checkDesubChildren_cons_of d732_ok d728_l4_ok
private def d733 : DesubTree := (DG 0 1)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 2) d733 = true := rfl
private def d728_l2 : List DesubTree := d733 :: d728_l3
private theorem d728_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 2 d728_l2 = true := checkDesubChildren_cons_of d733_ok d728_l3_ok
private def d734 : DesubTree := (DG 0 1)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 1) d734 = true := rfl
private def d728_l1 : List DesubTree := d734 :: d728_l2
private theorem d728_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 1 d728_l1 = true := checkDesubChildren_cons_of d734_ok d728_l2_ok
private def d735 : DesubTree := (DG 0 1)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5).setS 0 0) d735 = true := rfl
private def d728_l0 : List DesubTree := d735 :: d728_l1
private theorem d728_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) 0 T 0 d728_l0 = true := checkDesubChildren_cons_of d735_ok d728_l1_ok
private def d728 : DesubTree := BS 0 d728_l0
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 5) d728 = true := checkDesubTree_branchS_of rfl d728_l0_ok
private def d717_l5 : List DesubTree := d728 :: d717_l6
private theorem d717_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 5 d717_l5 = true := checkDesubChildren_cons_of d728_ok d717_l6_ok
private def d736 : DesubTree := (DG 4 0)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 4) d736 = true := rfl
private def d717_l4 : List DesubTree := d736 :: d717_l5
private theorem d717_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 4 d717_l4 = true := checkDesubChildren_cons_of d736_ok d717_l5_ok
private def d737 : DesubTree := (DG 4 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 3) d737 = true := rfl
private def d717_l3 : List DesubTree := d737 :: d717_l4
private theorem d717_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 3 d717_l3 = true := checkDesubChildren_cons_of d737_ok d717_l4_ok
private def d738 : DesubTree := (DG 4 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 2) d738 = true := rfl
private def d717_l2 : List DesubTree := d738 :: d717_l3
private theorem d717_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 2 d717_l2 = true := checkDesubChildren_cons_of d738_ok d717_l3_ok
private def d739 : DesubTree := (DG 4 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 1) d739 = true := rfl
private def d717_l1 : List DesubTree := d739 :: d717_l2
private theorem d717_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 1 d717_l1 = true := checkDesubChildren_cons_of d739_ok d717_l2_ok
private def d740 : DesubTree := (DG 4 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6).setP 1 0) d740 = true := rfl
private def d717_l0 : List DesubTree := d740 :: d717_l1
private theorem d717_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) 1 F 0 d717_l0 = true := checkDesubChildren_cons_of d740_ok d717_l1_ok
private def d717 : DesubTree := BP 1 d717_l0
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 6) d717 = true := checkDesubTree_branchP_of rfl d717_l0_ok
private def d716_l6 : List DesubTree := d717 :: d716_tl
private theorem d716_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 6 d716_l6 = true := checkDesubChildren_cons_of d717_ok d716_tl_ok
private def d741 : DesubTree := (DG 1 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 5) d741 = true := rfl
private def d716_l5 : List DesubTree := d741 :: d716_l6
private theorem d716_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 5 d716_l5 = true := checkDesubChildren_cons_of d741_ok d716_l6_ok
private def d742 : DesubTree := (DG 1 0)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 4) d742 = true := rfl
private def d716_l4 : List DesubTree := d742 :: d716_l5
private theorem d716_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 4 d716_l4 = true := checkDesubChildren_cons_of d742_ok d716_l5_ok
private def d743 : DesubTree := (DG 1 0)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 3) d743 = true := rfl
private def d716_l3 : List DesubTree := d743 :: d716_l4
private theorem d716_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 3 d716_l3 = true := checkDesubChildren_cons_of d743_ok d716_l4_ok
private def d744 : DesubTree := (DG 1 0)
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 2) d744 = true := rfl
private def d716_l2 : List DesubTree := d744 :: d716_l3
private theorem d716_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 2 d716_l2 = true := checkDesubChildren_cons_of d744_ok d716_l3_ok
private def d745 : DesubTree := (DG 1 0)
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 1) d745 = true := rfl
private def d716_l1 : List DesubTree := d745 :: d716_l2
private theorem d716_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 1 d716_l1 = true := checkDesubChildren_cons_of d745_ok d716_l2_ok
private def d746 : DesubTree := (DG 1 0)
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 5).setS 1 6).setP 3 5).setS 2 0) d746 = true := rfl
private def d716_l0 : List DesubTree := d746 :: d716_l1
private theorem d716_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) 2 T 0 d716_l0 = true := checkDesubChildren_cons_of d746_ok d716_l1_ok
private def d716 : DesubTree := BS 2 d716_l0
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 5) d716 = true := checkDesubTree_branchS_of rfl d716_l0_ok
private def d682_l5 : List DesubTree := d716 :: d682_l6
private theorem d682_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 5 d682_l5 = true := checkDesubChildren_cons_of d716_ok d682_l6_ok
private def d747 : DesubTree := (DG 5 1)
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 4) d747 = true := rfl
private def d682_l4 : List DesubTree := d747 :: d682_l5
private theorem d682_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 4 d682_l4 = true := checkDesubChildren_cons_of d747_ok d682_l5_ok
private def d748 : DesubTree := (DG 5 1)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 3) d748 = true := rfl
private def d682_l3 : List DesubTree := d748 :: d682_l4
private theorem d682_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 3 d682_l3 = true := checkDesubChildren_cons_of d748_ok d682_l4_ok
private def d749 : DesubTree := (DG 5 1)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 2) d749 = true := rfl
private def d682_l2 : List DesubTree := d749 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 2 d682_l2 = true := checkDesubChildren_cons_of d749_ok d682_l3_ok
private def d750 : DesubTree := (DG 5 1)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 1) d750 = true := rfl
private def d682_l1 : List DesubTree := d750 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 1 d682_l1 = true := checkDesubChildren_cons_of d750_ok d682_l2_ok
private def d751 : DesubTree := (DG 5 1)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 5).setS 1 6).setP 3 0) d751 = true := rfl
private def d682_l0 : List DesubTree := d751 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) 3 F 0 d682_l0 = true := checkDesubChildren_cons_of d751_ok d682_l1_ok
private def d682 : DesubTree := BP 3 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 6) d682 = true := checkDesubTree_branchP_of rfl d682_l0_ok
private def d681_l6 : List DesubTree := d682 :: d681_tl
private theorem d681_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 6 d681_l6 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d752 : DesubTree := (DG 0 0)
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 5) d752 = true := rfl
private def d681_l5 : List DesubTree := d752 :: d681_l6
private theorem d681_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 5 d681_l5 = true := checkDesubChildren_cons_of d752_ok d681_l6_ok
private def d753 : DesubTree := (DG 0 0)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 4) d753 = true := rfl
private def d681_l4 : List DesubTree := d753 :: d681_l5
private theorem d681_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 4 d681_l4 = true := checkDesubChildren_cons_of d753_ok d681_l5_ok
private def d754 : DesubTree := (DG 0 0)
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 3) d754 = true := rfl
private def d681_l3 : List DesubTree := d754 :: d681_l4
private theorem d681_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 3 d681_l3 = true := checkDesubChildren_cons_of d754_ok d681_l4_ok
private def d755 : DesubTree := (DG 0 0)
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 2) d755 = true := rfl
private def d681_l2 : List DesubTree := d755 :: d681_l3
private theorem d681_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 2 d681_l2 = true := checkDesubChildren_cons_of d755_ok d681_l3_ok
private def d756 : DesubTree := (DG 0 0)
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 1) d756 = true := rfl
private def d681_l1 : List DesubTree := d756 :: d681_l2
private theorem d681_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 1 d681_l1 = true := checkDesubChildren_cons_of d756_ok d681_l2_ok
private def d757 : DesubTree := (DG 0 0)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 5).setS 1 0) d757 = true := rfl
private def d681_l0 : List DesubTree := d757 :: d681_l1
private theorem d681_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 5) 1 T 0 d681_l0 = true := checkDesubChildren_cons_of d757_ok d681_l1_ok
private def d681 : DesubTree := BS 1 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 5) d681 = true := checkDesubTree_branchS_of rfl d681_l0_ok
private def d576_l5 : List DesubTree := d681 :: d576_l6
private theorem d576_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 5 d576_l5 = true := checkDesubChildren_cons_of d681_ok d576_l6_ok
private def d758_tl : List DesubTree := [(DG 0 0)]
private theorem d758_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 10 d758_tl = true := rfl
private def d759_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d759_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 9) 3 F 5 d759_tl = true := rfl
private def d760_tl : List DesubTree := [(DG 1 0)]
private theorem d760_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 10 d760_tl = true := rfl
private def d761_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 9) 1 F 0 d761_tl = true := rfl
private def d761 : DesubTree := BP 1 d761_tl
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 9) d761 = true := checkDesubTree_branchP_of rfl d761_tl_ok
private def d760_l9 : List DesubTree := d761 :: d760_tl
private theorem d760_l9_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 9 d760_l9 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d762 : DesubTree := (DG 1 0)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 8) d762 = true := rfl
private def d760_l8 : List DesubTree := d762 :: d760_l9
private theorem d760_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 8 d760_l8 = true := checkDesubChildren_cons_of d762_ok d760_l9_ok
private def d763 : DesubTree := (DG 1 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 7) d763 = true := rfl
private def d760_l7 : List DesubTree := d763 :: d760_l8
private theorem d760_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 7 d760_l7 = true := checkDesubChildren_cons_of d763_ok d760_l8_ok
private def d764 : DesubTree := (DG 1 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 6) d764 = true := rfl
private def d760_l6 : List DesubTree := d764 :: d760_l7
private theorem d760_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 6 d760_l6 = true := checkDesubChildren_cons_of d764_ok d760_l7_ok
private def d765 : DesubTree := (DG 1 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 5) d765 = true := rfl
private def d760_l5 : List DesubTree := d765 :: d760_l6
private theorem d760_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 5 d760_l5 = true := checkDesubChildren_cons_of d765_ok d760_l6_ok
private def d766 : DesubTree := (DG 1 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 4) d766 = true := rfl
private def d760_l4 : List DesubTree := d766 :: d760_l5
private theorem d760_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 4 d760_l4 = true := checkDesubChildren_cons_of d766_ok d760_l5_ok
private def d767 : DesubTree := (DG 1 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 3) d767 = true := rfl
private def d760_l3 : List DesubTree := d767 :: d760_l4
private theorem d760_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 3 d760_l3 = true := checkDesubChildren_cons_of d767_ok d760_l4_ok
private def d768 : DesubTree := (DG 1 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 2) d768 = true := rfl
private def d760_l2 : List DesubTree := d768 :: d760_l3
private theorem d760_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 2 d760_l2 = true := checkDesubChildren_cons_of d768_ok d760_l3_ok
private def d769 : DesubTree := (DG 1 0)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 1) d769 = true := rfl
private def d760_l1 : List DesubTree := d769 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 1 d760_l1 = true := checkDesubChildren_cons_of d769_ok d760_l2_ok
private def d770 : DesubTree := (DG 1 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 4).setS 1 9).setP 3 4).setS 2 0) d770 = true := rfl
private def d760_l0 : List DesubTree := d770 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) 2 T 0 d760_l0 = true := checkDesubChildren_cons_of d770_ok d760_l1_ok
private def d760 : DesubTree := BS 2 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 4) d760 = true := checkDesubTree_branchS_of rfl d760_l0_ok
private def d759_l4 : List DesubTree := d760 :: d759_tl
private theorem d759_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 9) 3 F 4 d759_l4 = true := checkDesubChildren_cons_of d760_ok d759_tl_ok
private def d771 : DesubTree := (DG 5 1)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 3) d771 = true := rfl
private def d759_l3 : List DesubTree := d771 :: d759_l4
private theorem d759_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 9) 3 F 3 d759_l3 = true := checkDesubChildren_cons_of d771_ok d759_l4_ok
private def d772 : DesubTree := (DG 5 1)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 2) d772 = true := rfl
private def d759_l2 : List DesubTree := d772 :: d759_l3
private theorem d759_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 9) 3 F 2 d759_l2 = true := checkDesubChildren_cons_of d772_ok d759_l3_ok
private def d773 : DesubTree := (DG 5 1)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 1) d773 = true := rfl
private def d759_l1 : List DesubTree := d773 :: d759_l2
private theorem d759_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 9) 3 F 1 d759_l1 = true := checkDesubChildren_cons_of d773_ok d759_l2_ok
private def d774 : DesubTree := (DG 5 1)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 4).setS 1 9).setP 3 0) d774 = true := rfl
private def d759_l0 : List DesubTree := d774 :: d759_l1
private theorem d759_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 9) 3 F 0 d759_l0 = true := checkDesubChildren_cons_of d774_ok d759_l1_ok
private def d759 : DesubTree := BP 3 d759_l0
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 9) d759 = true := checkDesubTree_branchP_of rfl d759_l0_ok
private def d758_l9 : List DesubTree := d759 :: d758_tl
private theorem d758_l9_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 9 d758_l9 = true := checkDesubChildren_cons_of d759_ok d758_tl_ok
private def d775 : DesubTree := (DG 0 0)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 8) d775 = true := rfl
private def d758_l8 : List DesubTree := d775 :: d758_l9
private theorem d758_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 8 d758_l8 = true := checkDesubChildren_cons_of d775_ok d758_l9_ok
private def d776 : DesubTree := (DG 0 0)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 7) d776 = true := rfl
private def d758_l7 : List DesubTree := d776 :: d758_l8
private theorem d758_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 7 d758_l7 = true := checkDesubChildren_cons_of d776_ok d758_l8_ok
private def d777 : DesubTree := (DG 0 0)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 6) d777 = true := rfl
private def d758_l6 : List DesubTree := d777 :: d758_l7
private theorem d758_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 6 d758_l6 = true := checkDesubChildren_cons_of d777_ok d758_l7_ok
private def d778 : DesubTree := (DG 0 0)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 5) d778 = true := rfl
private def d758_l5 : List DesubTree := d778 :: d758_l6
private theorem d758_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 5 d758_l5 = true := checkDesubChildren_cons_of d778_ok d758_l6_ok
private def d779 : DesubTree := (DG 0 0)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 4) d779 = true := rfl
private def d758_l4 : List DesubTree := d779 :: d758_l5
private theorem d758_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 4 d758_l4 = true := checkDesubChildren_cons_of d779_ok d758_l5_ok
private def d780 : DesubTree := (DG 0 0)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 3) d780 = true := rfl
private def d758_l3 : List DesubTree := d780 :: d758_l4
private theorem d758_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 3 d758_l3 = true := checkDesubChildren_cons_of d780_ok d758_l4_ok
private def d781 : DesubTree := (DG 0 0)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 2) d781 = true := rfl
private def d758_l2 : List DesubTree := d781 :: d758_l3
private theorem d758_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 2 d758_l2 = true := checkDesubChildren_cons_of d781_ok d758_l3_ok
private def d782 : DesubTree := (DG 0 0)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 1) d782 = true := rfl
private def d758_l1 : List DesubTree := d782 :: d758_l2
private theorem d758_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 1 d758_l1 = true := checkDesubChildren_cons_of d782_ok d758_l2_ok
private def d783 : DesubTree := (DG 0 0)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 4).setS 1 0) d783 = true := rfl
private def d758_l0 : List DesubTree := d783 :: d758_l1
private theorem d758_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 4) 1 T 0 d758_l0 = true := checkDesubChildren_cons_of d783_ok d758_l1_ok
private def d758 : DesubTree := BS 1 d758_l0
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 4) d758 = true := checkDesubTree_branchS_of rfl d758_l0_ok
private def d576_l4 : List DesubTree := d758 :: d576_l5
private theorem d576_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 4 d576_l4 = true := checkDesubChildren_cons_of d758_ok d576_l5_ok
private def d784_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 8 d784_tl = true := rfl
private def d785_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 7) 3 F 4 d785_tl = true := rfl
private def d786_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d786_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 8 d786_tl = true := rfl
private def d787_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7) 1 F 4 d787_tl = true := rfl
private def d788_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d788_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3) 0 T 5 d788_tl = true := rfl
private def d789 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DG 2 0),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3).setS 0 4) d789 = true := rfl
private def d788_l4 : List DesubTree := d789 :: d788_tl
private theorem d788_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3) 0 T 4 d788_l4 = true := checkDesubChildren_cons_of d789_ok d788_tl_ok
private def d790 : DesubTree := (DG 0 1)
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3).setS 0 3) d790 = true := rfl
private def d788_l3 : List DesubTree := d790 :: d788_l4
private theorem d788_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3) 0 T 3 d788_l3 = true := checkDesubChildren_cons_of d790_ok d788_l4_ok
private def d791 : DesubTree := (DG 0 1)
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3).setS 0 2) d791 = true := rfl
private def d788_l2 : List DesubTree := d791 :: d788_l3
private theorem d788_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3) 0 T 2 d788_l2 = true := checkDesubChildren_cons_of d791_ok d788_l3_ok
private def d792 : DesubTree := (DG 0 1)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3).setS 0 1) d792 = true := rfl
private def d788_l1 : List DesubTree := d792 :: d788_l2
private theorem d788_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3) 0 T 1 d788_l1 = true := checkDesubChildren_cons_of d792_ok d788_l2_ok
private def d793 : DesubTree := (DG 0 1)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3).setS 0 0) d793 = true := rfl
private def d788_l0 : List DesubTree := d793 :: d788_l1
private theorem d788_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3) 0 T 0 d788_l0 = true := checkDesubChildren_cons_of d793_ok d788_l1_ok
private def d788 : DesubTree := BS 0 d788_l0
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 3) d788 = true := checkDesubTree_branchS_of rfl d788_l0_ok
private def d787_l3 : List DesubTree := d788 :: d787_tl
private theorem d787_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7) 1 F 3 d787_l3 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d794 : DesubTree := (DG 4 0)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 2) d794 = true := rfl
private def d787_l2 : List DesubTree := d794 :: d787_l3
private theorem d787_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7) 1 F 2 d787_l2 = true := checkDesubChildren_cons_of d794_ok d787_l3_ok
private def d795 : DesubTree := (DG 4 0)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 1) d795 = true := rfl
private def d787_l1 : List DesubTree := d795 :: d787_l2
private theorem d787_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7) 1 F 1 d787_l1 = true := checkDesubChildren_cons_of d795_ok d787_l2_ok
private def d796 : DesubTree := (DG 4 0)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7).setP 1 0) d796 = true := rfl
private def d787_l0 : List DesubTree := d796 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7) 1 F 0 d787_l0 = true := checkDesubChildren_cons_of d796_ok d787_l1_ok
private def d787 : DesubTree := BP 1 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 7) d787 = true := checkDesubTree_branchP_of rfl d787_l0_ok
private def d786_l7 : List DesubTree := d787 :: d786_tl
private theorem d786_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 7 d786_l7 = true := checkDesubChildren_cons_of d787_ok d786_tl_ok
private def d797 : DesubTree := (DG 1 0)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 6) d797 = true := rfl
private def d786_l6 : List DesubTree := d797 :: d786_l7
private theorem d786_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 6 d786_l6 = true := checkDesubChildren_cons_of d797_ok d786_l7_ok
private def d798 : DesubTree := (DG 1 0)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 5) d798 = true := rfl
private def d786_l5 : List DesubTree := d798 :: d786_l6
private theorem d786_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 5 d786_l5 = true := checkDesubChildren_cons_of d798_ok d786_l6_ok
private def d799_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d799_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4) 1 F 4 d799_tl = true := rfl
private def d800_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d800_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3) 0 T 5 d800_tl = true := rfl
private def d801 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3).setS 0 4) d801 = true := rfl
private def d800_l4 : List DesubTree := d801 :: d800_tl
private theorem d800_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3) 0 T 4 d800_l4 = true := checkDesubChildren_cons_of d801_ok d800_tl_ok
private def d802 : DesubTree := (DG 0 1)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3).setS 0 3) d802 = true := rfl
private def d800_l3 : List DesubTree := d802 :: d800_l4
private theorem d800_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3) 0 T 3 d800_l3 = true := checkDesubChildren_cons_of d802_ok d800_l4_ok
private def d803 : DesubTree := (DG 0 1)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3).setS 0 2) d803 = true := rfl
private def d800_l2 : List DesubTree := d803 :: d800_l3
private theorem d800_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3) 0 T 2 d800_l2 = true := checkDesubChildren_cons_of d803_ok d800_l3_ok
private def d804 : DesubTree := (DG 0 1)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3).setS 0 1) d804 = true := rfl
private def d800_l1 : List DesubTree := d804 :: d800_l2
private theorem d800_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3) 0 T 1 d800_l1 = true := checkDesubChildren_cons_of d804_ok d800_l2_ok
private def d805 : DesubTree := (DG 0 1)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3).setS 0 0) d805 = true := rfl
private def d800_l0 : List DesubTree := d805 :: d800_l1
private theorem d800_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3) 0 T 0 d800_l0 = true := checkDesubChildren_cons_of d805_ok d800_l1_ok
private def d800 : DesubTree := BS 0 d800_l0
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 3) d800 = true := checkDesubTree_branchS_of rfl d800_l0_ok
private def d799_l3 : List DesubTree := d800 :: d799_tl
private theorem d799_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4) 1 F 3 d799_l3 = true := checkDesubChildren_cons_of d800_ok d799_tl_ok
private def d806 : DesubTree := (DG 4 0)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 2) d806 = true := rfl
private def d799_l2 : List DesubTree := d806 :: d799_l3
private theorem d799_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4) 1 F 2 d799_l2 = true := checkDesubChildren_cons_of d806_ok d799_l3_ok
private def d807 : DesubTree := (DG 4 0)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 1) d807 = true := rfl
private def d799_l1 : List DesubTree := d807 :: d799_l2
private theorem d799_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4) 1 F 1 d799_l1 = true := checkDesubChildren_cons_of d807_ok d799_l2_ok
private def d808 : DesubTree := (DG 4 0)
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4).setP 1 0) d808 = true := rfl
private def d799_l0 : List DesubTree := d808 :: d799_l1
private theorem d799_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4) 1 F 0 d799_l0 = true := checkDesubChildren_cons_of d808_ok d799_l1_ok
private def d799 : DesubTree := BP 1 d799_l0
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 4) d799 = true := checkDesubTree_branchP_of rfl d799_l0_ok
private def d786_l4 : List DesubTree := d799 :: d786_l5
private theorem d786_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 4 d786_l4 = true := checkDesubChildren_cons_of d799_ok d786_l5_ok
private def d809 : DesubTree := (DG 1 0)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 3) d809 = true := rfl
private def d786_l3 : List DesubTree := d809 :: d786_l4
private theorem d786_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 3 d786_l3 = true := checkDesubChildren_cons_of d809_ok d786_l4_ok
private def d810 : DesubTree := (DG 1 0)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 2) d810 = true := rfl
private def d786_l2 : List DesubTree := d810 :: d786_l3
private theorem d786_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 2 d786_l2 = true := checkDesubChildren_cons_of d810_ok d786_l3_ok
private def d811 : DesubTree := (DG 1 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 1) d811 = true := rfl
private def d786_l1 : List DesubTree := d811 :: d786_l2
private theorem d786_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 1 d786_l1 = true := checkDesubChildren_cons_of d811_ok d786_l2_ok
private def d812 : DesubTree := (DG 1 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 7).setP 3 3).setS 2 0) d812 = true := rfl
private def d786_l0 : List DesubTree := d812 :: d786_l1
private theorem d786_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) 2 T 0 d786_l0 = true := checkDesubChildren_cons_of d812_ok d786_l1_ok
private def d786 : DesubTree := BS 2 d786_l0
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 3) d786 = true := checkDesubTree_branchS_of rfl d786_l0_ok
private def d785_l3 : List DesubTree := d786 :: d785_tl
private theorem d785_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 7) 3 F 3 d785_l3 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d813 : DesubTree := (DG 5 1)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 2) d813 = true := rfl
private def d785_l2 : List DesubTree := d813 :: d785_l3
private theorem d785_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 7) 3 F 2 d785_l2 = true := checkDesubChildren_cons_of d813_ok d785_l3_ok
private def d814 : DesubTree := (DG 5 1)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 1) d814 = true := rfl
private def d785_l1 : List DesubTree := d814 :: d785_l2
private theorem d785_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 7) 3 F 1 d785_l1 = true := checkDesubChildren_cons_of d814_ok d785_l2_ok
private def d815 : DesubTree := (DG 5 1)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 7).setP 3 0) d815 = true := rfl
private def d785_l0 : List DesubTree := d815 :: d785_l1
private theorem d785_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 7) 3 F 0 d785_l0 = true := checkDesubChildren_cons_of d815_ok d785_l1_ok
private def d785 : DesubTree := BP 3 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 7) d785 = true := checkDesubTree_branchP_of rfl d785_l0_ok
private def d784_l7 : List DesubTree := d785 :: d784_tl
private theorem d784_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 7 d784_l7 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d816 : DesubTree := (DG 0 0)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 6) d816 = true := rfl
private def d784_l6 : List DesubTree := d816 :: d784_l7
private theorem d784_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 6 d784_l6 = true := checkDesubChildren_cons_of d816_ok d784_l7_ok
private def d817 : DesubTree := (DG 0 0)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 5) d817 = true := rfl
private def d784_l5 : List DesubTree := d817 :: d784_l6
private theorem d784_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 5 d784_l5 = true := checkDesubChildren_cons_of d817_ok d784_l6_ok
private def d818_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d818_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 4) 3 F 4 d818_tl = true := rfl
private def d819_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d819_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 8 d819_tl = true := rfl
private def d820_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d820_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7) 1 F 4 d820_tl = true := rfl
private def d821_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d821_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3) 0 T 5 d821_tl = true := rfl
private def d822 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3).setS 0 4) d822 = true := rfl
private def d821_l4 : List DesubTree := d822 :: d821_tl
private theorem d821_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3) 0 T 4 d821_l4 = true := checkDesubChildren_cons_of d822_ok d821_tl_ok
private def d823 : DesubTree := (DG 0 1)
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3).setS 0 3) d823 = true := rfl
private def d821_l3 : List DesubTree := d823 :: d821_l4
private theorem d821_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3) 0 T 3 d821_l3 = true := checkDesubChildren_cons_of d823_ok d821_l4_ok
private def d824 : DesubTree := (DG 0 1)
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3).setS 0 2) d824 = true := rfl
private def d821_l2 : List DesubTree := d824 :: d821_l3
private theorem d821_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3) 0 T 2 d821_l2 = true := checkDesubChildren_cons_of d824_ok d821_l3_ok
private def d825 : DesubTree := (DG 0 1)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3).setS 0 1) d825 = true := rfl
private def d821_l1 : List DesubTree := d825 :: d821_l2
private theorem d821_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3) 0 T 1 d821_l1 = true := checkDesubChildren_cons_of d825_ok d821_l2_ok
private def d826 : DesubTree := (DG 0 1)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3).setS 0 0) d826 = true := rfl
private def d821_l0 : List DesubTree := d826 :: d821_l1
private theorem d821_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3) 0 T 0 d821_l0 = true := checkDesubChildren_cons_of d826_ok d821_l1_ok
private def d821 : DesubTree := BS 0 d821_l0
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 3) d821 = true := checkDesubTree_branchS_of rfl d821_l0_ok
private def d820_l3 : List DesubTree := d821 :: d820_tl
private theorem d820_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7) 1 F 3 d820_l3 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d827 : DesubTree := (DG 4 0)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 2) d827 = true := rfl
private def d820_l2 : List DesubTree := d827 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7) 1 F 2 d820_l2 = true := checkDesubChildren_cons_of d827_ok d820_l3_ok
private def d828 : DesubTree := (DG 4 0)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 1) d828 = true := rfl
private def d820_l1 : List DesubTree := d828 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7) 1 F 1 d820_l1 = true := checkDesubChildren_cons_of d828_ok d820_l2_ok
private def d829 : DesubTree := (DG 4 0)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7).setP 1 0) d829 = true := rfl
private def d820_l0 : List DesubTree := d829 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7) 1 F 0 d820_l0 = true := checkDesubChildren_cons_of d829_ok d820_l1_ok
private def d820 : DesubTree := BP 1 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 7) d820 = true := checkDesubTree_branchP_of rfl d820_l0_ok
private def d819_l7 : List DesubTree := d820 :: d819_tl
private theorem d819_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 7 d819_l7 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d830 : DesubTree := (DG 1 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 6) d830 = true := rfl
private def d819_l6 : List DesubTree := d830 :: d819_l7
private theorem d819_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 6 d819_l6 = true := checkDesubChildren_cons_of d830_ok d819_l7_ok
private def d831 : DesubTree := (DG 1 0)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 5) d831 = true := rfl
private def d819_l5 : List DesubTree := d831 :: d819_l6
private theorem d819_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 5 d819_l5 = true := checkDesubChildren_cons_of d831_ok d819_l6_ok
private def d832_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d832_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4) 1 F 4 d832_tl = true := rfl
private def d833_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d833_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3) 0 T 5 d833_tl = true := rfl
private def d834 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3).setS 0 4) d834 = true := rfl
private def d833_l4 : List DesubTree := d834 :: d833_tl
private theorem d833_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3) 0 T 4 d833_l4 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d835 : DesubTree := (DG 0 1)
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3).setS 0 3) d835 = true := rfl
private def d833_l3 : List DesubTree := d835 :: d833_l4
private theorem d833_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3) 0 T 3 d833_l3 = true := checkDesubChildren_cons_of d835_ok d833_l4_ok
private def d836 : DesubTree := (DG 0 1)
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3).setS 0 2) d836 = true := rfl
private def d833_l2 : List DesubTree := d836 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3) 0 T 2 d833_l2 = true := checkDesubChildren_cons_of d836_ok d833_l3_ok
private def d837 : DesubTree := (DG 0 1)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3).setS 0 1) d837 = true := rfl
private def d833_l1 : List DesubTree := d837 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3) 0 T 1 d833_l1 = true := checkDesubChildren_cons_of d837_ok d833_l2_ok
private def d838 : DesubTree := (DG 0 1)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3).setS 0 0) d838 = true := rfl
private def d833_l0 : List DesubTree := d838 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3) 0 T 0 d833_l0 = true := checkDesubChildren_cons_of d838_ok d833_l1_ok
private def d833 : DesubTree := BS 0 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 3) d833 = true := checkDesubTree_branchS_of rfl d833_l0_ok
private def d832_l3 : List DesubTree := d833 :: d832_tl
private theorem d832_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4) 1 F 3 d832_l3 = true := checkDesubChildren_cons_of d833_ok d832_tl_ok
private def d839 : DesubTree := (DG 4 0)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 2) d839 = true := rfl
private def d832_l2 : List DesubTree := d839 :: d832_l3
private theorem d832_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4) 1 F 2 d832_l2 = true := checkDesubChildren_cons_of d839_ok d832_l3_ok
private def d840 : DesubTree := (DG 4 0)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 1) d840 = true := rfl
private def d832_l1 : List DesubTree := d840 :: d832_l2
private theorem d832_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4) 1 F 1 d832_l1 = true := checkDesubChildren_cons_of d840_ok d832_l2_ok
private def d841 : DesubTree := (DG 4 0)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4).setP 1 0) d841 = true := rfl
private def d832_l0 : List DesubTree := d841 :: d832_l1
private theorem d832_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4) 1 F 0 d832_l0 = true := checkDesubChildren_cons_of d841_ok d832_l1_ok
private def d832 : DesubTree := BP 1 d832_l0
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 4) d832 = true := checkDesubTree_branchP_of rfl d832_l0_ok
private def d819_l4 : List DesubTree := d832 :: d819_l5
private theorem d819_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 4 d819_l4 = true := checkDesubChildren_cons_of d832_ok d819_l5_ok
private def d842 : DesubTree := (DG 1 0)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 3) d842 = true := rfl
private def d819_l3 : List DesubTree := d842 :: d819_l4
private theorem d819_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 3 d819_l3 = true := checkDesubChildren_cons_of d842_ok d819_l4_ok
private def d843 : DesubTree := (DG 1 0)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 2) d843 = true := rfl
private def d819_l2 : List DesubTree := d843 :: d819_l3
private theorem d819_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 2 d819_l2 = true := checkDesubChildren_cons_of d843_ok d819_l3_ok
private def d844 : DesubTree := (DG 1 0)
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 1) d844 = true := rfl
private def d819_l1 : List DesubTree := d844 :: d819_l2
private theorem d819_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 1 d819_l1 = true := checkDesubChildren_cons_of d844_ok d819_l2_ok
private def d845 : DesubTree := (DG 1 0)
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 3).setS 1 4).setP 3 3).setS 2 0) d845 = true := rfl
private def d819_l0 : List DesubTree := d845 :: d819_l1
private theorem d819_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) 2 T 0 d819_l0 = true := checkDesubChildren_cons_of d845_ok d819_l1_ok
private def d819 : DesubTree := BS 2 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 3) d819 = true := checkDesubTree_branchS_of rfl d819_l0_ok
private def d818_l3 : List DesubTree := d819 :: d818_tl
private theorem d818_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 4) 3 F 3 d818_l3 = true := checkDesubChildren_cons_of d819_ok d818_tl_ok
private def d846 : DesubTree := (DG 5 1)
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 2) d846 = true := rfl
private def d818_l2 : List DesubTree := d846 :: d818_l3
private theorem d818_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 4) 3 F 2 d818_l2 = true := checkDesubChildren_cons_of d846_ok d818_l3_ok
private def d847 : DesubTree := (DG 5 1)
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 1) d847 = true := rfl
private def d818_l1 : List DesubTree := d847 :: d818_l2
private theorem d818_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 4) 3 F 1 d818_l1 = true := checkDesubChildren_cons_of d847_ok d818_l2_ok
private def d848 : DesubTree := (DG 5 1)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 3).setS 1 4).setP 3 0) d848 = true := rfl
private def d818_l0 : List DesubTree := d848 :: d818_l1
private theorem d818_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 4) 3 F 0 d818_l0 = true := checkDesubChildren_cons_of d848_ok d818_l1_ok
private def d818 : DesubTree := BP 3 d818_l0
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 4) d818 = true := checkDesubTree_branchP_of rfl d818_l0_ok
private def d784_l4 : List DesubTree := d818 :: d784_l5
private theorem d784_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 4 d784_l4 = true := checkDesubChildren_cons_of d818_ok d784_l5_ok
private def d849 : DesubTree := (DG 0 0)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 3) d849 = true := rfl
private def d784_l3 : List DesubTree := d849 :: d784_l4
private theorem d784_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 3 d784_l3 = true := checkDesubChildren_cons_of d849_ok d784_l4_ok
private def d850 : DesubTree := (DG 0 0)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 2) d850 = true := rfl
private def d784_l2 : List DesubTree := d850 :: d784_l3
private theorem d784_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 2 d784_l2 = true := checkDesubChildren_cons_of d850_ok d784_l3_ok
private def d851 : DesubTree := (DG 0 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 1) d851 = true := rfl
private def d784_l1 : List DesubTree := d851 :: d784_l2
private theorem d784_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 1 d784_l1 = true := checkDesubChildren_cons_of d851_ok d784_l2_ok
private def d852 : DesubTree := (DG 0 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 3).setS 1 0) d852 = true := rfl
private def d784_l0 : List DesubTree := d852 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 3) 1 T 0 d784_l0 = true := checkDesubChildren_cons_of d852_ok d784_l1_ok
private def d784 : DesubTree := BS 1 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 3) d784 = true := checkDesubTree_branchS_of rfl d784_l0_ok
private def d576_l3 : List DesubTree := d784 :: d576_l4
private theorem d576_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 3 d576_l3 = true := checkDesubChildren_cons_of d784_ok d576_l4_ok
private def d853_tl : List DesubTree := []
private theorem d853_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 11 d853_tl = true := rfl
private def d854_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d854_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 10) 3 F 3 d854_tl = true := rfl
private def d855_tl : List DesubTree := []
private theorem d855_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 11 d855_tl = true := rfl
private def d856_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d856_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10) 1 F 3 d856_tl = true := rfl
private def d857_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d857_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 9 d857_tl = true := rfl
private def d858 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 8) d858 = true := rfl
private def d857_l8 : List DesubTree := d858 :: d857_tl
private theorem d857_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 8 d857_l8 = true := checkDesubChildren_cons_of d858_ok d857_tl_ok
private def d859 : DesubTree := (DG 0 1)
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 7) d859 = true := rfl
private def d857_l7 : List DesubTree := d859 :: d857_l8
private theorem d857_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 7 d857_l7 = true := checkDesubChildren_cons_of d859_ok d857_l8_ok
private def d860 : DesubTree := (DG 0 1)
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 6) d860 = true := rfl
private def d857_l6 : List DesubTree := d860 :: d857_l7
private theorem d857_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 6 d857_l6 = true := checkDesubChildren_cons_of d860_ok d857_l7_ok
private def d861 : DesubTree := (DG 0 1)
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 5) d861 = true := rfl
private def d857_l5 : List DesubTree := d861 :: d857_l6
private theorem d857_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 5 d857_l5 = true := checkDesubChildren_cons_of d861_ok d857_l6_ok
private def d862 : DesubTree := (DG 0 1)
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 4) d862 = true := rfl
private def d857_l4 : List DesubTree := d862 :: d857_l5
private theorem d857_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 4 d857_l4 = true := checkDesubChildren_cons_of d862_ok d857_l5_ok
private def d863 : DesubTree := (DG 0 1)
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 3) d863 = true := rfl
private def d857_l3 : List DesubTree := d863 :: d857_l4
private theorem d857_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 3 d857_l3 = true := checkDesubChildren_cons_of d863_ok d857_l4_ok
private def d864 : DesubTree := (DG 0 1)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 2) d864 = true := rfl
private def d857_l2 : List DesubTree := d864 :: d857_l3
private theorem d857_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 2 d857_l2 = true := checkDesubChildren_cons_of d864_ok d857_l3_ok
private def d865 : DesubTree := (DG 0 1)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 1) d865 = true := rfl
private def d857_l1 : List DesubTree := d865 :: d857_l2
private theorem d857_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 1 d857_l1 = true := checkDesubChildren_cons_of d865_ok d857_l2_ok
private def d866 : DesubTree := (DG 0 1)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2).setS 0 0) d866 = true := rfl
private def d857_l0 : List DesubTree := d866 :: d857_l1
private theorem d857_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) 0 T 0 d857_l0 = true := checkDesubChildren_cons_of d866_ok d857_l1_ok
private def d857 : DesubTree := BS 0 d857_l0
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 2) d857 = true := checkDesubTree_branchS_of rfl d857_l0_ok
private def d856_l2 : List DesubTree := d857 :: d856_tl
private theorem d856_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10) 1 F 2 d856_l2 = true := checkDesubChildren_cons_of d857_ok d856_tl_ok
private def d867 : DesubTree := (DG 4 0)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 1) d867 = true := rfl
private def d856_l1 : List DesubTree := d867 :: d856_l2
private theorem d856_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10) 1 F 1 d856_l1 = true := checkDesubChildren_cons_of d867_ok d856_l2_ok
private def d868 : DesubTree := (DG 4 0)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10).setP 1 0) d868 = true := rfl
private def d856_l0 : List DesubTree := d868 :: d856_l1
private theorem d856_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10) 1 F 0 d856_l0 = true := checkDesubChildren_cons_of d868_ok d856_l1_ok
private def d856 : DesubTree := BP 1 d856_l0
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 10) d856 = true := checkDesubTree_branchP_of rfl d856_l0_ok
private def d855_l10 : List DesubTree := d856 :: d855_tl
private theorem d855_l10_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 10 d855_l10 = true := checkDesubChildren_cons_of d856_ok d855_tl_ok
private def d869 : DesubTree := (DG 1 0)
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 9) d869 = true := rfl
private def d855_l9 : List DesubTree := d869 :: d855_l10
private theorem d855_l9_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 9 d855_l9 = true := checkDesubChildren_cons_of d869_ok d855_l10_ok
private def d870_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d870_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8) 1 F 3 d870_tl = true := rfl
private def d871_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d871_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 9 d871_tl = true := rfl
private def d872 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 8) d872 = true := rfl
private def d871_l8 : List DesubTree := d872 :: d871_tl
private theorem d871_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 8 d871_l8 = true := checkDesubChildren_cons_of d872_ok d871_tl_ok
private def d873 : DesubTree := (DG 0 1)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 7) d873 = true := rfl
private def d871_l7 : List DesubTree := d873 :: d871_l8
private theorem d871_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 7 d871_l7 = true := checkDesubChildren_cons_of d873_ok d871_l8_ok
private def d874 : DesubTree := (DG 0 1)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 6) d874 = true := rfl
private def d871_l6 : List DesubTree := d874 :: d871_l7
private theorem d871_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 6 d871_l6 = true := checkDesubChildren_cons_of d874_ok d871_l7_ok
private def d875 : DesubTree := (DG 0 1)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 5) d875 = true := rfl
private def d871_l5 : List DesubTree := d875 :: d871_l6
private theorem d871_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 5 d871_l5 = true := checkDesubChildren_cons_of d875_ok d871_l6_ok
private def d876 : DesubTree := (DG 0 1)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 4) d876 = true := rfl
private def d871_l4 : List DesubTree := d876 :: d871_l5
private theorem d871_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 4 d871_l4 = true := checkDesubChildren_cons_of d876_ok d871_l5_ok
private def d877 : DesubTree := (DG 0 1)
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 3) d877 = true := rfl
private def d871_l3 : List DesubTree := d877 :: d871_l4
private theorem d871_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 3 d871_l3 = true := checkDesubChildren_cons_of d877_ok d871_l4_ok
private def d878 : DesubTree := (DG 0 1)
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 2) d878 = true := rfl
private def d871_l2 : List DesubTree := d878 :: d871_l3
private theorem d871_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 2 d871_l2 = true := checkDesubChildren_cons_of d878_ok d871_l3_ok
private def d879 : DesubTree := (DG 0 1)
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 1) d879 = true := rfl
private def d871_l1 : List DesubTree := d879 :: d871_l2
private theorem d871_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 1 d871_l1 = true := checkDesubChildren_cons_of d879_ok d871_l2_ok
private def d880 : DesubTree := (DG 0 1)
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2).setS 0 0) d880 = true := rfl
private def d871_l0 : List DesubTree := d880 :: d871_l1
private theorem d871_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) 0 T 0 d871_l0 = true := checkDesubChildren_cons_of d880_ok d871_l1_ok
private def d871 : DesubTree := BS 0 d871_l0
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 2) d871 = true := checkDesubTree_branchS_of rfl d871_l0_ok
private def d870_l2 : List DesubTree := d871 :: d870_tl
private theorem d870_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8) 1 F 2 d870_l2 = true := checkDesubChildren_cons_of d871_ok d870_tl_ok
private def d881 : DesubTree := (DG 4 0)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 1) d881 = true := rfl
private def d870_l1 : List DesubTree := d881 :: d870_l2
private theorem d870_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8) 1 F 1 d870_l1 = true := checkDesubChildren_cons_of d881_ok d870_l2_ok
private def d882 : DesubTree := (DG 4 0)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8).setP 1 0) d882 = true := rfl
private def d870_l0 : List DesubTree := d882 :: d870_l1
private theorem d870_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8) 1 F 0 d870_l0 = true := checkDesubChildren_cons_of d882_ok d870_l1_ok
private def d870 : DesubTree := BP 1 d870_l0
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 8) d870 = true := checkDesubTree_branchP_of rfl d870_l0_ok
private def d855_l8 : List DesubTree := d870 :: d855_l9
private theorem d855_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 8 d855_l8 = true := checkDesubChildren_cons_of d870_ok d855_l9_ok
private def d883 : DesubTree := (DG 1 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 7) d883 = true := rfl
private def d855_l7 : List DesubTree := d883 :: d855_l8
private theorem d855_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 7 d855_l7 = true := checkDesubChildren_cons_of d883_ok d855_l8_ok
private def d884 : DesubTree := (DG 1 0)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 6) d884 = true := rfl
private def d855_l6 : List DesubTree := d884 :: d855_l7
private theorem d855_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 6 d855_l6 = true := checkDesubChildren_cons_of d884_ok d855_l7_ok
private def d885 : DesubTree := (DG 1 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 5) d885 = true := rfl
private def d855_l5 : List DesubTree := d885 :: d855_l6
private theorem d855_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 5 d855_l5 = true := checkDesubChildren_cons_of d885_ok d855_l6_ok
private def d886 : DesubTree := (DG 1 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 4) d886 = true := rfl
private def d855_l4 : List DesubTree := d886 :: d855_l5
private theorem d855_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 4 d855_l4 = true := checkDesubChildren_cons_of d886_ok d855_l5_ok
private def d887 : DesubTree := (DG 1 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 3) d887 = true := rfl
private def d855_l3 : List DesubTree := d887 :: d855_l4
private theorem d855_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 3 d855_l3 = true := checkDesubChildren_cons_of d887_ok d855_l4_ok
private def d888 : DesubTree := (DG 1 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 2) d888 = true := rfl
private def d855_l2 : List DesubTree := d888 :: d855_l3
private theorem d855_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 2 d855_l2 = true := checkDesubChildren_cons_of d888_ok d855_l3_ok
private def d889 : DesubTree := (DG 1 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 1) d889 = true := rfl
private def d855_l1 : List DesubTree := d889 :: d855_l2
private theorem d855_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 1 d855_l1 = true := checkDesubChildren_cons_of d889_ok d855_l2_ok
private def d890 : DesubTree := (DG 1 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 10).setP 3 2).setS 2 0) d890 = true := rfl
private def d855_l0 : List DesubTree := d890 :: d855_l1
private theorem d855_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) 2 T 0 d855_l0 = true := checkDesubChildren_cons_of d890_ok d855_l1_ok
private def d855 : DesubTree := BS 2 d855_l0
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 2) d855 = true := checkDesubTree_branchS_of rfl d855_l0_ok
private def d854_l2 : List DesubTree := d855 :: d854_tl
private theorem d854_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 10) 3 F 2 d854_l2 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d891 : DesubTree := (DG 5 1)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 1) d891 = true := rfl
private def d854_l1 : List DesubTree := d891 :: d854_l2
private theorem d854_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 10) 3 F 1 d854_l1 = true := checkDesubChildren_cons_of d891_ok d854_l2_ok
private def d892 : DesubTree := (DG 5 1)
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 10).setP 3 0) d892 = true := rfl
private def d854_l0 : List DesubTree := d892 :: d854_l1
private theorem d854_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 10) 3 F 0 d854_l0 = true := checkDesubChildren_cons_of d892_ok d854_l1_ok
private def d854 : DesubTree := BP 3 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 10) d854 = true := checkDesubTree_branchP_of rfl d854_l0_ok
private def d853_l10 : List DesubTree := d854 :: d853_tl
private theorem d853_l10_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 10 d853_l10 = true := checkDesubChildren_cons_of d854_ok d853_tl_ok
private def d893 : DesubTree := (DG 0 0)
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 9) d893 = true := rfl
private def d853_l9 : List DesubTree := d893 :: d853_l10
private theorem d853_l9_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 9 d853_l9 = true := checkDesubChildren_cons_of d893_ok d853_l10_ok
private def d894_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d894_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 8) 3 F 3 d894_tl = true := rfl
private def d895_tl : List DesubTree := []
private theorem d895_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 11 d895_tl = true := rfl
private def d896_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d896_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10) 1 F 3 d896_tl = true := rfl
private def d897_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d897_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 9 d897_tl = true := rfl
private def d898 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 8) d898 = true := rfl
private def d897_l8 : List DesubTree := d898 :: d897_tl
private theorem d897_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 8 d897_l8 = true := checkDesubChildren_cons_of d898_ok d897_tl_ok
private def d899 : DesubTree := (DG 0 1)
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 7) d899 = true := rfl
private def d897_l7 : List DesubTree := d899 :: d897_l8
private theorem d897_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 7 d897_l7 = true := checkDesubChildren_cons_of d899_ok d897_l8_ok
private def d900 : DesubTree := (DG 0 1)
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 6) d900 = true := rfl
private def d897_l6 : List DesubTree := d900 :: d897_l7
private theorem d897_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 6 d897_l6 = true := checkDesubChildren_cons_of d900_ok d897_l7_ok
private def d901 : DesubTree := (DG 0 1)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 5) d901 = true := rfl
private def d897_l5 : List DesubTree := d901 :: d897_l6
private theorem d897_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 5 d897_l5 = true := checkDesubChildren_cons_of d901_ok d897_l6_ok
private def d902 : DesubTree := (DG 0 1)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 4) d902 = true := rfl
private def d897_l4 : List DesubTree := d902 :: d897_l5
private theorem d897_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 4 d897_l4 = true := checkDesubChildren_cons_of d902_ok d897_l5_ok
private def d903 : DesubTree := (DG 0 1)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 3) d903 = true := rfl
private def d897_l3 : List DesubTree := d903 :: d897_l4
private theorem d897_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 3 d897_l3 = true := checkDesubChildren_cons_of d903_ok d897_l4_ok
private def d904 : DesubTree := (DG 0 1)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 2) d904 = true := rfl
private def d897_l2 : List DesubTree := d904 :: d897_l3
private theorem d897_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 2 d897_l2 = true := checkDesubChildren_cons_of d904_ok d897_l3_ok
private def d905 : DesubTree := (DG 0 1)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 1) d905 = true := rfl
private def d897_l1 : List DesubTree := d905 :: d897_l2
private theorem d897_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 1 d897_l1 = true := checkDesubChildren_cons_of d905_ok d897_l2_ok
private def d906 : DesubTree := (DG 0 1)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2).setS 0 0) d906 = true := rfl
private def d897_l0 : List DesubTree := d906 :: d897_l1
private theorem d897_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) 0 T 0 d897_l0 = true := checkDesubChildren_cons_of d906_ok d897_l1_ok
private def d897 : DesubTree := BS 0 d897_l0
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 2) d897 = true := checkDesubTree_branchS_of rfl d897_l0_ok
private def d896_l2 : List DesubTree := d897 :: d896_tl
private theorem d896_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10) 1 F 2 d896_l2 = true := checkDesubChildren_cons_of d897_ok d896_tl_ok
private def d907 : DesubTree := (DG 4 0)
private theorem d907_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 1) d907 = true := rfl
private def d896_l1 : List DesubTree := d907 :: d896_l2
private theorem d896_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10) 1 F 1 d896_l1 = true := checkDesubChildren_cons_of d907_ok d896_l2_ok
private def d908 : DesubTree := (DG 4 0)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10).setP 1 0) d908 = true := rfl
private def d896_l0 : List DesubTree := d908 :: d896_l1
private theorem d896_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10) 1 F 0 d896_l0 = true := checkDesubChildren_cons_of d908_ok d896_l1_ok
private def d896 : DesubTree := BP 1 d896_l0
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 10) d896 = true := checkDesubTree_branchP_of rfl d896_l0_ok
private def d895_l10 : List DesubTree := d896 :: d895_tl
private theorem d895_l10_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 10 d895_l10 = true := checkDesubChildren_cons_of d896_ok d895_tl_ok
private def d909 : DesubTree := (DG 1 0)
private theorem d909_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 9) d909 = true := rfl
private def d895_l9 : List DesubTree := d909 :: d895_l10
private theorem d895_l9_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 9 d895_l9 = true := checkDesubChildren_cons_of d909_ok d895_l10_ok
private def d910_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d910_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8) 1 F 3 d910_tl = true := rfl
private def d911_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d911_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 9 d911_tl = true := rfl
private def d912 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d912_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 8) d912 = true := rfl
private def d911_l8 : List DesubTree := d912 :: d911_tl
private theorem d911_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 8 d911_l8 = true := checkDesubChildren_cons_of d912_ok d911_tl_ok
private def d913 : DesubTree := (DG 0 1)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 7) d913 = true := rfl
private def d911_l7 : List DesubTree := d913 :: d911_l8
private theorem d911_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 7 d911_l7 = true := checkDesubChildren_cons_of d913_ok d911_l8_ok
private def d914 : DesubTree := (DG 0 1)
private theorem d914_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 6) d914 = true := rfl
private def d911_l6 : List DesubTree := d914 :: d911_l7
private theorem d911_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 6 d911_l6 = true := checkDesubChildren_cons_of d914_ok d911_l7_ok
private def d915 : DesubTree := (DG 0 1)
private theorem d915_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 5) d915 = true := rfl
private def d911_l5 : List DesubTree := d915 :: d911_l6
private theorem d911_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 5 d911_l5 = true := checkDesubChildren_cons_of d915_ok d911_l6_ok
private def d916 : DesubTree := (DG 0 1)
private theorem d916_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 4) d916 = true := rfl
private def d911_l4 : List DesubTree := d916 :: d911_l5
private theorem d911_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 4 d911_l4 = true := checkDesubChildren_cons_of d916_ok d911_l5_ok
private def d917 : DesubTree := (DG 0 1)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 3) d917 = true := rfl
private def d911_l3 : List DesubTree := d917 :: d911_l4
private theorem d911_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 3 d911_l3 = true := checkDesubChildren_cons_of d917_ok d911_l4_ok
private def d918 : DesubTree := (DG 0 1)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 2) d918 = true := rfl
private def d911_l2 : List DesubTree := d918 :: d911_l3
private theorem d911_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 2 d911_l2 = true := checkDesubChildren_cons_of d918_ok d911_l3_ok
private def d919 : DesubTree := (DG 0 1)
private theorem d919_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 1) d919 = true := rfl
private def d911_l1 : List DesubTree := d919 :: d911_l2
private theorem d911_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 1 d911_l1 = true := checkDesubChildren_cons_of d919_ok d911_l2_ok
private def d920 : DesubTree := (DG 0 1)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2).setS 0 0) d920 = true := rfl
private def d911_l0 : List DesubTree := d920 :: d911_l1
private theorem d911_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) 0 T 0 d911_l0 = true := checkDesubChildren_cons_of d920_ok d911_l1_ok
private def d911 : DesubTree := BS 0 d911_l0
private theorem d911_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 2) d911 = true := checkDesubTree_branchS_of rfl d911_l0_ok
private def d910_l2 : List DesubTree := d911 :: d910_tl
private theorem d910_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8) 1 F 2 d910_l2 = true := checkDesubChildren_cons_of d911_ok d910_tl_ok
private def d921 : DesubTree := (DG 4 0)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 1) d921 = true := rfl
private def d910_l1 : List DesubTree := d921 :: d910_l2
private theorem d910_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8) 1 F 1 d910_l1 = true := checkDesubChildren_cons_of d921_ok d910_l2_ok
private def d922 : DesubTree := (DG 4 0)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8).setP 1 0) d922 = true := rfl
private def d910_l0 : List DesubTree := d922 :: d910_l1
private theorem d910_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8) 1 F 0 d910_l0 = true := checkDesubChildren_cons_of d922_ok d910_l1_ok
private def d910 : DesubTree := BP 1 d910_l0
private theorem d910_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 8) d910 = true := checkDesubTree_branchP_of rfl d910_l0_ok
private def d895_l8 : List DesubTree := d910 :: d895_l9
private theorem d895_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 8 d895_l8 = true := checkDesubChildren_cons_of d910_ok d895_l9_ok
private def d923 : DesubTree := (DG 1 0)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 7) d923 = true := rfl
private def d895_l7 : List DesubTree := d923 :: d895_l8
private theorem d895_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 7 d895_l7 = true := checkDesubChildren_cons_of d923_ok d895_l8_ok
private def d924 : DesubTree := (DG 1 0)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 6) d924 = true := rfl
private def d895_l6 : List DesubTree := d924 :: d895_l7
private theorem d895_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 6 d895_l6 = true := checkDesubChildren_cons_of d924_ok d895_l7_ok
private def d925 : DesubTree := (DG 1 0)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 5) d925 = true := rfl
private def d895_l5 : List DesubTree := d925 :: d895_l6
private theorem d895_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 5 d895_l5 = true := checkDesubChildren_cons_of d925_ok d895_l6_ok
private def d926 : DesubTree := (DG 1 0)
private theorem d926_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 4) d926 = true := rfl
private def d895_l4 : List DesubTree := d926 :: d895_l5
private theorem d895_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 4 d895_l4 = true := checkDesubChildren_cons_of d926_ok d895_l5_ok
private def d927 : DesubTree := (DG 1 0)
private theorem d927_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 3) d927 = true := rfl
private def d895_l3 : List DesubTree := d927 :: d895_l4
private theorem d895_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 3 d895_l3 = true := checkDesubChildren_cons_of d927_ok d895_l4_ok
private def d928 : DesubTree := (DG 1 0)
private theorem d928_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 2) d928 = true := rfl
private def d895_l2 : List DesubTree := d928 :: d895_l3
private theorem d895_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 2 d895_l2 = true := checkDesubChildren_cons_of d928_ok d895_l3_ok
private def d929 : DesubTree := (DG 1 0)
private theorem d929_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 1) d929 = true := rfl
private def d895_l1 : List DesubTree := d929 :: d895_l2
private theorem d895_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 1 d895_l1 = true := checkDesubChildren_cons_of d929_ok d895_l2_ok
private def d930 : DesubTree := (DG 1 0)
private theorem d930_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 2).setS 1 8).setP 3 2).setS 2 0) d930 = true := rfl
private def d895_l0 : List DesubTree := d930 :: d895_l1
private theorem d895_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) 2 T 0 d895_l0 = true := checkDesubChildren_cons_of d930_ok d895_l1_ok
private def d895 : DesubTree := BS 2 d895_l0
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 2) d895 = true := checkDesubTree_branchS_of rfl d895_l0_ok
private def d894_l2 : List DesubTree := d895 :: d894_tl
private theorem d894_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 8) 3 F 2 d894_l2 = true := checkDesubChildren_cons_of d895_ok d894_tl_ok
private def d931 : DesubTree := (DG 5 1)
private theorem d931_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 1) d931 = true := rfl
private def d894_l1 : List DesubTree := d931 :: d894_l2
private theorem d894_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 8) 3 F 1 d894_l1 = true := checkDesubChildren_cons_of d931_ok d894_l2_ok
private def d932 : DesubTree := (DG 5 1)
private theorem d932_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 2).setS 1 8).setP 3 0) d932 = true := rfl
private def d894_l0 : List DesubTree := d932 :: d894_l1
private theorem d894_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 8) 3 F 0 d894_l0 = true := checkDesubChildren_cons_of d932_ok d894_l1_ok
private def d894 : DesubTree := BP 3 d894_l0
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 8) d894 = true := checkDesubTree_branchP_of rfl d894_l0_ok
private def d853_l8 : List DesubTree := d894 :: d853_l9
private theorem d853_l8_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 8 d853_l8 = true := checkDesubChildren_cons_of d894_ok d853_l9_ok
private def d933 : DesubTree := (DG 0 0)
private theorem d933_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 7) d933 = true := rfl
private def d853_l7 : List DesubTree := d933 :: d853_l8
private theorem d853_l7_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 7 d853_l7 = true := checkDesubChildren_cons_of d933_ok d853_l8_ok
private def d934 : DesubTree := (DG 0 0)
private theorem d934_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 6) d934 = true := rfl
private def d853_l6 : List DesubTree := d934 :: d853_l7
private theorem d853_l6_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 6 d853_l6 = true := checkDesubChildren_cons_of d934_ok d853_l7_ok
private def d935 : DesubTree := (DG 0 0)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 5) d935 = true := rfl
private def d853_l5 : List DesubTree := d935 :: d853_l6
private theorem d853_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 5 d853_l5 = true := checkDesubChildren_cons_of d935_ok d853_l6_ok
private def d936 : DesubTree := (DG 0 0)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 4) d936 = true := rfl
private def d853_l4 : List DesubTree := d936 :: d853_l5
private theorem d853_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 4 d853_l4 = true := checkDesubChildren_cons_of d936_ok d853_l5_ok
private def d937 : DesubTree := (DG 0 0)
private theorem d937_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 3) d937 = true := rfl
private def d853_l3 : List DesubTree := d937 :: d853_l4
private theorem d853_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 3 d853_l3 = true := checkDesubChildren_cons_of d937_ok d853_l4_ok
private def d938 : DesubTree := (DG 0 0)
private theorem d938_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 2) d938 = true := rfl
private def d853_l2 : List DesubTree := d938 :: d853_l3
private theorem d853_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 2 d853_l2 = true := checkDesubChildren_cons_of d938_ok d853_l3_ok
private def d939 : DesubTree := (DG 0 0)
private theorem d939_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 1) d939 = true := rfl
private def d853_l1 : List DesubTree := d939 :: d853_l2
private theorem d853_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 1 d853_l1 = true := checkDesubChildren_cons_of d939_ok d853_l2_ok
private def d940 : DesubTree := (DG 0 0)
private theorem d940_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 2).setS 1 0) d940 = true := rfl
private def d853_l0 : List DesubTree := d940 :: d853_l1
private theorem d853_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 2) 1 T 0 d853_l0 = true := checkDesubChildren_cons_of d940_ok d853_l1_ok
private def d853 : DesubTree := BS 1 d853_l0
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 2) d853 = true := checkDesubTree_branchS_of rfl d853_l0_ok
private def d576_l2 : List DesubTree := d853 :: d576_l3
private theorem d576_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 2 d576_l2 = true := checkDesubChildren_cons_of d853_ok d576_l3_ok
private def d941_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d941_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 1) 1 T 6 d941_tl = true := rfl
private def d942_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d942_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 5) 3 F 2 d942_tl = true := rfl
private def d943_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d943_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) 2 T 6 d943_tl = true := rfl
private def d944_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d944_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5) 1 F 2 d944_tl = true := rfl
private def d945_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d945_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1) 0 T 4 d945_tl = true := rfl
private def d946 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d946_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1).setS 0 3) d946 = true := rfl
private def d945_l3 : List DesubTree := d946 :: d945_tl
private theorem d945_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1) 0 T 3 d945_l3 = true := checkDesubChildren_cons_of d946_ok d945_tl_ok
private def d947 : DesubTree := (DG 0 1)
private theorem d947_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1).setS 0 2) d947 = true := rfl
private def d945_l2 : List DesubTree := d947 :: d945_l3
private theorem d945_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1) 0 T 2 d945_l2 = true := checkDesubChildren_cons_of d947_ok d945_l3_ok
private def d948 : DesubTree := (DG 0 1)
private theorem d948_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1).setS 0 1) d948 = true := rfl
private def d945_l1 : List DesubTree := d948 :: d945_l2
private theorem d945_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1) 0 T 1 d945_l1 = true := checkDesubChildren_cons_of d948_ok d945_l2_ok
private def d949 : DesubTree := (DG 0 1)
private theorem d949_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1).setS 0 0) d949 = true := rfl
private def d945_l0 : List DesubTree := d949 :: d945_l1
private theorem d945_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1) 0 T 0 d945_l0 = true := checkDesubChildren_cons_of d949_ok d945_l1_ok
private def d945 : DesubTree := BS 0 d945_l0
private theorem d945_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 1) d945 = true := checkDesubTree_branchS_of rfl d945_l0_ok
private def d944_l1 : List DesubTree := d945 :: d944_tl
private theorem d944_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5) 1 F 1 d944_l1 = true := checkDesubChildren_cons_of d945_ok d944_tl_ok
private def d950 : DesubTree := (DG 4 0)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5).setP 1 0) d950 = true := rfl
private def d944_l0 : List DesubTree := d950 :: d944_l1
private theorem d944_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5) 1 F 0 d944_l0 = true := checkDesubChildren_cons_of d950_ok d944_l1_ok
private def d944 : DesubTree := BP 1 d944_l0
private theorem d944_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 5) d944 = true := checkDesubTree_branchP_of rfl d944_l0_ok
private def d943_l5 : List DesubTree := d944 :: d943_tl
private theorem d943_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) 2 T 5 d943_l5 = true := checkDesubChildren_cons_of d944_ok d943_tl_ok
private def d951 : DesubTree := (DG 1 0)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 4) d951 = true := rfl
private def d943_l4 : List DesubTree := d951 :: d943_l5
private theorem d943_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) 2 T 4 d943_l4 = true := checkDesubChildren_cons_of d951_ok d943_l5_ok
private def d952_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d952_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3) 1 F 2 d952_tl = true := rfl
private def d953_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d953_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1) 0 T 4 d953_tl = true := rfl
private def d954 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d954_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1).setS 0 3) d954 = true := rfl
private def d953_l3 : List DesubTree := d954 :: d953_tl
private theorem d953_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1) 0 T 3 d953_l3 = true := checkDesubChildren_cons_of d954_ok d953_tl_ok
private def d955 : DesubTree := (DG 0 1)
private theorem d955_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1).setS 0 2) d955 = true := rfl
private def d953_l2 : List DesubTree := d955 :: d953_l3
private theorem d953_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1) 0 T 2 d953_l2 = true := checkDesubChildren_cons_of d955_ok d953_l3_ok
private def d956 : DesubTree := (DG 0 1)
private theorem d956_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1).setS 0 1) d956 = true := rfl
private def d953_l1 : List DesubTree := d956 :: d953_l2
private theorem d953_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1) 0 T 1 d953_l1 = true := checkDesubChildren_cons_of d956_ok d953_l2_ok
private def d957 : DesubTree := (DG 0 1)
private theorem d957_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1).setS 0 0) d957 = true := rfl
private def d953_l0 : List DesubTree := d957 :: d953_l1
private theorem d953_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1) 0 T 0 d953_l0 = true := checkDesubChildren_cons_of d957_ok d953_l1_ok
private def d953 : DesubTree := BS 0 d953_l0
private theorem d953_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 1) d953 = true := checkDesubTree_branchS_of rfl d953_l0_ok
private def d952_l1 : List DesubTree := d953 :: d952_tl
private theorem d952_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3) 1 F 1 d952_l1 = true := checkDesubChildren_cons_of d953_ok d952_tl_ok
private def d958 : DesubTree := (DG 4 0)
private theorem d958_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3).setP 1 0) d958 = true := rfl
private def d952_l0 : List DesubTree := d958 :: d952_l1
private theorem d952_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3) 1 F 0 d952_l0 = true := checkDesubChildren_cons_of d958_ok d952_l1_ok
private def d952 : DesubTree := BP 1 d952_l0
private theorem d952_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 3) d952 = true := checkDesubTree_branchP_of rfl d952_l0_ok
private def d943_l3 : List DesubTree := d952 :: d943_l4
private theorem d943_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) 2 T 3 d943_l3 = true := checkDesubChildren_cons_of d952_ok d943_l4_ok
private def d959 : DesubTree := (DG 1 0)
private theorem d959_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 2) d959 = true := rfl
private def d943_l2 : List DesubTree := d959 :: d943_l3
private theorem d943_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) 2 T 2 d943_l2 = true := checkDesubChildren_cons_of d959_ok d943_l3_ok
private def d960 : DesubTree := (DG 1 0)
private theorem d960_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 1) d960 = true := rfl
private def d943_l1 : List DesubTree := d960 :: d943_l2
private theorem d943_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) 2 T 1 d943_l1 = true := checkDesubChildren_cons_of d960_ok d943_l2_ok
private def d961 : DesubTree := (DG 1 0)
private theorem d961_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 5).setP 3 1).setS 2 0) d961 = true := rfl
private def d943_l0 : List DesubTree := d961 :: d943_l1
private theorem d943_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) 2 T 0 d943_l0 = true := checkDesubChildren_cons_of d961_ok d943_l1_ok
private def d943 : DesubTree := BS 2 d943_l0
private theorem d943_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 1) d943 = true := checkDesubTree_branchS_of rfl d943_l0_ok
private def d942_l1 : List DesubTree := d943 :: d942_tl
private theorem d942_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 5) 3 F 1 d942_l1 = true := checkDesubChildren_cons_of d943_ok d942_tl_ok
private def d962 : DesubTree := (DG 5 1)
private theorem d962_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 5).setP 3 0) d962 = true := rfl
private def d942_l0 : List DesubTree := d962 :: d942_l1
private theorem d942_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 5) 3 F 0 d942_l0 = true := checkDesubChildren_cons_of d962_ok d942_l1_ok
private def d942 : DesubTree := BP 3 d942_l0
private theorem d942_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 5) d942 = true := checkDesubTree_branchP_of rfl d942_l0_ok
private def d941_l5 : List DesubTree := d942 :: d941_tl
private theorem d941_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 1) 1 T 5 d941_l5 = true := checkDesubChildren_cons_of d942_ok d941_tl_ok
private def d963 : DesubTree := (DG 0 0)
private theorem d963_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 4) d963 = true := rfl
private def d941_l4 : List DesubTree := d963 :: d941_l5
private theorem d941_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 1) 1 T 4 d941_l4 = true := checkDesubChildren_cons_of d963_ok d941_l5_ok
private def d964_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d964_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 3) 3 F 2 d964_tl = true := rfl
private def d965_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d965_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) 2 T 6 d965_tl = true := rfl
private def d966_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d966_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5) 1 F 2 d966_tl = true := rfl
private def d967_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d967_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1) 0 T 4 d967_tl = true := rfl
private def d968 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d968_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1).setS 0 3) d968 = true := rfl
private def d967_l3 : List DesubTree := d968 :: d967_tl
private theorem d967_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1) 0 T 3 d967_l3 = true := checkDesubChildren_cons_of d968_ok d967_tl_ok
private def d969 : DesubTree := (DG 0 1)
private theorem d969_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1).setS 0 2) d969 = true := rfl
private def d967_l2 : List DesubTree := d969 :: d967_l3
private theorem d967_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1) 0 T 2 d967_l2 = true := checkDesubChildren_cons_of d969_ok d967_l3_ok
private def d970 : DesubTree := (DG 0 1)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1).setS 0 1) d970 = true := rfl
private def d967_l1 : List DesubTree := d970 :: d967_l2
private theorem d967_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1) 0 T 1 d967_l1 = true := checkDesubChildren_cons_of d970_ok d967_l2_ok
private def d971 : DesubTree := (DG 0 1)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1).setS 0 0) d971 = true := rfl
private def d967_l0 : List DesubTree := d971 :: d967_l1
private theorem d967_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1) 0 T 0 d967_l0 = true := checkDesubChildren_cons_of d971_ok d967_l1_ok
private def d967 : DesubTree := BS 0 d967_l0
private theorem d967_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 1) d967 = true := checkDesubTree_branchS_of rfl d967_l0_ok
private def d966_l1 : List DesubTree := d967 :: d966_tl
private theorem d966_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5) 1 F 1 d966_l1 = true := checkDesubChildren_cons_of d967_ok d966_tl_ok
private def d972 : DesubTree := (DG 4 0)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5).setP 1 0) d972 = true := rfl
private def d966_l0 : List DesubTree := d972 :: d966_l1
private theorem d966_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5) 1 F 0 d966_l0 = true := checkDesubChildren_cons_of d972_ok d966_l1_ok
private def d966 : DesubTree := BP 1 d966_l0
private theorem d966_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 5) d966 = true := checkDesubTree_branchP_of rfl d966_l0_ok
private def d965_l5 : List DesubTree := d966 :: d965_tl
private theorem d965_l5_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) 2 T 5 d965_l5 = true := checkDesubChildren_cons_of d966_ok d965_tl_ok
private def d973 : DesubTree := (DG 1 0)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 4) d973 = true := rfl
private def d965_l4 : List DesubTree := d973 :: d965_l5
private theorem d965_l4_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) 2 T 4 d965_l4 = true := checkDesubChildren_cons_of d973_ok d965_l5_ok
private def d974_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d974_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3) 1 F 2 d974_tl = true := rfl
private def d975_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d975_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1) 0 T 4 d975_tl = true := rfl
private def d976 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d976_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1).setS 0 3) d976 = true := rfl
private def d975_l3 : List DesubTree := d976 :: d975_tl
private theorem d975_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1) 0 T 3 d975_l3 = true := checkDesubChildren_cons_of d976_ok d975_tl_ok
private def d977 : DesubTree := (DG 0 1)
private theorem d977_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1).setS 0 2) d977 = true := rfl
private def d975_l2 : List DesubTree := d977 :: d975_l3
private theorem d975_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1) 0 T 2 d975_l2 = true := checkDesubChildren_cons_of d977_ok d975_l3_ok
private def d978 : DesubTree := (DG 0 1)
private theorem d978_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1).setS 0 1) d978 = true := rfl
private def d975_l1 : List DesubTree := d978 :: d975_l2
private theorem d975_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1) 0 T 1 d975_l1 = true := checkDesubChildren_cons_of d978_ok d975_l2_ok
private def d979 : DesubTree := (DG 0 1)
private theorem d979_ok : checkDesubTree certSigmaS10Tbl st_573 ((((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1).setS 0 0) d979 = true := rfl
private def d975_l0 : List DesubTree := d979 :: d975_l1
private theorem d975_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1) 0 T 0 d975_l0 = true := checkDesubChildren_cons_of d979_ok d975_l1_ok
private def d975 : DesubTree := BS 0 d975_l0
private theorem d975_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 1) d975 = true := checkDesubTree_branchS_of rfl d975_l0_ok
private def d974_l1 : List DesubTree := d975 :: d974_tl
private theorem d974_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3) 1 F 1 d974_l1 = true := checkDesubChildren_cons_of d975_ok d974_tl_ok
private def d980 : DesubTree := (DG 4 0)
private theorem d980_ok : checkDesubTree certSigmaS10Tbl st_573 (((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3).setP 1 0) d980 = true := rfl
private def d974_l0 : List DesubTree := d980 :: d974_l1
private theorem d974_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3) 1 F 0 d974_l0 = true := checkDesubChildren_cons_of d980_ok d974_l1_ok
private def d974 : DesubTree := BP 1 d974_l0
private theorem d974_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 3) d974 = true := checkDesubTree_branchP_of rfl d974_l0_ok
private def d965_l3 : List DesubTree := d974 :: d965_l4
private theorem d965_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) 2 T 3 d965_l3 = true := checkDesubChildren_cons_of d974_ok d965_l4_ok
private def d981 : DesubTree := (DG 1 0)
private theorem d981_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 2) d981 = true := rfl
private def d965_l2 : List DesubTree := d981 :: d965_l3
private theorem d965_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) 2 T 2 d965_l2 = true := checkDesubChildren_cons_of d981_ok d965_l3_ok
private def d982 : DesubTree := (DG 1 0)
private theorem d982_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 1) d982 = true := rfl
private def d965_l1 : List DesubTree := d982 :: d965_l2
private theorem d965_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) 2 T 1 d965_l1 = true := checkDesubChildren_cons_of d982_ok d965_l2_ok
private def d983 : DesubTree := (DG 1 0)
private theorem d983_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 1).setS 1 3).setP 3 1).setS 2 0) d983 = true := rfl
private def d965_l0 : List DesubTree := d983 :: d965_l1
private theorem d965_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) 2 T 0 d965_l0 = true := checkDesubChildren_cons_of d983_ok d965_l1_ok
private def d965 : DesubTree := BS 2 d965_l0
private theorem d965_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 1) d965 = true := checkDesubTree_branchS_of rfl d965_l0_ok
private def d964_l1 : List DesubTree := d965 :: d964_tl
private theorem d964_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 3) 3 F 1 d964_l1 = true := checkDesubChildren_cons_of d965_ok d964_tl_ok
private def d984 : DesubTree := (DG 5 1)
private theorem d984_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 1).setS 1 3).setP 3 0) d984 = true := rfl
private def d964_l0 : List DesubTree := d984 :: d964_l1
private theorem d964_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 3) 3 F 0 d964_l0 = true := checkDesubChildren_cons_of d984_ok d964_l1_ok
private def d964 : DesubTree := BP 3 d964_l0
private theorem d964_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 3) d964 = true := checkDesubTree_branchP_of rfl d964_l0_ok
private def d941_l3 : List DesubTree := d964 :: d941_l4
private theorem d941_l3_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 1) 1 T 3 d941_l3 = true := checkDesubChildren_cons_of d964_ok d941_l4_ok
private def d985 : DesubTree := (DG 0 0)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 2) d985 = true := rfl
private def d941_l2 : List DesubTree := d985 :: d941_l3
private theorem d941_l2_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 1) 1 T 2 d941_l2 = true := checkDesubChildren_cons_of d985_ok d941_l3_ok
private def d986 : DesubTree := (DG 0 0)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 1) d986 = true := rfl
private def d941_l1 : List DesubTree := d986 :: d941_l2
private theorem d941_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 1) 1 T 1 d941_l1 = true := checkDesubChildren_cons_of d986_ok d941_l2_ok
private def d987 : DesubTree := (DG 0 0)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 1).setS 1 0) d987 = true := rfl
private def d941_l0 : List DesubTree := d987 :: d941_l1
private theorem d941_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 1) 1 T 0 d941_l0 = true := checkDesubChildren_cons_of d987_ok d941_l1_ok
private def d941 : DesubTree := BS 1 d941_l0
private theorem d941_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 1) d941 = true := checkDesubTree_branchS_of rfl d941_l0_ok
private def d576_l1 : List DesubTree := d941 :: d576_l2
private theorem d576_l1_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 1 d576_l1 = true := checkDesubChildren_cons_of d941_ok d576_l2_ok
private def d988_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d988_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 0) 1 T 1 d988_tl = true := rfl
private def d989_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d989_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 0).setS 1 0) 3 F 1 d989_tl = true := rfl
private def d990_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d990_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 0).setS 1 0).setP 3 0) 2 T 1 d990_tl = true := rfl
private def d991_tl : List DesubTree := [(BS 0 [(BP 2 [(BS 3 [(DN (SW 0 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d991_tl_ok : checkDesubChildren certSigmaS10Tbl st_573 ((((A0.setP 0 0).setS 1 0).setP 3 0).setS 2 0) 1 F 0 d991_tl = true := rfl
private def d991 : DesubTree := BP 1 d991_tl
private theorem d991_ok : checkDesubTree certSigmaS10Tbl st_573 ((((A0.setP 0 0).setS 1 0).setP 3 0).setS 2 0) d991 = true := checkDesubTree_branchP_of rfl d991_tl_ok
private def d990_l0 : List DesubTree := d991 :: d990_tl
private theorem d990_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (((A0.setP 0 0).setS 1 0).setP 3 0) 2 T 0 d990_l0 = true := checkDesubChildren_cons_of d991_ok d990_tl_ok
private def d990 : DesubTree := BS 2 d990_l0
private theorem d990_ok : checkDesubTree certSigmaS10Tbl st_573 (((A0.setP 0 0).setS 1 0).setP 3 0) d990 = true := checkDesubTree_branchS_of rfl d990_l0_ok
private def d989_l0 : List DesubTree := d990 :: d989_tl
private theorem d989_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 ((A0.setP 0 0).setS 1 0) 3 F 0 d989_l0 = true := checkDesubChildren_cons_of d990_ok d989_tl_ok
private def d989 : DesubTree := BP 3 d989_l0
private theorem d989_ok : checkDesubTree certSigmaS10Tbl st_573 ((A0.setP 0 0).setS 1 0) d989 = true := checkDesubTree_branchP_of rfl d989_l0_ok
private def d988_l0 : List DesubTree := d989 :: d988_tl
private theorem d988_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 (A0.setP 0 0) 1 T 0 d988_l0 = true := checkDesubChildren_cons_of d989_ok d988_tl_ok
private def d988 : DesubTree := BS 1 d988_l0
private theorem d988_ok : checkDesubTree certSigmaS10Tbl st_573 (A0.setP 0 0) d988 = true := checkDesubTree_branchS_of rfl d988_l0_ok
private def d576_l0 : List DesubTree := d988 :: d576_l1
private theorem d576_l0_ok : checkDesubChildren certSigmaS10Tbl st_573 A0 0 F 0 d576_l0 = true := checkDesubChildren_cons_of d988_ok d576_l1_ok
private def d576 : DesubTree := BP 0 d576_l0
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_573 A0 d576 = true := checkDesubTree_branchP_of rfl d576_l0_ok
private theorem st_573_ok : ∃ st mv, certSigmaS10Tbl.get 573 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_573) (mv := MD d576) rfl (checkSigmaMove_desub_of rfl d576_ok)

private def st_574 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T]),(SF [1,1] [[F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T]] [] [])] 7)
private def d992_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d992_tl_ok : checkDesubChildren certSigmaS10Tbl st_574 A0 0 T 2 d992_tl = true := rfl
private def d993_tl : List DesubTree := [(DG 3 1),(DG 3 1)]
private theorem d993_tl_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 7 d993_tl = true := rfl
private def d994_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d994_tl_ok : checkDesubChildren certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 6) 1 T 0 d994_tl = true := rfl
private def d994 : DesubTree := BS 1 d994_tl
private theorem d994_ok : checkDesubTree certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 6) d994 = true := checkDesubTree_branchS_of rfl d994_tl_ok
private def d993_l6 : List DesubTree := d994 :: d993_tl
private theorem d993_l6_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 6 d993_l6 = true := checkDesubChildren_cons_of d994_ok d993_tl_ok
private def d995 : DesubTree := (DG 3 1)
private theorem d995_ok : checkDesubTree certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 5) d995 = true := rfl
private def d993_l5 : List DesubTree := d995 :: d993_l6
private theorem d993_l5_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 5 d993_l5 = true := checkDesubChildren_cons_of d995_ok d993_l6_ok
private def d996 : DesubTree := (DG 3 1)
private theorem d996_ok : checkDesubTree certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 4) d996 = true := rfl
private def d993_l4 : List DesubTree := d996 :: d993_l5
private theorem d993_l4_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 4 d993_l4 = true := checkDesubChildren_cons_of d996_ok d993_l5_ok
private def d997 : DesubTree := (DG 3 1)
private theorem d997_ok : checkDesubTree certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 3) d997 = true := rfl
private def d993_l3 : List DesubTree := d997 :: d993_l4
private theorem d993_l3_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 3 d993_l3 = true := checkDesubChildren_cons_of d997_ok d993_l4_ok
private def d998 : DesubTree := (DG 3 1)
private theorem d998_ok : checkDesubTree certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 2) d998 = true := rfl
private def d993_l2 : List DesubTree := d998 :: d993_l3
private theorem d993_l2_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 2 d993_l2 = true := checkDesubChildren_cons_of d998_ok d993_l3_ok
private def d999 : DesubTree := (DG 3 1)
private theorem d999_ok : checkDesubTree certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 1) d999 = true := rfl
private def d993_l1 : List DesubTree := d999 :: d993_l2
private theorem d993_l1_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 1 d993_l1 = true := checkDesubChildren_cons_of d999_ok d993_l2_ok
private def d1000 : DesubTree := (DG 3 1)
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl st_574 ((A0.setS 0 1).setP 2 0) d1000 = true := rfl
private def d993_l0 : List DesubTree := d1000 :: d993_l1
private theorem d993_l0_ok : checkDesubChildren certSigmaS10Tbl st_574 (A0.setS 0 1) 2 F 0 d993_l0 = true := checkDesubChildren_cons_of d1000_ok d993_l1_ok
private def d993 : DesubTree := BP 2 d993_l0
private theorem d993_ok : checkDesubTree certSigmaS10Tbl st_574 (A0.setS 0 1) d993 = true := checkDesubTree_branchP_of rfl d993_l0_ok
private def d992_l1 : List DesubTree := d993 :: d992_tl
private theorem d992_l1_ok : checkDesubChildren certSigmaS10Tbl st_574 A0 0 T 1 d992_l1 = true := checkDesubChildren_cons_of d993_ok d992_tl_ok
private def d1001 : DesubTree := (DL 0)
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl st_574 (A0.setS 0 0) d1001 = true := rfl
private def d992_l0 : List DesubTree := d1001 :: d992_l1
private theorem d992_l0_ok : checkDesubChildren certSigmaS10Tbl st_574 A0 0 T 0 d992_l0 = true := checkDesubChildren_cons_of d1001_ok d992_l1_ok
private def d992 : DesubTree := BS 0 d992_l0
private theorem d992_ok : checkDesubTree certSigmaS10Tbl st_574 A0 d992 = true := checkDesubTree_branchS_of rfl d992_l0_ok
private theorem st_574_ok : ∃ st mv, certSigmaS10Tbl.get 574 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_574) (mv := MD d992) rfl (checkSigmaMove_desub_of rfl d992_ok)

private def st_575 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T]] [] [])] 7)
private def d1002_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1002_tl_ok : checkDesubChildren certSigmaS10Tbl st_575 A0 0 T 1 d1002_tl = true := rfl
private def d1003_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1003_tl_ok : checkDesubChildren certSigmaS10Tbl st_575 (A0.setS 0 0) 2 F 1 d1003_tl = true := rfl
private def d1004_tl : List DesubTree := [(BP 0 [(BS 2 [(BP 1 [(DN (SW 681 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1004_tl_ok : checkDesubChildren certSigmaS10Tbl st_575 ((A0.setS 0 0).setP 2 0) 1 T 0 d1004_tl = true := rfl
private def d1004 : DesubTree := BS 1 d1004_tl
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl st_575 ((A0.setS 0 0).setP 2 0) d1004 = true := checkDesubTree_branchS_of rfl d1004_tl_ok
private def d1003_l0 : List DesubTree := d1004 :: d1003_tl
private theorem d1003_l0_ok : checkDesubChildren certSigmaS10Tbl st_575 (A0.setS 0 0) 2 F 0 d1003_l0 = true := checkDesubChildren_cons_of d1004_ok d1003_tl_ok
private def d1003 : DesubTree := BP 2 d1003_l0
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl st_575 (A0.setS 0 0) d1003 = true := checkDesubTree_branchP_of rfl d1003_l0_ok
private def d1002_l0 : List DesubTree := d1003 :: d1002_tl
private theorem d1002_l0_ok : checkDesubChildren certSigmaS10Tbl st_575 A0 0 T 0 d1002_l0 = true := checkDesubChildren_cons_of d1003_ok d1002_tl_ok
private def d1002 : DesubTree := BS 0 d1002_l0
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl st_575 A0 d1002 = true := checkDesubTree_branchS_of rfl d1002_l0_ok
private theorem st_575_ok : ∃ st mv, certSigmaS10Tbl.get 575 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_575) (mv := MD d1002) rfl (checkSigmaMove_desub_of rfl d1002_ok)

private def st_576 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d1005_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 682 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1005_tl_ok : checkDesubChildren certSigmaS10Tbl st_576 A0 0 T 0 d1005_tl = true := rfl
private def d1005 : DesubTree := BS 0 d1005_tl
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl st_576 A0 d1005 = true := checkDesubTree_branchS_of rfl d1005_tl_ok
private theorem st_576_ok : ∃ st mv, certSigmaS10Tbl.get 576 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_576) (mv := MD d1005) rfl (checkSigmaMove_desub_of rfl d1005_ok)

private def st_577 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [])] 7)
private def d1006_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1006_tl_ok : checkDesubChildren certSigmaS10Tbl st_577 A0 0 T 1 d1006_tl = true := rfl
private def d1007_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1007_tl_ok : checkDesubChildren certSigmaS10Tbl st_577 (A0.setS 0 0) 2 F 1 d1007_tl = true := rfl
private def d1008_tl : List DesubTree := [(BP 0 [(BS 2 [(BP 1 [(DN (SW 683 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1008_tl_ok : checkDesubChildren certSigmaS10Tbl st_577 ((A0.setS 0 0).setP 2 0) 1 T 0 d1008_tl = true := rfl
private def d1008 : DesubTree := BS 1 d1008_tl
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl st_577 ((A0.setS 0 0).setP 2 0) d1008 = true := checkDesubTree_branchS_of rfl d1008_tl_ok
private def d1007_l0 : List DesubTree := d1008 :: d1007_tl
private theorem d1007_l0_ok : checkDesubChildren certSigmaS10Tbl st_577 (A0.setS 0 0) 2 F 0 d1007_l0 = true := checkDesubChildren_cons_of d1008_ok d1007_tl_ok
private def d1007 : DesubTree := BP 2 d1007_l0
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl st_577 (A0.setS 0 0) d1007 = true := checkDesubTree_branchP_of rfl d1007_l0_ok
private def d1006_l0 : List DesubTree := d1007 :: d1006_tl
private theorem d1006_l0_ok : checkDesubChildren certSigmaS10Tbl st_577 A0 0 T 0 d1006_l0 = true := checkDesubChildren_cons_of d1007_ok d1006_tl_ok
private def d1006 : DesubTree := BS 0 d1006_l0
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl st_577 A0 d1006 = true := checkDesubTree_branchS_of rfl d1006_l0_ok
private theorem st_577_ok : ∃ st mv, certSigmaS10Tbl.get 577 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_577) (mv := MD d1006) rfl (checkSigmaMove_desub_of rfl d1006_ok)

private def st_578 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d1009_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 684 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1009_tl_ok : checkDesubChildren certSigmaS10Tbl st_578 A0 0 T 0 d1009_tl = true := rfl
private def d1009 : DesubTree := BS 0 d1009_tl
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl st_578 A0 d1009 = true := checkDesubTree_branchS_of rfl d1009_tl_ok
private theorem st_578_ok : ∃ st mv, certSigmaS10Tbl.get 578 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_578) (mv := MD d1009) rfl (checkSigmaMove_desub_of rfl d1009_ok)

private def st_579 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T]] [] [])] 7)
private def d1010_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1010_tl_ok : checkDesubChildren certSigmaS10Tbl st_579 A0 0 T 1 d1010_tl = true := rfl
private def d1011_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1011_tl_ok : checkDesubChildren certSigmaS10Tbl st_579 (A0.setS 0 0) 2 F 1 d1011_tl = true := rfl
private def d1012_tl : List DesubTree := [(BP 0 [(BS 2 [(BP 1 [(DN (SW 685 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1012_tl_ok : checkDesubChildren certSigmaS10Tbl st_579 ((A0.setS 0 0).setP 2 0) 1 T 0 d1012_tl = true := rfl
private def d1012 : DesubTree := BS 1 d1012_tl
private theorem d1012_ok : checkDesubTree certSigmaS10Tbl st_579 ((A0.setS 0 0).setP 2 0) d1012 = true := checkDesubTree_branchS_of rfl d1012_tl_ok
private def d1011_l0 : List DesubTree := d1012 :: d1011_tl
private theorem d1011_l0_ok : checkDesubChildren certSigmaS10Tbl st_579 (A0.setS 0 0) 2 F 0 d1011_l0 = true := checkDesubChildren_cons_of d1012_ok d1011_tl_ok
private def d1011 : DesubTree := BP 2 d1011_l0
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl st_579 (A0.setS 0 0) d1011 = true := checkDesubTree_branchP_of rfl d1011_l0_ok
private def d1010_l0 : List DesubTree := d1011 :: d1010_tl
private theorem d1010_l0_ok : checkDesubChildren certSigmaS10Tbl st_579 A0 0 T 0 d1010_l0 = true := checkDesubChildren_cons_of d1011_ok d1010_tl_ok
private def d1010 : DesubTree := BS 0 d1010_l0
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl st_579 A0 d1010 = true := checkDesubTree_branchS_of rfl d1010_l0_ok
private theorem st_579_ok : ∃ st mv, certSigmaS10Tbl.get 579 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_579) (mv := MD d1010) rfl (checkSigmaMove_desub_of rfl d1010_ok)

private def st_580 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [1,1] [[F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F]] [] [])] 7)
private def d1013_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1013_tl_ok : checkDesubChildren certSigmaS10Tbl st_580 A0 0 T 3 d1013_tl = true := rfl
private def d1014_tl : List DesubTree := [(DG 3 1)]
private theorem d1014_tl_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 8 d1014_tl = true := rfl
private def d1015_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1015_tl_ok : checkDesubChildren certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 7) 1 T 0 d1015_tl = true := rfl
private def d1015 : DesubTree := BS 1 d1015_tl
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 7) d1015 = true := checkDesubTree_branchS_of rfl d1015_tl_ok
private def d1014_l7 : List DesubTree := d1015 :: d1014_tl
private theorem d1014_l7_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 7 d1014_l7 = true := checkDesubChildren_cons_of d1015_ok d1014_tl_ok
private def d1016 : DesubTree := (DG 3 1)
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 6) d1016 = true := rfl
private def d1014_l6 : List DesubTree := d1016 :: d1014_l7
private theorem d1014_l6_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 6 d1014_l6 = true := checkDesubChildren_cons_of d1016_ok d1014_l7_ok
private def d1017 : DesubTree := (DG 3 1)
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 5) d1017 = true := rfl
private def d1014_l5 : List DesubTree := d1017 :: d1014_l6
private theorem d1014_l5_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 5 d1014_l5 = true := checkDesubChildren_cons_of d1017_ok d1014_l6_ok
private def d1018 : DesubTree := (DG 3 1)
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 4) d1018 = true := rfl
private def d1014_l4 : List DesubTree := d1018 :: d1014_l5
private theorem d1014_l4_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 4 d1014_l4 = true := checkDesubChildren_cons_of d1018_ok d1014_l5_ok
private def d1019 : DesubTree := (DG 3 1)
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 3) d1019 = true := rfl
private def d1014_l3 : List DesubTree := d1019 :: d1014_l4
private theorem d1014_l3_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 3 d1014_l3 = true := checkDesubChildren_cons_of d1019_ok d1014_l4_ok
private def d1020 : DesubTree := (DG 3 1)
private theorem d1020_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 2) d1020 = true := rfl
private def d1014_l2 : List DesubTree := d1020 :: d1014_l3
private theorem d1014_l2_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 2 d1014_l2 = true := checkDesubChildren_cons_of d1020_ok d1014_l3_ok
private def d1021 : DesubTree := (DG 3 1)
private theorem d1021_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 1) d1021 = true := rfl
private def d1014_l1 : List DesubTree := d1021 :: d1014_l2
private theorem d1014_l1_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 1 d1014_l1 = true := checkDesubChildren_cons_of d1021_ok d1014_l2_ok
private def d1022 : DesubTree := (DG 3 1)
private theorem d1022_ok : checkDesubTree certSigmaS10Tbl st_580 ((A0.setS 0 2).setP 2 0) d1022 = true := rfl
private def d1014_l0 : List DesubTree := d1022 :: d1014_l1
private theorem d1014_l0_ok : checkDesubChildren certSigmaS10Tbl st_580 (A0.setS 0 2) 2 F 0 d1014_l0 = true := checkDesubChildren_cons_of d1022_ok d1014_l1_ok
private def d1014 : DesubTree := BP 2 d1014_l0
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl st_580 (A0.setS 0 2) d1014 = true := checkDesubTree_branchP_of rfl d1014_l0_ok
private def d1013_l2 : List DesubTree := d1014 :: d1013_tl
private theorem d1013_l2_ok : checkDesubChildren certSigmaS10Tbl st_580 A0 0 T 2 d1013_l2 = true := checkDesubChildren_cons_of d1014_ok d1013_tl_ok
private def d1023 : DesubTree := (DL 0)
private theorem d1023_ok : checkDesubTree certSigmaS10Tbl st_580 (A0.setS 0 1) d1023 = true := rfl
private def d1013_l1 : List DesubTree := d1023 :: d1013_l2
private theorem d1013_l1_ok : checkDesubChildren certSigmaS10Tbl st_580 A0 0 T 1 d1013_l1 = true := checkDesubChildren_cons_of d1023_ok d1013_l2_ok
private def d1024 : DesubTree := (DL 0)
private theorem d1024_ok : checkDesubTree certSigmaS10Tbl st_580 (A0.setS 0 0) d1024 = true := rfl
private def d1013_l0 : List DesubTree := d1024 :: d1013_l1
private theorem d1013_l0_ok : checkDesubChildren certSigmaS10Tbl st_580 A0 0 T 0 d1013_l0 = true := checkDesubChildren_cons_of d1024_ok d1013_l1_ok
private def d1013 : DesubTree := BS 0 d1013_l0
private theorem d1013_ok : checkDesubTree certSigmaS10Tbl st_580 A0 d1013 = true := checkDesubTree_branchS_of rfl d1013_l0_ok
private theorem st_580_ok : ∃ st mv, certSigmaS10Tbl.get 580 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_580) (mv := MD d1013) rfl (checkSigmaMove_desub_of rfl d1013_ok)

private def st_581 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F]] [] [])] 7)
private def d1025_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1025_tl_ok : checkDesubChildren certSigmaS10Tbl st_581 A0 0 F 2 d1025_tl = true := rfl
private def d1026_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1026_tl_ok : checkDesubChildren certSigmaS10Tbl st_581 (A0.setP 0 1) 2 T 6 d1026_tl = true := rfl
private def d1027_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1027_tl_ok : checkDesubChildren certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 5) 1 F 2 d1027_tl = true := rfl
private def d1028_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1028_tl_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 4 d1028_tl = true := rfl
private def d1029 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1029_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 3) d1029 = true := rfl
private def d1028_l3 : List DesubTree := d1029 :: d1028_tl
private theorem d1028_l3_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 3 d1028_l3 = true := checkDesubChildren_cons_of d1029_ok d1028_tl_ok
private def d1030 : DesubTree := (DL 0)
private theorem d1030_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 2) d1030 = true := rfl
private def d1028_l2 : List DesubTree := d1030 :: d1028_l3
private theorem d1028_l2_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 2 d1028_l2 = true := checkDesubChildren_cons_of d1030_ok d1028_l3_ok
private def d1031 : DesubTree := (DL 0)
private theorem d1031_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 1) d1031 = true := rfl
private def d1028_l1 : List DesubTree := d1031 :: d1028_l2
private theorem d1028_l1_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 1 d1028_l1 = true := checkDesubChildren_cons_of d1031_ok d1028_l2_ok
private def d1032 : DesubTree := (DL 0)
private theorem d1032_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 0) d1032 = true := rfl
private def d1028_l0 : List DesubTree := d1032 :: d1028_l1
private theorem d1028_l0_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 0 d1028_l0 = true := checkDesubChildren_cons_of d1032_ok d1028_l1_ok
private def d1028 : DesubTree := BS 0 d1028_l0
private theorem d1028_ok : checkDesubTree certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 5).setP 1 1) d1028 = true := checkDesubTree_branchS_of rfl d1028_l0_ok
private def d1027_l1 : List DesubTree := d1028 :: d1027_tl
private theorem d1027_l1_ok : checkDesubChildren certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 5) 1 F 1 d1027_l1 = true := checkDesubChildren_cons_of d1028_ok d1027_tl_ok
private def d1033 : DesubTree := (DR 4)
private theorem d1033_ok : checkDesubTree certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 5).setP 1 0) d1033 = true := rfl
private def d1027_l0 : List DesubTree := d1033 :: d1027_l1
private theorem d1027_l0_ok : checkDesubChildren certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 5) 1 F 0 d1027_l0 = true := checkDesubChildren_cons_of d1033_ok d1027_l1_ok
private def d1027 : DesubTree := BP 1 d1027_l0
private theorem d1027_ok : checkDesubTree certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 5) d1027 = true := checkDesubTree_branchP_of rfl d1027_l0_ok
private def d1026_l5 : List DesubTree := d1027 :: d1026_tl
private theorem d1026_l5_ok : checkDesubChildren certSigmaS10Tbl st_581 (A0.setP 0 1) 2 T 5 d1026_l5 = true := checkDesubChildren_cons_of d1027_ok d1026_tl_ok
private def d1034 : DesubTree := (DG 3 0)
private theorem d1034_ok : checkDesubTree certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 4) d1034 = true := rfl
private def d1026_l4 : List DesubTree := d1034 :: d1026_l5
private theorem d1026_l4_ok : checkDesubChildren certSigmaS10Tbl st_581 (A0.setP 0 1) 2 T 4 d1026_l4 = true := checkDesubChildren_cons_of d1034_ok d1026_l5_ok
private def d1035_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1035_tl_ok : checkDesubChildren certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 3) 1 F 2 d1035_tl = true := rfl
private def d1036_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1036_tl_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 4 d1036_tl = true := rfl
private def d1037 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1037_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 3) d1037 = true := rfl
private def d1036_l3 : List DesubTree := d1037 :: d1036_tl
private theorem d1036_l3_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 3 d1036_l3 = true := checkDesubChildren_cons_of d1037_ok d1036_tl_ok
private def d1038 : DesubTree := (DL 0)
private theorem d1038_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 2) d1038 = true := rfl
private def d1036_l2 : List DesubTree := d1038 :: d1036_l3
private theorem d1036_l2_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 2 d1036_l2 = true := checkDesubChildren_cons_of d1038_ok d1036_l3_ok
private def d1039 : DesubTree := (DL 0)
private theorem d1039_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 1) d1039 = true := rfl
private def d1036_l1 : List DesubTree := d1039 :: d1036_l2
private theorem d1036_l1_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 1 d1036_l1 = true := checkDesubChildren_cons_of d1039_ok d1036_l2_ok
private def d1040 : DesubTree := (DL 0)
private theorem d1040_ok : checkDesubTree certSigmaS10Tbl st_581 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 0) d1040 = true := rfl
private def d1036_l0 : List DesubTree := d1040 :: d1036_l1
private theorem d1036_l0_ok : checkDesubChildren certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 0 d1036_l0 = true := checkDesubChildren_cons_of d1040_ok d1036_l1_ok
private def d1036 : DesubTree := BS 0 d1036_l0
private theorem d1036_ok : checkDesubTree certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 3).setP 1 1) d1036 = true := checkDesubTree_branchS_of rfl d1036_l0_ok
private def d1035_l1 : List DesubTree := d1036 :: d1035_tl
private theorem d1035_l1_ok : checkDesubChildren certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 3) 1 F 1 d1035_l1 = true := checkDesubChildren_cons_of d1036_ok d1035_tl_ok
private def d1041 : DesubTree := (DR 4)
private theorem d1041_ok : checkDesubTree certSigmaS10Tbl st_581 (((A0.setP 0 1).setS 2 3).setP 1 0) d1041 = true := rfl
private def d1035_l0 : List DesubTree := d1041 :: d1035_l1
private theorem d1035_l0_ok : checkDesubChildren certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 3) 1 F 0 d1035_l0 = true := checkDesubChildren_cons_of d1041_ok d1035_l1_ok
private def d1035 : DesubTree := BP 1 d1035_l0
private theorem d1035_ok : checkDesubTree certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 3) d1035 = true := checkDesubTree_branchP_of rfl d1035_l0_ok
private def d1026_l3 : List DesubTree := d1035 :: d1026_l4
private theorem d1026_l3_ok : checkDesubChildren certSigmaS10Tbl st_581 (A0.setP 0 1) 2 T 3 d1026_l3 = true := checkDesubChildren_cons_of d1035_ok d1026_l4_ok
private def d1042 : DesubTree := (DG 3 0)
private theorem d1042_ok : checkDesubTree certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 2) d1042 = true := rfl
private def d1026_l2 : List DesubTree := d1042 :: d1026_l3
private theorem d1026_l2_ok : checkDesubChildren certSigmaS10Tbl st_581 (A0.setP 0 1) 2 T 2 d1026_l2 = true := checkDesubChildren_cons_of d1042_ok d1026_l3_ok
private def d1043 : DesubTree := (DG 3 0)
private theorem d1043_ok : checkDesubTree certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 1) d1043 = true := rfl
private def d1026_l1 : List DesubTree := d1043 :: d1026_l2
private theorem d1026_l1_ok : checkDesubChildren certSigmaS10Tbl st_581 (A0.setP 0 1) 2 T 1 d1026_l1 = true := checkDesubChildren_cons_of d1043_ok d1026_l2_ok
private def d1044 : DesubTree := (DG 3 0)
private theorem d1044_ok : checkDesubTree certSigmaS10Tbl st_581 ((A0.setP 0 1).setS 2 0) d1044 = true := rfl
private def d1026_l0 : List DesubTree := d1044 :: d1026_l1
private theorem d1026_l0_ok : checkDesubChildren certSigmaS10Tbl st_581 (A0.setP 0 1) 2 T 0 d1026_l0 = true := checkDesubChildren_cons_of d1044_ok d1026_l1_ok
private def d1026 : DesubTree := BS 2 d1026_l0
private theorem d1026_ok : checkDesubTree certSigmaS10Tbl st_581 (A0.setP 0 1) d1026 = true := checkDesubTree_branchS_of rfl d1026_l0_ok
private def d1025_l1 : List DesubTree := d1026 :: d1025_tl
private theorem d1025_l1_ok : checkDesubChildren certSigmaS10Tbl st_581 A0 0 F 1 d1025_l1 = true := checkDesubChildren_cons_of d1026_ok d1025_tl_ok
private def d1045 : DesubTree := (DR 0)
private theorem d1045_ok : checkDesubTree certSigmaS10Tbl st_581 (A0.setP 0 0) d1045 = true := rfl
private def d1025_l0 : List DesubTree := d1045 :: d1025_l1
private theorem d1025_l0_ok : checkDesubChildren certSigmaS10Tbl st_581 A0 0 F 0 d1025_l0 = true := checkDesubChildren_cons_of d1045_ok d1025_l1_ok
private def d1025 : DesubTree := BP 0 d1025_l0
private theorem d1025_ok : checkDesubTree certSigmaS10Tbl st_581 A0 d1025 = true := checkDesubTree_branchP_of rfl d1025_l0_ok
private theorem st_581_ok : ∃ st mv, certSigmaS10Tbl.get 581 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_581) (mv := MD d1025) rfl (checkSigmaMove_desub_of rfl d1025_ok)

private def st_582 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d1046_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1046_tl_ok : checkDesubChildren certSigmaS10Tbl st_582 A0 0 F 2 d1046_tl = true := rfl
private def d1047_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1047_tl_ok : checkDesubChildren certSigmaS10Tbl st_582 (A0.setP 0 1) 0 T 4 d1047_tl = true := rfl
private def d1048 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1048_ok : checkDesubTree certSigmaS10Tbl st_582 ((A0.setP 0 1).setS 0 3) d1048 = true := rfl
private def d1047_l3 : List DesubTree := d1048 :: d1047_tl
private theorem d1047_l3_ok : checkDesubChildren certSigmaS10Tbl st_582 (A0.setP 0 1) 0 T 3 d1047_l3 = true := checkDesubChildren_cons_of d1048_ok d1047_tl_ok
private def d1049 : DesubTree := (DL 0)
private theorem d1049_ok : checkDesubTree certSigmaS10Tbl st_582 ((A0.setP 0 1).setS 0 2) d1049 = true := rfl
private def d1047_l2 : List DesubTree := d1049 :: d1047_l3
private theorem d1047_l2_ok : checkDesubChildren certSigmaS10Tbl st_582 (A0.setP 0 1) 0 T 2 d1047_l2 = true := checkDesubChildren_cons_of d1049_ok d1047_l3_ok
private def d1050 : DesubTree := (DL 0)
private theorem d1050_ok : checkDesubTree certSigmaS10Tbl st_582 ((A0.setP 0 1).setS 0 1) d1050 = true := rfl
private def d1047_l1 : List DesubTree := d1050 :: d1047_l2
private theorem d1047_l1_ok : checkDesubChildren certSigmaS10Tbl st_582 (A0.setP 0 1) 0 T 1 d1047_l1 = true := checkDesubChildren_cons_of d1050_ok d1047_l2_ok
private def d1051 : DesubTree := (DL 0)
private theorem d1051_ok : checkDesubTree certSigmaS10Tbl st_582 ((A0.setP 0 1).setS 0 0) d1051 = true := rfl
private def d1047_l0 : List DesubTree := d1051 :: d1047_l1
private theorem d1047_l0_ok : checkDesubChildren certSigmaS10Tbl st_582 (A0.setP 0 1) 0 T 0 d1047_l0 = true := checkDesubChildren_cons_of d1051_ok d1047_l1_ok
private def d1047 : DesubTree := BS 0 d1047_l0
private theorem d1047_ok : checkDesubTree certSigmaS10Tbl st_582 (A0.setP 0 1) d1047 = true := checkDesubTree_branchS_of rfl d1047_l0_ok
private def d1046_l1 : List DesubTree := d1047 :: d1046_tl
private theorem d1046_l1_ok : checkDesubChildren certSigmaS10Tbl st_582 A0 0 F 1 d1046_l1 = true := checkDesubChildren_cons_of d1047_ok d1046_tl_ok
private def d1052 : DesubTree := (DR 0)
private theorem d1052_ok : checkDesubTree certSigmaS10Tbl st_582 (A0.setP 0 0) d1052 = true := rfl
private def d1046_l0 : List DesubTree := d1052 :: d1046_l1
private theorem d1046_l0_ok : checkDesubChildren certSigmaS10Tbl st_582 A0 0 F 0 d1046_l0 = true := checkDesubChildren_cons_of d1052_ok d1046_l1_ok
private def d1046 : DesubTree := BP 0 d1046_l0
private theorem d1046_ok : checkDesubTree certSigmaS10Tbl st_582 A0 d1046 = true := checkDesubTree_branchP_of rfl d1046_l0_ok
private theorem st_582_ok : ∃ st mv, certSigmaS10Tbl.get 582 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_582) (mv := MD d1046) rfl (checkSigmaMove_desub_of rfl d1046_ok)

private def st_583 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [])] 7)
private def d1053_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1053_tl_ok : checkDesubChildren certSigmaS10Tbl st_583 A0 0 T 6 d1053_tl = true := rfl
private def d1054_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1054_tl_ok : checkDesubChildren certSigmaS10Tbl st_583 (A0.setS 0 5) 2 F 2 d1054_tl = true := rfl
private def d1055_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1055_tl_ok : checkDesubChildren certSigmaS10Tbl st_583 ((A0.setS 0 5).setP 2 1) 1 T 0 d1055_tl = true := rfl
private def d1055 : DesubTree := BS 1 d1055_tl
private theorem d1055_ok : checkDesubTree certSigmaS10Tbl st_583 ((A0.setS 0 5).setP 2 1) d1055 = true := checkDesubTree_branchS_of rfl d1055_tl_ok
private def d1054_l1 : List DesubTree := d1055 :: d1054_tl
private theorem d1054_l1_ok : checkDesubChildren certSigmaS10Tbl st_583 (A0.setS 0 5) 2 F 1 d1054_l1 = true := checkDesubChildren_cons_of d1055_ok d1054_tl_ok
private def d1056 : DesubTree := (DG 3 1)
private theorem d1056_ok : checkDesubTree certSigmaS10Tbl st_583 ((A0.setS 0 5).setP 2 0) d1056 = true := rfl
private def d1054_l0 : List DesubTree := d1056 :: d1054_l1
private theorem d1054_l0_ok : checkDesubChildren certSigmaS10Tbl st_583 (A0.setS 0 5) 2 F 0 d1054_l0 = true := checkDesubChildren_cons_of d1056_ok d1054_l1_ok
private def d1054 : DesubTree := BP 2 d1054_l0
private theorem d1054_ok : checkDesubTree certSigmaS10Tbl st_583 (A0.setS 0 5) d1054 = true := checkDesubTree_branchP_of rfl d1054_l0_ok
private def d1053_l5 : List DesubTree := d1054 :: d1053_tl
private theorem d1053_l5_ok : checkDesubChildren certSigmaS10Tbl st_583 A0 0 T 5 d1053_l5 = true := checkDesubChildren_cons_of d1054_ok d1053_tl_ok
private def d1057 : DesubTree := (DL 0)
private theorem d1057_ok : checkDesubTree certSigmaS10Tbl st_583 (A0.setS 0 4) d1057 = true := rfl
private def d1053_l4 : List DesubTree := d1057 :: d1053_l5
private theorem d1053_l4_ok : checkDesubChildren certSigmaS10Tbl st_583 A0 0 T 4 d1053_l4 = true := checkDesubChildren_cons_of d1057_ok d1053_l5_ok
private def d1058 : DesubTree := (DL 0)
private theorem d1058_ok : checkDesubTree certSigmaS10Tbl st_583 (A0.setS 0 3) d1058 = true := rfl
private def d1053_l3 : List DesubTree := d1058 :: d1053_l4
private theorem d1053_l3_ok : checkDesubChildren certSigmaS10Tbl st_583 A0 0 T 3 d1053_l3 = true := checkDesubChildren_cons_of d1058_ok d1053_l4_ok
private def d1059 : DesubTree := (DL 0)
private theorem d1059_ok : checkDesubTree certSigmaS10Tbl st_583 (A0.setS 0 2) d1059 = true := rfl
private def d1053_l2 : List DesubTree := d1059 :: d1053_l3
private theorem d1053_l2_ok : checkDesubChildren certSigmaS10Tbl st_583 A0 0 T 2 d1053_l2 = true := checkDesubChildren_cons_of d1059_ok d1053_l3_ok
private def d1060 : DesubTree := (DL 0)
private theorem d1060_ok : checkDesubTree certSigmaS10Tbl st_583 (A0.setS 0 1) d1060 = true := rfl
private def d1053_l1 : List DesubTree := d1060 :: d1053_l2
private theorem d1053_l1_ok : checkDesubChildren certSigmaS10Tbl st_583 A0 0 T 1 d1053_l1 = true := checkDesubChildren_cons_of d1060_ok d1053_l2_ok
private def d1061 : DesubTree := (DL 0)
private theorem d1061_ok : checkDesubTree certSigmaS10Tbl st_583 (A0.setS 0 0) d1061 = true := rfl
private def d1053_l0 : List DesubTree := d1061 :: d1053_l1
private theorem d1053_l0_ok : checkDesubChildren certSigmaS10Tbl st_583 A0 0 T 0 d1053_l0 = true := checkDesubChildren_cons_of d1061_ok d1053_l1_ok
private def d1053 : DesubTree := BS 0 d1053_l0
private theorem d1053_ok : checkDesubTree certSigmaS10Tbl st_583 A0 d1053 = true := checkDesubTree_branchS_of rfl d1053_l0_ok
private theorem st_583_ok : ∃ st mv, certSigmaS10Tbl.get 583 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_583) (mv := MD d1053) rfl (checkSigmaMove_desub_of rfl d1053_ok)

private def st_584 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d1062_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1062_tl_ok : checkDesubChildren certSigmaS10Tbl st_584 A0 0 T 0 d1062_tl = true := rfl
private def d1062 : DesubTree := BS 0 d1062_tl
private theorem d1062_ok : checkDesubTree certSigmaS10Tbl st_584 A0 d1062 = true := checkDesubTree_branchS_of rfl d1062_tl_ok
private theorem st_584_ok : ∃ st mv, certSigmaS10Tbl.get 584 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_584) (mv := MD d1062) rfl (checkSigmaMove_desub_of rfl d1062_ok)

private def st_585 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T]] [] [])] 7)
private def d1063_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1063_tl_ok : checkDesubChildren certSigmaS10Tbl st_585 A0 0 F 4 d1063_tl = true := rfl
private def d1064_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1064_tl_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 8 d1064_tl = true := rfl
private def d1065_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1065_tl_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 7) 1 F 4 d1065_tl = true := rfl
private def d1066_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d1066_tl_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 5 d1066_tl = true := rfl
private def d1067 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1067_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 4) d1067 = true := rfl
private def d1066_l4 : List DesubTree := d1067 :: d1066_tl
private theorem d1066_l4_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 4 d1066_l4 = true := checkDesubChildren_cons_of d1067_ok d1066_tl_ok
private def d1068 : DesubTree := (DL 0)
private theorem d1068_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 3) d1068 = true := rfl
private def d1066_l3 : List DesubTree := d1068 :: d1066_l4
private theorem d1066_l3_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 3 d1066_l3 = true := checkDesubChildren_cons_of d1068_ok d1066_l4_ok
private def d1069 : DesubTree := (DL 0)
private theorem d1069_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 2) d1069 = true := rfl
private def d1066_l2 : List DesubTree := d1069 :: d1066_l3
private theorem d1066_l2_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 2 d1066_l2 = true := checkDesubChildren_cons_of d1069_ok d1066_l3_ok
private def d1070 : DesubTree := (DL 0)
private theorem d1070_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 1) d1070 = true := rfl
private def d1066_l1 : List DesubTree := d1070 :: d1066_l2
private theorem d1066_l1_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 1 d1066_l1 = true := checkDesubChildren_cons_of d1070_ok d1066_l2_ok
private def d1071 : DesubTree := (DG 1 0)
private theorem d1071_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 0) d1071 = true := rfl
private def d1066_l0 : List DesubTree := d1071 :: d1066_l1
private theorem d1066_l0_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 0 d1066_l0 = true := checkDesubChildren_cons_of d1071_ok d1066_l1_ok
private def d1066 : DesubTree := BS 0 d1066_l0
private theorem d1066_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 3) d1066 = true := checkDesubTree_branchS_of rfl d1066_l0_ok
private def d1065_l3 : List DesubTree := d1066 :: d1065_tl
private theorem d1065_l3_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 7) 1 F 3 d1065_l3 = true := checkDesubChildren_cons_of d1066_ok d1065_tl_ok
private def d1072 : DesubTree := (DR 4)
private theorem d1072_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 2) d1072 = true := rfl
private def d1065_l2 : List DesubTree := d1072 :: d1065_l3
private theorem d1065_l2_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 7) 1 F 2 d1065_l2 = true := checkDesubChildren_cons_of d1072_ok d1065_l3_ok
private def d1073 : DesubTree := (DG 6 0)
private theorem d1073_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 1) d1073 = true := rfl
private def d1065_l1 : List DesubTree := d1073 :: d1065_l2
private theorem d1065_l1_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 7) 1 F 1 d1065_l1 = true := checkDesubChildren_cons_of d1073_ok d1065_l2_ok
private def d1074 : DesubTree := (DR 4)
private theorem d1074_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 7).setP 1 0) d1074 = true := rfl
private def d1065_l0 : List DesubTree := d1074 :: d1065_l1
private theorem d1065_l0_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 7) 1 F 0 d1065_l0 = true := checkDesubChildren_cons_of d1074_ok d1065_l1_ok
private def d1065 : DesubTree := BP 1 d1065_l0
private theorem d1065_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 7) d1065 = true := checkDesubTree_branchP_of rfl d1065_l0_ok
private def d1064_l7 : List DesubTree := d1065 :: d1064_tl
private theorem d1064_l7_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 7 d1064_l7 = true := checkDesubChildren_cons_of d1065_ok d1064_tl_ok
private def d1075 : DesubTree := (DG 3 0)
private theorem d1075_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 6) d1075 = true := rfl
private def d1064_l6 : List DesubTree := d1075 :: d1064_l7
private theorem d1064_l6_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 6 d1064_l6 = true := checkDesubChildren_cons_of d1075_ok d1064_l7_ok
private def d1076 : DesubTree := (DG 3 0)
private theorem d1076_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 5) d1076 = true := rfl
private def d1064_l5 : List DesubTree := d1076 :: d1064_l6
private theorem d1064_l5_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 5 d1064_l5 = true := checkDesubChildren_cons_of d1076_ok d1064_l6_ok
private def d1077_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1077_tl_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 4) 1 F 4 d1077_tl = true := rfl
private def d1078_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d1078_tl_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 5 d1078_tl = true := rfl
private def d1079 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1079_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 4) d1079 = true := rfl
private def d1078_l4 : List DesubTree := d1079 :: d1078_tl
private theorem d1078_l4_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 4 d1078_l4 = true := checkDesubChildren_cons_of d1079_ok d1078_tl_ok
private def d1080 : DesubTree := (DL 0)
private theorem d1080_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 3) d1080 = true := rfl
private def d1078_l3 : List DesubTree := d1080 :: d1078_l4
private theorem d1078_l3_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 3 d1078_l3 = true := checkDesubChildren_cons_of d1080_ok d1078_l4_ok
private def d1081 : DesubTree := (DL 0)
private theorem d1081_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 2) d1081 = true := rfl
private def d1078_l2 : List DesubTree := d1081 :: d1078_l3
private theorem d1078_l2_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 2 d1078_l2 = true := checkDesubChildren_cons_of d1081_ok d1078_l3_ok
private def d1082 : DesubTree := (DL 0)
private theorem d1082_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 1) d1082 = true := rfl
private def d1078_l1 : List DesubTree := d1082 :: d1078_l2
private theorem d1078_l1_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 1 d1078_l1 = true := checkDesubChildren_cons_of d1082_ok d1078_l2_ok
private def d1083 : DesubTree := (DG 1 0)
private theorem d1083_ok : checkDesubTree certSigmaS10Tbl st_585 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 0) d1083 = true := rfl
private def d1078_l0 : List DesubTree := d1083 :: d1078_l1
private theorem d1078_l0_ok : checkDesubChildren certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 0 d1078_l0 = true := checkDesubChildren_cons_of d1083_ok d1078_l1_ok
private def d1078 : DesubTree := BS 0 d1078_l0
private theorem d1078_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 3) d1078 = true := checkDesubTree_branchS_of rfl d1078_l0_ok
private def d1077_l3 : List DesubTree := d1078 :: d1077_tl
private theorem d1077_l3_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 4) 1 F 3 d1077_l3 = true := checkDesubChildren_cons_of d1078_ok d1077_tl_ok
private def d1084 : DesubTree := (DR 4)
private theorem d1084_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 2) d1084 = true := rfl
private def d1077_l2 : List DesubTree := d1084 :: d1077_l3
private theorem d1077_l2_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 4) 1 F 2 d1077_l2 = true := checkDesubChildren_cons_of d1084_ok d1077_l3_ok
private def d1085 : DesubTree := (DG 6 0)
private theorem d1085_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 1) d1085 = true := rfl
private def d1077_l1 : List DesubTree := d1085 :: d1077_l2
private theorem d1077_l1_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 4) 1 F 1 d1077_l1 = true := checkDesubChildren_cons_of d1085_ok d1077_l2_ok
private def d1086 : DesubTree := (DR 4)
private theorem d1086_ok : checkDesubTree certSigmaS10Tbl st_585 (((A0.setP 0 3).setS 2 4).setP 1 0) d1086 = true := rfl
private def d1077_l0 : List DesubTree := d1086 :: d1077_l1
private theorem d1077_l0_ok : checkDesubChildren certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 4) 1 F 0 d1077_l0 = true := checkDesubChildren_cons_of d1086_ok d1077_l1_ok
private def d1077 : DesubTree := BP 1 d1077_l0
private theorem d1077_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 4) d1077 = true := checkDesubTree_branchP_of rfl d1077_l0_ok
private def d1064_l4 : List DesubTree := d1077 :: d1064_l5
private theorem d1064_l4_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 4 d1064_l4 = true := checkDesubChildren_cons_of d1077_ok d1064_l5_ok
private def d1087 : DesubTree := (DG 3 0)
private theorem d1087_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 3) d1087 = true := rfl
private def d1064_l3 : List DesubTree := d1087 :: d1064_l4
private theorem d1064_l3_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 3 d1064_l3 = true := checkDesubChildren_cons_of d1087_ok d1064_l4_ok
private def d1088 : DesubTree := (DG 3 0)
private theorem d1088_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 2) d1088 = true := rfl
private def d1064_l2 : List DesubTree := d1088 :: d1064_l3
private theorem d1064_l2_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 2 d1064_l2 = true := checkDesubChildren_cons_of d1088_ok d1064_l3_ok
private def d1089 : DesubTree := (DG 3 0)
private theorem d1089_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 1) d1089 = true := rfl
private def d1064_l1 : List DesubTree := d1089 :: d1064_l2
private theorem d1064_l1_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 1 d1064_l1 = true := checkDesubChildren_cons_of d1089_ok d1064_l2_ok
private def d1090 : DesubTree := (DG 3 0)
private theorem d1090_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 3).setS 2 0) d1090 = true := rfl
private def d1064_l0 : List DesubTree := d1090 :: d1064_l1
private theorem d1064_l0_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 3) 2 T 0 d1064_l0 = true := checkDesubChildren_cons_of d1090_ok d1064_l1_ok
private def d1064 : DesubTree := BS 2 d1064_l0
private theorem d1064_ok : checkDesubTree certSigmaS10Tbl st_585 (A0.setP 0 3) d1064 = true := checkDesubTree_branchS_of rfl d1064_l0_ok
private def d1063_l3 : List DesubTree := d1064 :: d1063_tl
private theorem d1063_l3_ok : checkDesubChildren certSigmaS10Tbl st_585 A0 0 F 3 d1063_l3 = true := checkDesubChildren_cons_of d1064_ok d1063_tl_ok
private def d1091 : DesubTree := (DR 0)
private theorem d1091_ok : checkDesubTree certSigmaS10Tbl st_585 (A0.setP 0 2) d1091 = true := rfl
private def d1063_l2 : List DesubTree := d1091 :: d1063_l3
private theorem d1063_l2_ok : checkDesubChildren certSigmaS10Tbl st_585 A0 0 F 2 d1063_l2 = true := checkDesubChildren_cons_of d1091_ok d1063_l3_ok
private def d1092_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1092_tl_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 1) 2 T 4 d1092_tl = true := rfl
private def d1093 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1093_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 1).setS 2 3) d1093 = true := rfl
private def d1092_l3 : List DesubTree := d1093 :: d1092_tl
private theorem d1092_l3_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 1) 2 T 3 d1092_l3 = true := checkDesubChildren_cons_of d1093_ok d1092_tl_ok
private def d1094 : DesubTree := (DG 3 0)
private theorem d1094_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 1).setS 2 2) d1094 = true := rfl
private def d1092_l2 : List DesubTree := d1094 :: d1092_l3
private theorem d1092_l2_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 1) 2 T 2 d1092_l2 = true := checkDesubChildren_cons_of d1094_ok d1092_l3_ok
private def d1095 : DesubTree := (DG 3 0)
private theorem d1095_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 1).setS 2 1) d1095 = true := rfl
private def d1092_l1 : List DesubTree := d1095 :: d1092_l2
private theorem d1092_l1_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 1) 2 T 1 d1092_l1 = true := checkDesubChildren_cons_of d1095_ok d1092_l2_ok
private def d1096 : DesubTree := (DG 3 0)
private theorem d1096_ok : checkDesubTree certSigmaS10Tbl st_585 ((A0.setP 0 1).setS 2 0) d1096 = true := rfl
private def d1092_l0 : List DesubTree := d1096 :: d1092_l1
private theorem d1092_l0_ok : checkDesubChildren certSigmaS10Tbl st_585 (A0.setP 0 1) 2 T 0 d1092_l0 = true := checkDesubChildren_cons_of d1096_ok d1092_l1_ok
private def d1092 : DesubTree := BS 2 d1092_l0
private theorem d1092_ok : checkDesubTree certSigmaS10Tbl st_585 (A0.setP 0 1) d1092 = true := checkDesubTree_branchS_of rfl d1092_l0_ok
private def d1063_l1 : List DesubTree := d1092 :: d1063_l2
private theorem d1063_l1_ok : checkDesubChildren certSigmaS10Tbl st_585 A0 0 F 1 d1063_l1 = true := checkDesubChildren_cons_of d1092_ok d1063_l2_ok
private def d1097 : DesubTree := (DR 0)
private theorem d1097_ok : checkDesubTree certSigmaS10Tbl st_585 (A0.setP 0 0) d1097 = true := rfl
private def d1063_l0 : List DesubTree := d1097 :: d1063_l1
private theorem d1063_l0_ok : checkDesubChildren certSigmaS10Tbl st_585 A0 0 F 0 d1063_l0 = true := checkDesubChildren_cons_of d1097_ok d1063_l1_ok
private def d1063 : DesubTree := BP 0 d1063_l0
private theorem d1063_ok : checkDesubTree certSigmaS10Tbl st_585 A0 d1063 = true := checkDesubTree_branchP_of rfl d1063_l0_ok
private theorem st_585_ok : ∃ st mv, certSigmaS10Tbl.get 585 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_585) (mv := MD d1063) rfl (checkSigmaMove_desub_of rfl d1063_ok)

private def st_586 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d1098_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1098_tl_ok : checkDesubChildren certSigmaS10Tbl st_586 A0 1 F 4 d1098_tl = true := rfl
private def d1099_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d1099_tl_ok : checkDesubChildren certSigmaS10Tbl st_586 (A0.setP 1 3) 1 T 5 d1099_tl = true := rfl
private def d1100 : DesubTree := (BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])
private theorem d1100_ok : checkDesubTree certSigmaS10Tbl st_586 ((A0.setP 1 3).setS 1 4) d1100 = true := rfl
private def d1099_l4 : List DesubTree := d1100 :: d1099_tl
private theorem d1099_l4_ok : checkDesubChildren certSigmaS10Tbl st_586 (A0.setP 1 3) 1 T 4 d1099_l4 = true := checkDesubChildren_cons_of d1100_ok d1099_tl_ok
private def d1101 : DesubTree := (DL 4)
private theorem d1101_ok : checkDesubTree certSigmaS10Tbl st_586 ((A0.setP 1 3).setS 1 3) d1101 = true := rfl
private def d1099_l3 : List DesubTree := d1101 :: d1099_l4
private theorem d1099_l3_ok : checkDesubChildren certSigmaS10Tbl st_586 (A0.setP 1 3) 1 T 3 d1099_l3 = true := checkDesubChildren_cons_of d1101_ok d1099_l4_ok
private def d1102 : DesubTree := (DL 4)
private theorem d1102_ok : checkDesubTree certSigmaS10Tbl st_586 ((A0.setP 1 3).setS 1 2) d1102 = true := rfl
private def d1099_l2 : List DesubTree := d1102 :: d1099_l3
private theorem d1099_l2_ok : checkDesubChildren certSigmaS10Tbl st_586 (A0.setP 1 3) 1 T 2 d1099_l2 = true := checkDesubChildren_cons_of d1102_ok d1099_l3_ok
private def d1103 : DesubTree := (DL 4)
private theorem d1103_ok : checkDesubTree certSigmaS10Tbl st_586 ((A0.setP 1 3).setS 1 1) d1103 = true := rfl
private def d1099_l1 : List DesubTree := d1103 :: d1099_l2
private theorem d1099_l1_ok : checkDesubChildren certSigmaS10Tbl st_586 (A0.setP 1 3) 1 T 1 d1099_l1 = true := checkDesubChildren_cons_of d1103_ok d1099_l2_ok
private def d1104 : DesubTree := (DL 4)
private theorem d1104_ok : checkDesubTree certSigmaS10Tbl st_586 ((A0.setP 1 3).setS 1 0) d1104 = true := rfl
private def d1099_l0 : List DesubTree := d1104 :: d1099_l1
private theorem d1099_l0_ok : checkDesubChildren certSigmaS10Tbl st_586 (A0.setP 1 3) 1 T 0 d1099_l0 = true := checkDesubChildren_cons_of d1104_ok d1099_l1_ok
private def d1099 : DesubTree := BS 1 d1099_l0
private theorem d1099_ok : checkDesubTree certSigmaS10Tbl st_586 (A0.setP 1 3) d1099 = true := checkDesubTree_branchS_of rfl d1099_l0_ok
private def d1098_l3 : List DesubTree := d1099 :: d1098_tl
private theorem d1098_l3_ok : checkDesubChildren certSigmaS10Tbl st_586 A0 1 F 3 d1098_l3 = true := checkDesubChildren_cons_of d1099_ok d1098_tl_ok
private def d1105 : DesubTree := (DR 4)
private theorem d1105_ok : checkDesubTree certSigmaS10Tbl st_586 (A0.setP 1 2) d1105 = true := rfl
private def d1098_l2 : List DesubTree := d1105 :: d1098_l3
private theorem d1098_l2_ok : checkDesubChildren certSigmaS10Tbl st_586 A0 1 F 2 d1098_l2 = true := checkDesubChildren_cons_of d1105_ok d1098_l3_ok
private def d1106 : DesubTree := (DR 4)
private theorem d1106_ok : checkDesubTree certSigmaS10Tbl st_586 (A0.setP 1 1) d1106 = true := rfl
private def d1098_l1 : List DesubTree := d1106 :: d1098_l2
private theorem d1098_l1_ok : checkDesubChildren certSigmaS10Tbl st_586 A0 1 F 1 d1098_l1 = true := checkDesubChildren_cons_of d1106_ok d1098_l2_ok
private def d1107 : DesubTree := (DR 4)
private theorem d1107_ok : checkDesubTree certSigmaS10Tbl st_586 (A0.setP 1 0) d1107 = true := rfl
private def d1098_l0 : List DesubTree := d1107 :: d1098_l1
private theorem d1098_l0_ok : checkDesubChildren certSigmaS10Tbl st_586 A0 1 F 0 d1098_l0 = true := checkDesubChildren_cons_of d1107_ok d1098_l1_ok
private def d1098 : DesubTree := BP 1 d1098_l0
private theorem d1098_ok : checkDesubTree certSigmaS10Tbl st_586 A0 d1098 = true := checkDesubTree_branchP_of rfl d1098_l0_ok
private theorem st_586_ok : ∃ st mv, certSigmaS10Tbl.get 586 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_586) (mv := MD d1098) rfl (checkSigmaMove_desub_of rfl d1098_ok)

private def st_587 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F]] [] [])] 7)
private def d1108_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1108_tl_ok : checkDesubChildren certSigmaS10Tbl st_587 A0 0 F 4 d1108_tl = true := rfl
private def d1109_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1109_tl_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 3) 2 T 5 d1109_tl = true := rfl
private def d1110 : DesubTree := (BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1110_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 3).setS 2 4) d1110 = true := rfl
private def d1109_l4 : List DesubTree := d1110 :: d1109_tl
private theorem d1109_l4_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 3) 2 T 4 d1109_l4 = true := checkDesubChildren_cons_of d1110_ok d1109_tl_ok
private def d1111 : DesubTree := (DG 3 0)
private theorem d1111_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 3).setS 2 3) d1111 = true := rfl
private def d1109_l3 : List DesubTree := d1111 :: d1109_l4
private theorem d1109_l3_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 3) 2 T 3 d1109_l3 = true := checkDesubChildren_cons_of d1111_ok d1109_l4_ok
private def d1112 : DesubTree := (DG 3 0)
private theorem d1112_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 3).setS 2 2) d1112 = true := rfl
private def d1109_l2 : List DesubTree := d1112 :: d1109_l3
private theorem d1109_l2_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 3) 2 T 2 d1109_l2 = true := checkDesubChildren_cons_of d1112_ok d1109_l3_ok
private def d1113 : DesubTree := (DG 3 0)
private theorem d1113_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 3).setS 2 1) d1113 = true := rfl
private def d1109_l1 : List DesubTree := d1113 :: d1109_l2
private theorem d1109_l1_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 3) 2 T 1 d1109_l1 = true := checkDesubChildren_cons_of d1113_ok d1109_l2_ok
private def d1114 : DesubTree := (DG 3 0)
private theorem d1114_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 3).setS 2 0) d1114 = true := rfl
private def d1109_l0 : List DesubTree := d1114 :: d1109_l1
private theorem d1109_l0_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 3) 2 T 0 d1109_l0 = true := checkDesubChildren_cons_of d1114_ok d1109_l1_ok
private def d1109 : DesubTree := BS 2 d1109_l0
private theorem d1109_ok : checkDesubTree certSigmaS10Tbl st_587 (A0.setP 0 3) d1109 = true := checkDesubTree_branchS_of rfl d1109_l0_ok
private def d1108_l3 : List DesubTree := d1109 :: d1108_tl
private theorem d1108_l3_ok : checkDesubChildren certSigmaS10Tbl st_587 A0 0 F 3 d1108_l3 = true := checkDesubChildren_cons_of d1109_ok d1108_tl_ok
private def d1115 : DesubTree := (DR 0)
private theorem d1115_ok : checkDesubTree certSigmaS10Tbl st_587 (A0.setP 0 2) d1115 = true := rfl
private def d1108_l2 : List DesubTree := d1115 :: d1108_l3
private theorem d1108_l2_ok : checkDesubChildren certSigmaS10Tbl st_587 A0 0 F 2 d1108_l2 = true := checkDesubChildren_cons_of d1115_ok d1108_l3_ok
private def d1116_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1116_tl_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 1) 2 T 6 d1116_tl = true := rfl
private def d1117_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1117_tl_ok : checkDesubChildren certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 5) 1 F 2 d1117_tl = true := rfl
private def d1118_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d1118_tl_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 4 d1118_tl = true := rfl
private def d1119 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1119_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 3) d1119 = true := rfl
private def d1118_l3 : List DesubTree := d1119 :: d1118_tl
private theorem d1118_l3_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 3 d1118_l3 = true := checkDesubChildren_cons_of d1119_ok d1118_tl_ok
private def d1120 : DesubTree := (DL 0)
private theorem d1120_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 2) d1120 = true := rfl
private def d1118_l2 : List DesubTree := d1120 :: d1118_l3
private theorem d1118_l2_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 2 d1118_l2 = true := checkDesubChildren_cons_of d1120_ok d1118_l3_ok
private def d1121 : DesubTree := (DL 0)
private theorem d1121_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 1) d1121 = true := rfl
private def d1118_l1 : List DesubTree := d1121 :: d1118_l2
private theorem d1118_l1_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 1 d1118_l1 = true := checkDesubChildren_cons_of d1121_ok d1118_l2_ok
private def d1122 : DesubTree := (DL 0)
private theorem d1122_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 5).setP 1 1).setS 0 0) d1122 = true := rfl
private def d1118_l0 : List DesubTree := d1122 :: d1118_l1
private theorem d1118_l0_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 5).setP 1 1) 0 T 0 d1118_l0 = true := checkDesubChildren_cons_of d1122_ok d1118_l1_ok
private def d1118 : DesubTree := BS 0 d1118_l0
private theorem d1118_ok : checkDesubTree certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 5).setP 1 1) d1118 = true := checkDesubTree_branchS_of rfl d1118_l0_ok
private def d1117_l1 : List DesubTree := d1118 :: d1117_tl
private theorem d1117_l1_ok : checkDesubChildren certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 5) 1 F 1 d1117_l1 = true := checkDesubChildren_cons_of d1118_ok d1117_tl_ok
private def d1123 : DesubTree := (DR 4)
private theorem d1123_ok : checkDesubTree certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 5).setP 1 0) d1123 = true := rfl
private def d1117_l0 : List DesubTree := d1123 :: d1117_l1
private theorem d1117_l0_ok : checkDesubChildren certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 5) 1 F 0 d1117_l0 = true := checkDesubChildren_cons_of d1123_ok d1117_l1_ok
private def d1117 : DesubTree := BP 1 d1117_l0
private theorem d1117_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 5) d1117 = true := checkDesubTree_branchP_of rfl d1117_l0_ok
private def d1116_l5 : List DesubTree := d1117 :: d1116_tl
private theorem d1116_l5_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 1) 2 T 5 d1116_l5 = true := checkDesubChildren_cons_of d1117_ok d1116_tl_ok
private def d1124 : DesubTree := (DG 3 0)
private theorem d1124_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 4) d1124 = true := rfl
private def d1116_l4 : List DesubTree := d1124 :: d1116_l5
private theorem d1116_l4_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 1) 2 T 4 d1116_l4 = true := checkDesubChildren_cons_of d1124_ok d1116_l5_ok
private def d1125_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1125_tl_ok : checkDesubChildren certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 3) 1 F 2 d1125_tl = true := rfl
private def d1126_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d1126_tl_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 4 d1126_tl = true := rfl
private def d1127 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1127_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 3) d1127 = true := rfl
private def d1126_l3 : List DesubTree := d1127 :: d1126_tl
private theorem d1126_l3_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 3 d1126_l3 = true := checkDesubChildren_cons_of d1127_ok d1126_tl_ok
private def d1128 : DesubTree := (DL 0)
private theorem d1128_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 2) d1128 = true := rfl
private def d1126_l2 : List DesubTree := d1128 :: d1126_l3
private theorem d1126_l2_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 2 d1126_l2 = true := checkDesubChildren_cons_of d1128_ok d1126_l3_ok
private def d1129 : DesubTree := (DL 0)
private theorem d1129_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 1) d1129 = true := rfl
private def d1126_l1 : List DesubTree := d1129 :: d1126_l2
private theorem d1126_l1_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 1 d1126_l1 = true := checkDesubChildren_cons_of d1129_ok d1126_l2_ok
private def d1130 : DesubTree := (DL 0)
private theorem d1130_ok : checkDesubTree certSigmaS10Tbl st_587 ((((A0.setP 0 1).setS 2 3).setP 1 1).setS 0 0) d1130 = true := rfl
private def d1126_l0 : List DesubTree := d1130 :: d1126_l1
private theorem d1126_l0_ok : checkDesubChildren certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 3).setP 1 1) 0 T 0 d1126_l0 = true := checkDesubChildren_cons_of d1130_ok d1126_l1_ok
private def d1126 : DesubTree := BS 0 d1126_l0
private theorem d1126_ok : checkDesubTree certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 3).setP 1 1) d1126 = true := checkDesubTree_branchS_of rfl d1126_l0_ok
private def d1125_l1 : List DesubTree := d1126 :: d1125_tl
private theorem d1125_l1_ok : checkDesubChildren certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 3) 1 F 1 d1125_l1 = true := checkDesubChildren_cons_of d1126_ok d1125_tl_ok
private def d1131 : DesubTree := (DR 4)
private theorem d1131_ok : checkDesubTree certSigmaS10Tbl st_587 (((A0.setP 0 1).setS 2 3).setP 1 0) d1131 = true := rfl
private def d1125_l0 : List DesubTree := d1131 :: d1125_l1
private theorem d1125_l0_ok : checkDesubChildren certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 3) 1 F 0 d1125_l0 = true := checkDesubChildren_cons_of d1131_ok d1125_l1_ok
private def d1125 : DesubTree := BP 1 d1125_l0
private theorem d1125_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 3) d1125 = true := checkDesubTree_branchP_of rfl d1125_l0_ok
private def d1116_l3 : List DesubTree := d1125 :: d1116_l4
private theorem d1116_l3_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 1) 2 T 3 d1116_l3 = true := checkDesubChildren_cons_of d1125_ok d1116_l4_ok
private def d1132 : DesubTree := (DG 3 0)
private theorem d1132_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 2) d1132 = true := rfl
private def d1116_l2 : List DesubTree := d1132 :: d1116_l3
private theorem d1116_l2_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 1) 2 T 2 d1116_l2 = true := checkDesubChildren_cons_of d1132_ok d1116_l3_ok
private def d1133 : DesubTree := (DG 3 0)
private theorem d1133_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 1) d1133 = true := rfl
private def d1116_l1 : List DesubTree := d1133 :: d1116_l2
private theorem d1116_l1_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 1) 2 T 1 d1116_l1 = true := checkDesubChildren_cons_of d1133_ok d1116_l2_ok
private def d1134 : DesubTree := (DG 3 0)
private theorem d1134_ok : checkDesubTree certSigmaS10Tbl st_587 ((A0.setP 0 1).setS 2 0) d1134 = true := rfl
private def d1116_l0 : List DesubTree := d1134 :: d1116_l1
private theorem d1116_l0_ok : checkDesubChildren certSigmaS10Tbl st_587 (A0.setP 0 1) 2 T 0 d1116_l0 = true := checkDesubChildren_cons_of d1134_ok d1116_l1_ok
private def d1116 : DesubTree := BS 2 d1116_l0
private theorem d1116_ok : checkDesubTree certSigmaS10Tbl st_587 (A0.setP 0 1) d1116 = true := checkDesubTree_branchS_of rfl d1116_l0_ok
private def d1108_l1 : List DesubTree := d1116 :: d1108_l2
private theorem d1108_l1_ok : checkDesubChildren certSigmaS10Tbl st_587 A0 0 F 1 d1108_l1 = true := checkDesubChildren_cons_of d1116_ok d1108_l2_ok
private def d1135 : DesubTree := (DR 0)
private theorem d1135_ok : checkDesubTree certSigmaS10Tbl st_587 (A0.setP 0 0) d1135 = true := rfl
private def d1108_l0 : List DesubTree := d1135 :: d1108_l1
private theorem d1108_l0_ok : checkDesubChildren certSigmaS10Tbl st_587 A0 0 F 0 d1108_l0 = true := checkDesubChildren_cons_of d1135_ok d1108_l1_ok
private def d1108 : DesubTree := BP 0 d1108_l0
private theorem d1108_ok : checkDesubTree certSigmaS10Tbl st_587 A0 d1108 = true := checkDesubTree_branchP_of rfl d1108_l0_ok
private theorem st_587_ok : ∃ st mv, certSigmaS10Tbl.get 587 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_587) (mv := MD d1108) rfl (checkSigmaMove_desub_of rfl d1108_ok)

private def st_588 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [])] 7)
private def d1136_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d1136_tl_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 8 d1136_tl = true := rfl
private def d1137_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1137_tl_ok : checkDesubChildren certSigmaS10Tbl st_588 (A0.setS 0 7) 2 F 4 d1137_tl = true := rfl
private def d1138_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d1138_tl_ok : checkDesubChildren certSigmaS10Tbl st_588 ((A0.setS 0 7).setP 2 3) 1 T 0 d1138_tl = true := rfl
private def d1138 : DesubTree := BS 1 d1138_tl
private theorem d1138_ok : checkDesubTree certSigmaS10Tbl st_588 ((A0.setS 0 7).setP 2 3) d1138 = true := checkDesubTree_branchS_of rfl d1138_tl_ok
private def d1137_l3 : List DesubTree := d1138 :: d1137_tl
private theorem d1137_l3_ok : checkDesubChildren certSigmaS10Tbl st_588 (A0.setS 0 7) 2 F 3 d1137_l3 = true := checkDesubChildren_cons_of d1138_ok d1137_tl_ok
private def d1139 : DesubTree := (DG 3 1)
private theorem d1139_ok : checkDesubTree certSigmaS10Tbl st_588 ((A0.setS 0 7).setP 2 2) d1139 = true := rfl
private def d1137_l2 : List DesubTree := d1139 :: d1137_l3
private theorem d1137_l2_ok : checkDesubChildren certSigmaS10Tbl st_588 (A0.setS 0 7) 2 F 2 d1137_l2 = true := checkDesubChildren_cons_of d1139_ok d1137_l3_ok
private def d1140 : DesubTree := (DG 3 1)
private theorem d1140_ok : checkDesubTree certSigmaS10Tbl st_588 ((A0.setS 0 7).setP 2 1) d1140 = true := rfl
private def d1137_l1 : List DesubTree := d1140 :: d1137_l2
private theorem d1137_l1_ok : checkDesubChildren certSigmaS10Tbl st_588 (A0.setS 0 7) 2 F 1 d1137_l1 = true := checkDesubChildren_cons_of d1140_ok d1137_l2_ok
private def d1141 : DesubTree := (DG 3 1)
private theorem d1141_ok : checkDesubTree certSigmaS10Tbl st_588 ((A0.setS 0 7).setP 2 0) d1141 = true := rfl
private def d1137_l0 : List DesubTree := d1141 :: d1137_l1
private theorem d1137_l0_ok : checkDesubChildren certSigmaS10Tbl st_588 (A0.setS 0 7) 2 F 0 d1137_l0 = true := checkDesubChildren_cons_of d1141_ok d1137_l1_ok
private def d1137 : DesubTree := BP 2 d1137_l0
private theorem d1137_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 7) d1137 = true := checkDesubTree_branchP_of rfl d1137_l0_ok
private def d1136_l7 : List DesubTree := d1137 :: d1136_tl
private theorem d1136_l7_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 7 d1136_l7 = true := checkDesubChildren_cons_of d1137_ok d1136_tl_ok
private def d1142 : DesubTree := (DL 0)
private theorem d1142_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 6) d1142 = true := rfl
private def d1136_l6 : List DesubTree := d1142 :: d1136_l7
private theorem d1136_l6_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 6 d1136_l6 = true := checkDesubChildren_cons_of d1142_ok d1136_l7_ok
private def d1143 : DesubTree := (DL 0)
private theorem d1143_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 5) d1143 = true := rfl
private def d1136_l5 : List DesubTree := d1143 :: d1136_l6
private theorem d1136_l5_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 5 d1136_l5 = true := checkDesubChildren_cons_of d1143_ok d1136_l6_ok
private def d1144 : DesubTree := (DL 0)
private theorem d1144_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 4) d1144 = true := rfl
private def d1136_l4 : List DesubTree := d1144 :: d1136_l5
private theorem d1136_l4_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 4 d1136_l4 = true := checkDesubChildren_cons_of d1144_ok d1136_l5_ok
private def d1145 : DesubTree := (DL 0)
private theorem d1145_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 3) d1145 = true := rfl
private def d1136_l3 : List DesubTree := d1145 :: d1136_l4
private theorem d1136_l3_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 3 d1136_l3 = true := checkDesubChildren_cons_of d1145_ok d1136_l4_ok
private def d1146 : DesubTree := (DL 0)
private theorem d1146_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 2) d1146 = true := rfl
private def d1136_l2 : List DesubTree := d1146 :: d1136_l3
private theorem d1136_l2_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 2 d1136_l2 = true := checkDesubChildren_cons_of d1146_ok d1136_l3_ok
private def d1147 : DesubTree := (DL 0)
private theorem d1147_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 1) d1147 = true := rfl
private def d1136_l1 : List DesubTree := d1147 :: d1136_l2
private theorem d1136_l1_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 1 d1136_l1 = true := checkDesubChildren_cons_of d1147_ok d1136_l2_ok
private def d1148 : DesubTree := (DL 0)
private theorem d1148_ok : checkDesubTree certSigmaS10Tbl st_588 (A0.setS 0 0) d1148 = true := rfl
private def d1136_l0 : List DesubTree := d1148 :: d1136_l1
private theorem d1136_l0_ok : checkDesubChildren certSigmaS10Tbl st_588 A0 0 T 0 d1136_l0 = true := checkDesubChildren_cons_of d1148_ok d1136_l1_ok
private def d1136 : DesubTree := BS 0 d1136_l0
private theorem d1136_ok : checkDesubTree certSigmaS10Tbl st_588 A0 d1136 = true := checkDesubTree_branchS_of rfl d1136_l0_ok
private theorem st_588_ok : ∃ st mv, certSigmaS10Tbl.get 588 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_588) (mv := MD d1136) rfl (checkSigmaMove_desub_of rfl d1136_ok)

private def st_589 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d1149_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DG 3 0),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d1149_tl_ok : checkDesubChildren certSigmaS10Tbl st_589 A0 0 T 0 d1149_tl = true := rfl
private def d1149 : DesubTree := BS 0 d1149_tl
private theorem d1149_ok : checkDesubTree certSigmaS10Tbl st_589 A0 d1149 = true := checkDesubTree_branchS_of rfl d1149_tl_ok
private theorem st_589_ok : ∃ st mv, certSigmaS10Tbl.get 589 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_589) (mv := MD d1149) rfl (checkSigmaMove_desub_of rfl d1149_ok)

private def st_590 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T]] [] [])] 7)
private def d1150_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1150_tl_ok : checkDesubChildren certSigmaS10Tbl st_590 A0 0 F 4 d1150_tl = true := rfl
private def d1151_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1151_tl_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 8 d1151_tl = true := rfl
private def d1152_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1152_tl_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 7) 1 F 4 d1152_tl = true := rfl
private def d1153_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d1153_tl_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 5 d1153_tl = true := rfl
private def d1154 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1154_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 4) d1154 = true := rfl
private def d1153_l4 : List DesubTree := d1154 :: d1153_tl
private theorem d1153_l4_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 4 d1153_l4 = true := checkDesubChildren_cons_of d1154_ok d1153_tl_ok
private def d1155 : DesubTree := (DL 0)
private theorem d1155_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 3) d1155 = true := rfl
private def d1153_l3 : List DesubTree := d1155 :: d1153_l4
private theorem d1153_l3_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 3 d1153_l3 = true := checkDesubChildren_cons_of d1155_ok d1153_l4_ok
private def d1156 : DesubTree := (DL 0)
private theorem d1156_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 2) d1156 = true := rfl
private def d1153_l2 : List DesubTree := d1156 :: d1153_l3
private theorem d1153_l2_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 2 d1153_l2 = true := checkDesubChildren_cons_of d1156_ok d1153_l3_ok
private def d1157 : DesubTree := (DL 0)
private theorem d1157_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 1) d1157 = true := rfl
private def d1153_l1 : List DesubTree := d1157 :: d1153_l2
private theorem d1153_l1_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 1 d1153_l1 = true := checkDesubChildren_cons_of d1157_ok d1153_l2_ok
private def d1158 : DesubTree := (DL 0)
private theorem d1158_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 7).setP 1 3).setS 0 0) d1158 = true := rfl
private def d1153_l0 : List DesubTree := d1158 :: d1153_l1
private theorem d1153_l0_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 3) 0 T 0 d1153_l0 = true := checkDesubChildren_cons_of d1158_ok d1153_l1_ok
private def d1153 : DesubTree := BS 0 d1153_l0
private theorem d1153_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 3) d1153 = true := checkDesubTree_branchS_of rfl d1153_l0_ok
private def d1152_l3 : List DesubTree := d1153 :: d1152_tl
private theorem d1152_l3_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 7) 1 F 3 d1152_l3 = true := checkDesubChildren_cons_of d1153_ok d1152_tl_ok
private def d1159 : DesubTree := (DR 4)
private theorem d1159_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 2) d1159 = true := rfl
private def d1152_l2 : List DesubTree := d1159 :: d1152_l3
private theorem d1152_l2_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 7) 1 F 2 d1152_l2 = true := checkDesubChildren_cons_of d1159_ok d1152_l3_ok
private def d1160 : DesubTree := (DR 4)
private theorem d1160_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 1) d1160 = true := rfl
private def d1152_l1 : List DesubTree := d1160 :: d1152_l2
private theorem d1152_l1_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 7) 1 F 1 d1152_l1 = true := checkDesubChildren_cons_of d1160_ok d1152_l2_ok
private def d1161 : DesubTree := (DR 4)
private theorem d1161_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 7).setP 1 0) d1161 = true := rfl
private def d1152_l0 : List DesubTree := d1161 :: d1152_l1
private theorem d1152_l0_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 7) 1 F 0 d1152_l0 = true := checkDesubChildren_cons_of d1161_ok d1152_l1_ok
private def d1152 : DesubTree := BP 1 d1152_l0
private theorem d1152_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 7) d1152 = true := checkDesubTree_branchP_of rfl d1152_l0_ok
private def d1151_l7 : List DesubTree := d1152 :: d1151_tl
private theorem d1151_l7_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 7 d1151_l7 = true := checkDesubChildren_cons_of d1152_ok d1151_tl_ok
private def d1162 : DesubTree := (DG 3 0)
private theorem d1162_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 6) d1162 = true := rfl
private def d1151_l6 : List DesubTree := d1162 :: d1151_l7
private theorem d1151_l6_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 6 d1151_l6 = true := checkDesubChildren_cons_of d1162_ok d1151_l7_ok
private def d1163 : DesubTree := (DG 3 0)
private theorem d1163_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 5) d1163 = true := rfl
private def d1151_l5 : List DesubTree := d1163 :: d1151_l6
private theorem d1151_l5_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 5 d1151_l5 = true := checkDesubChildren_cons_of d1163_ok d1151_l6_ok
private def d1164_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1164_tl_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 4) 1 F 4 d1164_tl = true := rfl
private def d1165_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d1165_tl_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 5 d1165_tl = true := rfl
private def d1166 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1166_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 4) d1166 = true := rfl
private def d1165_l4 : List DesubTree := d1166 :: d1165_tl
private theorem d1165_l4_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 4 d1165_l4 = true := checkDesubChildren_cons_of d1166_ok d1165_tl_ok
private def d1167 : DesubTree := (DL 0)
private theorem d1167_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 3) d1167 = true := rfl
private def d1165_l3 : List DesubTree := d1167 :: d1165_l4
private theorem d1165_l3_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 3 d1165_l3 = true := checkDesubChildren_cons_of d1167_ok d1165_l4_ok
private def d1168 : DesubTree := (DL 0)
private theorem d1168_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 2) d1168 = true := rfl
private def d1165_l2 : List DesubTree := d1168 :: d1165_l3
private theorem d1165_l2_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 2 d1165_l2 = true := checkDesubChildren_cons_of d1168_ok d1165_l3_ok
private def d1169 : DesubTree := (DL 0)
private theorem d1169_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 1) d1169 = true := rfl
private def d1165_l1 : List DesubTree := d1169 :: d1165_l2
private theorem d1165_l1_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 1 d1165_l1 = true := checkDesubChildren_cons_of d1169_ok d1165_l2_ok
private def d1170 : DesubTree := (DL 0)
private theorem d1170_ok : checkDesubTree certSigmaS10Tbl st_590 ((((A0.setP 0 3).setS 2 4).setP 1 3).setS 0 0) d1170 = true := rfl
private def d1165_l0 : List DesubTree := d1170 :: d1165_l1
private theorem d1165_l0_ok : checkDesubChildren certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 3) 0 T 0 d1165_l0 = true := checkDesubChildren_cons_of d1170_ok d1165_l1_ok
private def d1165 : DesubTree := BS 0 d1165_l0
private theorem d1165_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 3) d1165 = true := checkDesubTree_branchS_of rfl d1165_l0_ok
private def d1164_l3 : List DesubTree := d1165 :: d1164_tl
private theorem d1164_l3_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 4) 1 F 3 d1164_l3 = true := checkDesubChildren_cons_of d1165_ok d1164_tl_ok
private def d1171 : DesubTree := (DR 4)
private theorem d1171_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 2) d1171 = true := rfl
private def d1164_l2 : List DesubTree := d1171 :: d1164_l3
private theorem d1164_l2_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 4) 1 F 2 d1164_l2 = true := checkDesubChildren_cons_of d1171_ok d1164_l3_ok
private def d1172 : DesubTree := (DR 4)
private theorem d1172_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 1) d1172 = true := rfl
private def d1164_l1 : List DesubTree := d1172 :: d1164_l2
private theorem d1164_l1_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 4) 1 F 1 d1164_l1 = true := checkDesubChildren_cons_of d1172_ok d1164_l2_ok
private def d1173 : DesubTree := (DR 4)
private theorem d1173_ok : checkDesubTree certSigmaS10Tbl st_590 (((A0.setP 0 3).setS 2 4).setP 1 0) d1173 = true := rfl
private def d1164_l0 : List DesubTree := d1173 :: d1164_l1
private theorem d1164_l0_ok : checkDesubChildren certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 4) 1 F 0 d1164_l0 = true := checkDesubChildren_cons_of d1173_ok d1164_l1_ok
private def d1164 : DesubTree := BP 1 d1164_l0
private theorem d1164_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 4) d1164 = true := checkDesubTree_branchP_of rfl d1164_l0_ok
private def d1151_l4 : List DesubTree := d1164 :: d1151_l5
private theorem d1151_l4_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 4 d1151_l4 = true := checkDesubChildren_cons_of d1164_ok d1151_l5_ok
private def d1174 : DesubTree := (DG 3 0)
private theorem d1174_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 3) d1174 = true := rfl
private def d1151_l3 : List DesubTree := d1174 :: d1151_l4
private theorem d1151_l3_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 3 d1151_l3 = true := checkDesubChildren_cons_of d1174_ok d1151_l4_ok
private def d1175 : DesubTree := (DG 3 0)
private theorem d1175_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 2) d1175 = true := rfl
private def d1151_l2 : List DesubTree := d1175 :: d1151_l3
private theorem d1151_l2_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 2 d1151_l2 = true := checkDesubChildren_cons_of d1175_ok d1151_l3_ok
private def d1176 : DesubTree := (DG 3 0)
private theorem d1176_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 1) d1176 = true := rfl
private def d1151_l1 : List DesubTree := d1176 :: d1151_l2
private theorem d1151_l1_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 1 d1151_l1 = true := checkDesubChildren_cons_of d1176_ok d1151_l2_ok
private def d1177 : DesubTree := (DG 3 0)
private theorem d1177_ok : checkDesubTree certSigmaS10Tbl st_590 ((A0.setP 0 3).setS 2 0) d1177 = true := rfl
private def d1151_l0 : List DesubTree := d1177 :: d1151_l1
private theorem d1151_l0_ok : checkDesubChildren certSigmaS10Tbl st_590 (A0.setP 0 3) 2 T 0 d1151_l0 = true := checkDesubChildren_cons_of d1177_ok d1151_l1_ok
private def d1151 : DesubTree := BS 2 d1151_l0
private theorem d1151_ok : checkDesubTree certSigmaS10Tbl st_590 (A0.setP 0 3) d1151 = true := checkDesubTree_branchS_of rfl d1151_l0_ok
private def d1150_l3 : List DesubTree := d1151 :: d1150_tl
private theorem d1150_l3_ok : checkDesubChildren certSigmaS10Tbl st_590 A0 0 F 3 d1150_l3 = true := checkDesubChildren_cons_of d1151_ok d1150_tl_ok
private def d1178 : DesubTree := (DR 0)
private theorem d1178_ok : checkDesubTree certSigmaS10Tbl st_590 (A0.setP 0 2) d1178 = true := rfl
private def d1150_l2 : List DesubTree := d1178 :: d1150_l3
private theorem d1150_l2_ok : checkDesubChildren certSigmaS10Tbl st_590 A0 0 F 2 d1150_l2 = true := checkDesubChildren_cons_of d1178_ok d1150_l3_ok
private def d1179 : DesubTree := (DR 0)
private theorem d1179_ok : checkDesubTree certSigmaS10Tbl st_590 (A0.setP 0 1) d1179 = true := rfl
private def d1150_l1 : List DesubTree := d1179 :: d1150_l2
private theorem d1150_l1_ok : checkDesubChildren certSigmaS10Tbl st_590 A0 0 F 1 d1150_l1 = true := checkDesubChildren_cons_of d1179_ok d1150_l2_ok
private def d1180 : DesubTree := (DR 0)
private theorem d1180_ok : checkDesubTree certSigmaS10Tbl st_590 (A0.setP 0 0) d1180 = true := rfl
private def d1150_l0 : List DesubTree := d1180 :: d1150_l1
private theorem d1150_l0_ok : checkDesubChildren certSigmaS10Tbl st_590 A0 0 F 0 d1150_l0 = true := checkDesubChildren_cons_of d1180_ok d1150_l1_ok
private def d1150 : DesubTree := BP 0 d1150_l0
private theorem d1150_ok : checkDesubTree certSigmaS10Tbl st_590 A0 d1150 = true := checkDesubTree_branchP_of rfl d1150_l0_ok
private theorem st_590_ok : ∃ st mv, certSigmaS10Tbl.get 590 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_590) (mv := MD d1150) rfl (checkSigmaMove_desub_of rfl d1150_ok)

private def st_591 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T]] [] [])] 7)
private def d1181_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1181_tl_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 7 d1181_tl = true := rfl
private def d1182_tl : List DesubTree := []
private theorem d1182_tl_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 9 d1182_tl = true := rfl
private def d1183_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1183_tl_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 7 d1183_tl = true := rfl
private def d1184_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 713 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 715 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d1184_tl_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 6 d1184_tl = true := rfl
private def d1185 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 709 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 711 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d1185_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 5) d1185 = true := rfl
private def d1184_l5 : List DesubTree := d1185 :: d1184_tl
private theorem d1184_l5_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 5 d1184_l5 = true := checkDesubChildren_cons_of d1185_ok d1184_tl_ok
private def d1186 : DesubTree := (DR 0)
private theorem d1186_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 4) d1186 = true := rfl
private def d1184_l4 : List DesubTree := d1186 :: d1184_l5
private theorem d1184_l4_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 4 d1184_l4 = true := checkDesubChildren_cons_of d1186_ok d1184_l5_ok
private def d1187 : DesubTree := (DR 0)
private theorem d1187_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 3) d1187 = true := rfl
private def d1184_l3 : List DesubTree := d1187 :: d1184_l4
private theorem d1184_l3_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 3 d1184_l3 = true := checkDesubChildren_cons_of d1187_ok d1184_l4_ok
private def d1188 : DesubTree := (DR 0)
private theorem d1188_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 2) d1188 = true := rfl
private def d1184_l2 : List DesubTree := d1188 :: d1184_l3
private theorem d1184_l2_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 2 d1184_l2 = true := checkDesubChildren_cons_of d1188_ok d1184_l3_ok
private def d1189 : DesubTree := (DR 0)
private theorem d1189_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 1) d1189 = true := rfl
private def d1184_l1 : List DesubTree := d1189 :: d1184_l2
private theorem d1184_l1_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 1 d1184_l1 = true := checkDesubChildren_cons_of d1189_ok d1184_l2_ok
private def d1190 : DesubTree := (DR 0)
private theorem d1190_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 0) d1190 = true := rfl
private def d1184_l0 : List DesubTree := d1190 :: d1184_l1
private theorem d1184_l0_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 0 d1184_l0 = true := checkDesubChildren_cons_of d1190_ok d1184_l1_ok
private def d1184 : DesubTree := BP 0 d1184_l0
private theorem d1184_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 6) d1184 = true := checkDesubTree_branchP_of rfl d1184_l0_ok
private def d1183_l6 : List DesubTree := d1184 :: d1183_tl
private theorem d1183_l6_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 6 d1183_l6 = true := checkDesubChildren_cons_of d1184_ok d1183_tl_ok
private def d1191 : DesubTree := (DL 4)
private theorem d1191_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 5) d1191 = true := rfl
private def d1183_l5 : List DesubTree := d1191 :: d1183_l6
private theorem d1183_l5_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 5 d1183_l5 = true := checkDesubChildren_cons_of d1191_ok d1183_l6_ok
private def d1192 : DesubTree := (DL 4)
private theorem d1192_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 4) d1192 = true := rfl
private def d1183_l4 : List DesubTree := d1192 :: d1183_l5
private theorem d1183_l4_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 4 d1183_l4 = true := checkDesubChildren_cons_of d1192_ok d1183_l5_ok
private def d1193 : DesubTree := (DL 4)
private theorem d1193_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 3) d1193 = true := rfl
private def d1183_l3 : List DesubTree := d1193 :: d1183_l4
private theorem d1183_l3_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 3 d1183_l3 = true := checkDesubChildren_cons_of d1193_ok d1183_l4_ok
private def d1194 : DesubTree := (DL 4)
private theorem d1194_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 2) d1194 = true := rfl
private def d1183_l2 : List DesubTree := d1194 :: d1183_l3
private theorem d1183_l2_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 2 d1183_l2 = true := checkDesubChildren_cons_of d1194_ok d1183_l3_ok
private def d1195 : DesubTree := (DL 4)
private theorem d1195_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 1) d1195 = true := rfl
private def d1183_l1 : List DesubTree := d1195 :: d1183_l2
private theorem d1183_l1_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 1 d1183_l1 = true := checkDesubChildren_cons_of d1195_ok d1183_l2_ok
private def d1196 : DesubTree := (DL 4)
private theorem d1196_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 8).setS 1 0) d1196 = true := rfl
private def d1183_l0 : List DesubTree := d1196 :: d1183_l1
private theorem d1183_l0_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) 1 T 0 d1183_l0 = true := checkDesubChildren_cons_of d1196_ok d1183_l1_ok
private def d1183 : DesubTree := BS 1 d1183_l0
private theorem d1183_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 8) d1183 = true := checkDesubTree_branchS_of rfl d1183_l0_ok
private def d1182_l8 : List DesubTree := d1183 :: d1182_tl
private theorem d1182_l8_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 8 d1182_l8 = true := checkDesubChildren_cons_of d1183_ok d1182_tl_ok
private def d1197 : DesubTree := (DG 3 1)
private theorem d1197_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 7) d1197 = true := rfl
private def d1182_l7 : List DesubTree := d1197 :: d1182_l8
private theorem d1182_l7_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 7 d1182_l7 = true := checkDesubChildren_cons_of d1197_ok d1182_l8_ok
private def d1198 : DesubTree := (DG 3 1)
private theorem d1198_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 6) d1198 = true := rfl
private def d1182_l6 : List DesubTree := d1198 :: d1182_l7
private theorem d1182_l6_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 6 d1182_l6 = true := checkDesubChildren_cons_of d1198_ok d1182_l7_ok
private def d1199_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1199_tl_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 7 d1199_tl = true := rfl
private def d1200_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 712 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 714 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d1200_tl_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 6 d1200_tl = true := rfl
private def d1201 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 708 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 710 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d1201_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 5) d1201 = true := rfl
private def d1200_l5 : List DesubTree := d1201 :: d1200_tl
private theorem d1200_l5_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 5 d1200_l5 = true := checkDesubChildren_cons_of d1201_ok d1200_tl_ok
private def d1202 : DesubTree := (DR 0)
private theorem d1202_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 4) d1202 = true := rfl
private def d1200_l4 : List DesubTree := d1202 :: d1200_l5
private theorem d1200_l4_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 4 d1200_l4 = true := checkDesubChildren_cons_of d1202_ok d1200_l5_ok
private def d1203 : DesubTree := (DR 0)
private theorem d1203_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 3) d1203 = true := rfl
private def d1200_l3 : List DesubTree := d1203 :: d1200_l4
private theorem d1200_l3_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 3 d1200_l3 = true := checkDesubChildren_cons_of d1203_ok d1200_l4_ok
private def d1204 : DesubTree := (DR 0)
private theorem d1204_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 2) d1204 = true := rfl
private def d1200_l2 : List DesubTree := d1204 :: d1200_l3
private theorem d1200_l2_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 2 d1200_l2 = true := checkDesubChildren_cons_of d1204_ok d1200_l3_ok
private def d1205 : DesubTree := (DR 0)
private theorem d1205_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 1) d1205 = true := rfl
private def d1200_l1 : List DesubTree := d1205 :: d1200_l2
private theorem d1200_l1_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 1 d1200_l1 = true := checkDesubChildren_cons_of d1205_ok d1200_l2_ok
private def d1206 : DesubTree := (DR 0)
private theorem d1206_ok : checkDesubTree certSigmaS10Tbl st_591 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 0) d1206 = true := rfl
private def d1200_l0 : List DesubTree := d1206 :: d1200_l1
private theorem d1200_l0_ok : checkDesubChildren certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 0 d1200_l0 = true := checkDesubChildren_cons_of d1206_ok d1200_l1_ok
private def d1200 : DesubTree := BP 0 d1200_l0
private theorem d1200_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 6) d1200 = true := checkDesubTree_branchP_of rfl d1200_l0_ok
private def d1199_l6 : List DesubTree := d1200 :: d1199_tl
private theorem d1199_l6_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 6 d1199_l6 = true := checkDesubChildren_cons_of d1200_ok d1199_tl_ok
private def d1207 : DesubTree := (DL 4)
private theorem d1207_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 5) d1207 = true := rfl
private def d1199_l5 : List DesubTree := d1207 :: d1199_l6
private theorem d1199_l5_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 5 d1199_l5 = true := checkDesubChildren_cons_of d1207_ok d1199_l6_ok
private def d1208 : DesubTree := (DL 4)
private theorem d1208_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 4) d1208 = true := rfl
private def d1199_l4 : List DesubTree := d1208 :: d1199_l5
private theorem d1199_l4_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 4 d1199_l4 = true := checkDesubChildren_cons_of d1208_ok d1199_l5_ok
private def d1209 : DesubTree := (DL 4)
private theorem d1209_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 3) d1209 = true := rfl
private def d1199_l3 : List DesubTree := d1209 :: d1199_l4
private theorem d1199_l3_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 3 d1199_l3 = true := checkDesubChildren_cons_of d1209_ok d1199_l4_ok
private def d1210 : DesubTree := (DL 4)
private theorem d1210_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 2) d1210 = true := rfl
private def d1199_l2 : List DesubTree := d1210 :: d1199_l3
private theorem d1199_l2_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 2 d1199_l2 = true := checkDesubChildren_cons_of d1210_ok d1199_l3_ok
private def d1211 : DesubTree := (DL 4)
private theorem d1211_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 1) d1211 = true := rfl
private def d1199_l1 : List DesubTree := d1211 :: d1199_l2
private theorem d1199_l1_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 1 d1199_l1 = true := checkDesubChildren_cons_of d1211_ok d1199_l2_ok
private def d1212 : DesubTree := (DL 4)
private theorem d1212_ok : checkDesubTree certSigmaS10Tbl st_591 (((A0.setS 0 6).setP 2 5).setS 1 0) d1212 = true := rfl
private def d1199_l0 : List DesubTree := d1212 :: d1199_l1
private theorem d1199_l0_ok : checkDesubChildren certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) 1 T 0 d1199_l0 = true := checkDesubChildren_cons_of d1212_ok d1199_l1_ok
private def d1199 : DesubTree := BS 1 d1199_l0
private theorem d1199_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 5) d1199 = true := checkDesubTree_branchS_of rfl d1199_l0_ok
private def d1182_l5 : List DesubTree := d1199 :: d1182_l6
private theorem d1182_l5_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 5 d1182_l5 = true := checkDesubChildren_cons_of d1199_ok d1182_l6_ok
private def d1213 : DesubTree := (DG 3 1)
private theorem d1213_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 4) d1213 = true := rfl
private def d1182_l4 : List DesubTree := d1213 :: d1182_l5
private theorem d1182_l4_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 4 d1182_l4 = true := checkDesubChildren_cons_of d1213_ok d1182_l5_ok
private def d1214 : DesubTree := (DG 3 1)
private theorem d1214_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 3) d1214 = true := rfl
private def d1182_l3 : List DesubTree := d1214 :: d1182_l4
private theorem d1182_l3_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 3 d1182_l3 = true := checkDesubChildren_cons_of d1214_ok d1182_l4_ok
private def d1215 : DesubTree := (DG 3 1)
private theorem d1215_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 2) d1215 = true := rfl
private def d1182_l2 : List DesubTree := d1215 :: d1182_l3
private theorem d1182_l2_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 2 d1182_l2 = true := checkDesubChildren_cons_of d1215_ok d1182_l3_ok
private def d1216 : DesubTree := (DG 3 1)
private theorem d1216_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 1) d1216 = true := rfl
private def d1182_l1 : List DesubTree := d1216 :: d1182_l2
private theorem d1182_l1_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 1 d1182_l1 = true := checkDesubChildren_cons_of d1216_ok d1182_l2_ok
private def d1217 : DesubTree := (DG 3 1)
private theorem d1217_ok : checkDesubTree certSigmaS10Tbl st_591 ((A0.setS 0 6).setP 2 0) d1217 = true := rfl
private def d1182_l0 : List DesubTree := d1217 :: d1182_l1
private theorem d1182_l0_ok : checkDesubChildren certSigmaS10Tbl st_591 (A0.setS 0 6) 2 F 0 d1182_l0 = true := checkDesubChildren_cons_of d1217_ok d1182_l1_ok
private def d1182 : DesubTree := BP 2 d1182_l0
private theorem d1182_ok : checkDesubTree certSigmaS10Tbl st_591 (A0.setS 0 6) d1182 = true := checkDesubTree_branchP_of rfl d1182_l0_ok
private def d1181_l6 : List DesubTree := d1182 :: d1181_tl
private theorem d1181_l6_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 6 d1181_l6 = true := checkDesubChildren_cons_of d1182_ok d1181_tl_ok
private def d1218 : DesubTree := (DL 0)
private theorem d1218_ok : checkDesubTree certSigmaS10Tbl st_591 (A0.setS 0 5) d1218 = true := rfl
private def d1181_l5 : List DesubTree := d1218 :: d1181_l6
private theorem d1181_l5_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 5 d1181_l5 = true := checkDesubChildren_cons_of d1218_ok d1181_l6_ok
private def d1219 : DesubTree := (DL 0)
private theorem d1219_ok : checkDesubTree certSigmaS10Tbl st_591 (A0.setS 0 4) d1219 = true := rfl
private def d1181_l4 : List DesubTree := d1219 :: d1181_l5
private theorem d1181_l4_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 4 d1181_l4 = true := checkDesubChildren_cons_of d1219_ok d1181_l5_ok
private def d1220 : DesubTree := (DL 0)
private theorem d1220_ok : checkDesubTree certSigmaS10Tbl st_591 (A0.setS 0 3) d1220 = true := rfl
private def d1181_l3 : List DesubTree := d1220 :: d1181_l4
private theorem d1181_l3_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 3 d1181_l3 = true := checkDesubChildren_cons_of d1220_ok d1181_l4_ok
private def d1221 : DesubTree := (DL 0)
private theorem d1221_ok : checkDesubTree certSigmaS10Tbl st_591 (A0.setS 0 2) d1221 = true := rfl
private def d1181_l2 : List DesubTree := d1221 :: d1181_l3
private theorem d1181_l2_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 2 d1181_l2 = true := checkDesubChildren_cons_of d1221_ok d1181_l3_ok
private def d1222 : DesubTree := (DL 0)
private theorem d1222_ok : checkDesubTree certSigmaS10Tbl st_591 (A0.setS 0 1) d1222 = true := rfl
private def d1181_l1 : List DesubTree := d1222 :: d1181_l2
private theorem d1181_l1_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 1 d1181_l1 = true := checkDesubChildren_cons_of d1222_ok d1181_l2_ok
private def d1223 : DesubTree := (DL 0)
private theorem d1223_ok : checkDesubTree certSigmaS10Tbl st_591 (A0.setS 0 0) d1223 = true := rfl
private def d1181_l0 : List DesubTree := d1223 :: d1181_l1
private theorem d1181_l0_ok : checkDesubChildren certSigmaS10Tbl st_591 A0 0 T 0 d1181_l0 = true := checkDesubChildren_cons_of d1223_ok d1181_l1_ok
private def d1181 : DesubTree := BS 0 d1181_l0
private theorem d1181_ok : checkDesubTree certSigmaS10Tbl st_591 A0 d1181 = true := checkDesubTree_branchS_of rfl d1181_l0_ok
private theorem st_591_ok : ∃ st mv, certSigmaS10Tbl.get 591 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_591) (mv := MD d1181) rfl (checkSigmaMove_desub_of rfl d1181_ok)

private def st_592 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d1224_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1224_tl_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 7 d1224_tl = true := rfl
private def d1225_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 718 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 719 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d1225_tl_ok : checkDesubChildren certSigmaS10Tbl st_592 (A0.setS 0 6) 0 F 6 d1225_tl = true := rfl
private def d1226 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 716 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 717 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d1226_ok : checkDesubTree certSigmaS10Tbl st_592 ((A0.setS 0 6).setP 0 5) d1226 = true := rfl
private def d1225_l5 : List DesubTree := d1226 :: d1225_tl
private theorem d1225_l5_ok : checkDesubChildren certSigmaS10Tbl st_592 (A0.setS 0 6) 0 F 5 d1225_l5 = true := checkDesubChildren_cons_of d1226_ok d1225_tl_ok
private def d1227 : DesubTree := (DR 0)
private theorem d1227_ok : checkDesubTree certSigmaS10Tbl st_592 ((A0.setS 0 6).setP 0 4) d1227 = true := rfl
private def d1225_l4 : List DesubTree := d1227 :: d1225_l5
private theorem d1225_l4_ok : checkDesubChildren certSigmaS10Tbl st_592 (A0.setS 0 6) 0 F 4 d1225_l4 = true := checkDesubChildren_cons_of d1227_ok d1225_l5_ok
private def d1228 : DesubTree := (DR 0)
private theorem d1228_ok : checkDesubTree certSigmaS10Tbl st_592 ((A0.setS 0 6).setP 0 3) d1228 = true := rfl
private def d1225_l3 : List DesubTree := d1228 :: d1225_l4
private theorem d1225_l3_ok : checkDesubChildren certSigmaS10Tbl st_592 (A0.setS 0 6) 0 F 3 d1225_l3 = true := checkDesubChildren_cons_of d1228_ok d1225_l4_ok
private def d1229 : DesubTree := (DR 0)
private theorem d1229_ok : checkDesubTree certSigmaS10Tbl st_592 ((A0.setS 0 6).setP 0 2) d1229 = true := rfl
private def d1225_l2 : List DesubTree := d1229 :: d1225_l3
private theorem d1225_l2_ok : checkDesubChildren certSigmaS10Tbl st_592 (A0.setS 0 6) 0 F 2 d1225_l2 = true := checkDesubChildren_cons_of d1229_ok d1225_l3_ok
private def d1230 : DesubTree := (DR 0)
private theorem d1230_ok : checkDesubTree certSigmaS10Tbl st_592 ((A0.setS 0 6).setP 0 1) d1230 = true := rfl
private def d1225_l1 : List DesubTree := d1230 :: d1225_l2
private theorem d1225_l1_ok : checkDesubChildren certSigmaS10Tbl st_592 (A0.setS 0 6) 0 F 1 d1225_l1 = true := checkDesubChildren_cons_of d1230_ok d1225_l2_ok
private def d1231 : DesubTree := (DR 0)
private theorem d1231_ok : checkDesubTree certSigmaS10Tbl st_592 ((A0.setS 0 6).setP 0 0) d1231 = true := rfl
private def d1225_l0 : List DesubTree := d1231 :: d1225_l1
private theorem d1225_l0_ok : checkDesubChildren certSigmaS10Tbl st_592 (A0.setS 0 6) 0 F 0 d1225_l0 = true := checkDesubChildren_cons_of d1231_ok d1225_l1_ok
private def d1225 : DesubTree := BP 0 d1225_l0
private theorem d1225_ok : checkDesubTree certSigmaS10Tbl st_592 (A0.setS 0 6) d1225 = true := checkDesubTree_branchP_of rfl d1225_l0_ok
private def d1224_l6 : List DesubTree := d1225 :: d1224_tl
private theorem d1224_l6_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 6 d1224_l6 = true := checkDesubChildren_cons_of d1225_ok d1224_tl_ok
private def d1232 : DesubTree := (DL 0)
private theorem d1232_ok : checkDesubTree certSigmaS10Tbl st_592 (A0.setS 0 5) d1232 = true := rfl
private def d1224_l5 : List DesubTree := d1232 :: d1224_l6
private theorem d1224_l5_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 5 d1224_l5 = true := checkDesubChildren_cons_of d1232_ok d1224_l6_ok
private def d1233 : DesubTree := (DL 0)
private theorem d1233_ok : checkDesubTree certSigmaS10Tbl st_592 (A0.setS 0 4) d1233 = true := rfl
private def d1224_l4 : List DesubTree := d1233 :: d1224_l5
private theorem d1224_l4_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 4 d1224_l4 = true := checkDesubChildren_cons_of d1233_ok d1224_l5_ok
private def d1234 : DesubTree := (DL 0)
private theorem d1234_ok : checkDesubTree certSigmaS10Tbl st_592 (A0.setS 0 3) d1234 = true := rfl
private def d1224_l3 : List DesubTree := d1234 :: d1224_l4
private theorem d1224_l3_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 3 d1224_l3 = true := checkDesubChildren_cons_of d1234_ok d1224_l4_ok
private def d1235 : DesubTree := (DL 0)
private theorem d1235_ok : checkDesubTree certSigmaS10Tbl st_592 (A0.setS 0 2) d1235 = true := rfl
private def d1224_l2 : List DesubTree := d1235 :: d1224_l3
private theorem d1224_l2_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 2 d1224_l2 = true := checkDesubChildren_cons_of d1235_ok d1224_l3_ok
private def d1236 : DesubTree := (DL 0)
private theorem d1236_ok : checkDesubTree certSigmaS10Tbl st_592 (A0.setS 0 1) d1236 = true := rfl
private def d1224_l1 : List DesubTree := d1236 :: d1224_l2
private theorem d1224_l1_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 1 d1224_l1 = true := checkDesubChildren_cons_of d1236_ok d1224_l2_ok
private def d1237 : DesubTree := (DL 0)
private theorem d1237_ok : checkDesubTree certSigmaS10Tbl st_592 (A0.setS 0 0) d1237 = true := rfl
private def d1224_l0 : List DesubTree := d1237 :: d1224_l1
private theorem d1224_l0_ok : checkDesubChildren certSigmaS10Tbl st_592 A0 0 T 0 d1224_l0 = true := checkDesubChildren_cons_of d1237_ok d1224_l1_ok
private def d1224 : DesubTree := BS 0 d1224_l0
private theorem d1224_ok : checkDesubTree certSigmaS10Tbl st_592 A0 d1224 = true := checkDesubTree_branchS_of rfl d1224_l0_ok
private theorem st_592_ok : ∃ st mv, certSigmaS10Tbl.get 592 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_592) (mv := MD d1224) rfl (checkSigmaMove_desub_of rfl d1224_ok)

private def st_593 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [])] 7)
private def d1238_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1238_tl_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 7 d1238_tl = true := rfl
private def d1239_tl : List DesubTree := []
private theorem d1239_tl_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 9 d1239_tl = true := rfl
private def d1240_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DN (SW 720 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1240_tl_ok : checkDesubChildren certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 8) 1 T 0 d1240_tl = true := rfl
private def d1240 : DesubTree := BS 1 d1240_tl
private theorem d1240_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 8) d1240 = true := checkDesubTree_branchS_of rfl d1240_tl_ok
private def d1239_l8 : List DesubTree := d1240 :: d1239_tl
private theorem d1239_l8_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 8 d1239_l8 = true := checkDesubChildren_cons_of d1240_ok d1239_tl_ok
private def d1241 : DesubTree := (DG 3 1)
private theorem d1241_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 7) d1241 = true := rfl
private def d1239_l7 : List DesubTree := d1241 :: d1239_l8
private theorem d1239_l7_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 7 d1239_l7 = true := checkDesubChildren_cons_of d1241_ok d1239_l8_ok
private def d1242 : DesubTree := (DG 3 1)
private theorem d1242_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 6) d1242 = true := rfl
private def d1239_l6 : List DesubTree := d1242 :: d1239_l7
private theorem d1239_l6_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 6 d1239_l6 = true := checkDesubChildren_cons_of d1242_ok d1239_l7_ok
private def d1243 : DesubTree := (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d1243_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 5) d1243 = true := rfl
private def d1239_l5 : List DesubTree := d1243 :: d1239_l6
private theorem d1239_l5_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 5 d1239_l5 = true := checkDesubChildren_cons_of d1243_ok d1239_l6_ok
private def d1244 : DesubTree := (DG 3 1)
private theorem d1244_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 4) d1244 = true := rfl
private def d1239_l4 : List DesubTree := d1244 :: d1239_l5
private theorem d1239_l4_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 4 d1239_l4 = true := checkDesubChildren_cons_of d1244_ok d1239_l5_ok
private def d1245 : DesubTree := (DG 3 1)
private theorem d1245_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 3) d1245 = true := rfl
private def d1239_l3 : List DesubTree := d1245 :: d1239_l4
private theorem d1239_l3_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 3 d1239_l3 = true := checkDesubChildren_cons_of d1245_ok d1239_l4_ok
private def d1246 : DesubTree := (DG 3 1)
private theorem d1246_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 2) d1246 = true := rfl
private def d1239_l2 : List DesubTree := d1246 :: d1239_l3
private theorem d1239_l2_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 2 d1239_l2 = true := checkDesubChildren_cons_of d1246_ok d1239_l3_ok
private def d1247 : DesubTree := (DG 3 1)
private theorem d1247_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 1) d1247 = true := rfl
private def d1239_l1 : List DesubTree := d1247 :: d1239_l2
private theorem d1239_l1_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 1 d1239_l1 = true := checkDesubChildren_cons_of d1247_ok d1239_l2_ok
private def d1248 : DesubTree := (DG 3 1)
private theorem d1248_ok : checkDesubTree certSigmaS10Tbl st_593 ((A0.setS 0 6).setP 2 0) d1248 = true := rfl
private def d1239_l0 : List DesubTree := d1248 :: d1239_l1
private theorem d1239_l0_ok : checkDesubChildren certSigmaS10Tbl st_593 (A0.setS 0 6) 2 F 0 d1239_l0 = true := checkDesubChildren_cons_of d1248_ok d1239_l1_ok
private def d1239 : DesubTree := BP 2 d1239_l0
private theorem d1239_ok : checkDesubTree certSigmaS10Tbl st_593 (A0.setS 0 6) d1239 = true := checkDesubTree_branchP_of rfl d1239_l0_ok
private def d1238_l6 : List DesubTree := d1239 :: d1238_tl
private theorem d1238_l6_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 6 d1238_l6 = true := checkDesubChildren_cons_of d1239_ok d1238_tl_ok
private def d1249 : DesubTree := (DL 0)
private theorem d1249_ok : checkDesubTree certSigmaS10Tbl st_593 (A0.setS 0 5) d1249 = true := rfl
private def d1238_l5 : List DesubTree := d1249 :: d1238_l6
private theorem d1238_l5_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 5 d1238_l5 = true := checkDesubChildren_cons_of d1249_ok d1238_l6_ok
private def d1250 : DesubTree := (DL 0)
private theorem d1250_ok : checkDesubTree certSigmaS10Tbl st_593 (A0.setS 0 4) d1250 = true := rfl
private def d1238_l4 : List DesubTree := d1250 :: d1238_l5
private theorem d1238_l4_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 4 d1238_l4 = true := checkDesubChildren_cons_of d1250_ok d1238_l5_ok
private def d1251 : DesubTree := (DL 0)
private theorem d1251_ok : checkDesubTree certSigmaS10Tbl st_593 (A0.setS 0 3) d1251 = true := rfl
private def d1238_l3 : List DesubTree := d1251 :: d1238_l4
private theorem d1238_l3_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 3 d1238_l3 = true := checkDesubChildren_cons_of d1251_ok d1238_l4_ok
private def d1252 : DesubTree := (DL 0)
private theorem d1252_ok : checkDesubTree certSigmaS10Tbl st_593 (A0.setS 0 2) d1252 = true := rfl
private def d1238_l2 : List DesubTree := d1252 :: d1238_l3
private theorem d1238_l2_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 2 d1238_l2 = true := checkDesubChildren_cons_of d1252_ok d1238_l3_ok
private def d1253 : DesubTree := (DL 0)
private theorem d1253_ok : checkDesubTree certSigmaS10Tbl st_593 (A0.setS 0 1) d1253 = true := rfl
private def d1238_l1 : List DesubTree := d1253 :: d1238_l2
private theorem d1238_l1_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 1 d1238_l1 = true := checkDesubChildren_cons_of d1253_ok d1238_l2_ok
private def d1254 : DesubTree := (DL 0)
private theorem d1254_ok : checkDesubTree certSigmaS10Tbl st_593 (A0.setS 0 0) d1254 = true := rfl
private def d1238_l0 : List DesubTree := d1254 :: d1238_l1
private theorem d1238_l0_ok : checkDesubChildren certSigmaS10Tbl st_593 A0 0 T 0 d1238_l0 = true := checkDesubChildren_cons_of d1254_ok d1238_l1_ok
private def d1238 : DesubTree := BS 0 d1238_l0
private theorem d1238_ok : checkDesubTree certSigmaS10Tbl st_593 A0 d1238 = true := checkDesubTree_branchS_of rfl d1238_l0_ok
private theorem st_593_ok : ∃ st mv, certSigmaS10Tbl.get 593 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_593) (mv := MD d1238) rfl (checkSigmaMove_desub_of rfl d1238_ok)

private def st_594 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d1255_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DN (SW 721 1 0 0 0 [4,6,7,5,0,3,1,2]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1255_tl_ok : checkDesubChildren certSigmaS10Tbl st_594 A0 0 T 0 d1255_tl = true := rfl
private def d1255 : DesubTree := BS 0 d1255_tl
private theorem d1255_ok : checkDesubTree certSigmaS10Tbl st_594 A0 d1255 = true := checkDesubTree_branchS_of rfl d1255_tl_ok
private theorem st_594_ok : ∃ st mv, certSigmaS10Tbl.get 594 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_594) (mv := MD d1255) rfl (checkSigmaMove_desub_of rfl d1255_ok)

theorem sigmaS10P8_ok :
    ∀ i, 504 ≤ i → i < 595 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 550
  · 
    by_cases h1 : i < 527
    · 
      by_cases h2 : i < 515
      · 
        by_cases h3 : i < 509
        · 
          by_cases h4 : i < 506
          · 
            by_cases h5 : i < 505
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 505; omega)
            · exact (by omega : 505 = i) ▸ st_505_ok
          · 
            by_cases h6 : i < 507
            · exact (by omega : 506 = i) ▸ st_506_ok
            · 
              by_cases h7 : i < 508
              · exact (by omega : 507 = i) ▸ st_507_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 509; omega)
        · 
          by_cases h8 : i < 512
          · 
            by_cases h9 : i < 510
            · exact (by omega : 509 = i) ▸ st_509_ok
            · 
              by_cases h10 : i < 511
              · exact (by omega : 510 = i) ▸ st_510_ok
              · exact (by omega : 511 = i) ▸ st_511_ok
          · 
            by_cases h11 : i < 513
            · exact (by omega : 512 = i) ▸ st_512_ok
            · 
              by_cases h12 : i < 514
              · exact (by omega : 513 = i) ▸ st_513_ok
              · exact (by omega : 514 = i) ▸ st_514_ok
      · 
        by_cases h13 : i < 520
        · 
          by_cases h14 : i < 517
          · 
            by_cases h15 : i < 516
            · exact (by omega : 515 = i) ▸ st_515_ok
            · exact (by omega : 516 = i) ▸ st_516_ok
          · 
            by_cases h16 : i < 518
            · exact (by omega : 517 = i) ▸ st_517_ok
            · 
              by_cases h17 : i < 519
              · exact (by omega : 518 = i) ▸ st_518_ok
              · exact (by omega : 519 = i) ▸ st_519_ok
        · 
          by_cases h18 : i < 523
          · 
            by_cases h19 : i < 521
            · exact (by omega : 520 = i) ▸ st_520_ok
            · 
              by_cases h20 : i < 522
              · exact (by omega : 521 = i) ▸ st_521_ok
              · exact (by omega : 522 = i) ▸ st_522_ok
          · 
            by_cases h21 : i < 525
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 525; omega)
            · 
              by_cases h22 : i < 526
              · exact (by omega : 525 = i) ▸ st_525_ok
              · exact (by omega : 526 = i) ▸ st_526_ok
    · 
      by_cases h23 : i < 539
      · 
        by_cases h24 : i < 533
        · 
          by_cases h25 : i < 530
          · 
            by_cases h26 : i < 529
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 529; omega)
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 530; omega)
          · 
            by_cases h27 : i < 531
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 531; omega)
            · 
              by_cases h28 : i < 532
              · exact (by omega : 531 = i) ▸ st_531_ok
              · exact (by omega : 532 = i) ▸ st_532_ok
        · 
          by_cases h29 : i < 536
          · 
            by_cases h30 : i < 534
            · exact (by omega : 533 = i) ▸ st_533_ok
            · 
              by_cases h31 : i < 535
              · exact (by omega : 534 = i) ▸ st_534_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 536; omega)
          · 
            by_cases h32 : i < 537
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 537; omega)
            · 
              by_cases h33 : i < 538
              · exact (by omega : 537 = i) ▸ st_537_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 539; omega)
      · 
        by_cases h34 : i < 544
        · 
          by_cases h35 : i < 541
          · 
            by_cases h36 : i < 540
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 540; omega)
            · exact (by omega : 540 = i) ▸ st_540_ok
          · 
            by_cases h37 : i < 542
            · exact (by omega : 541 = i) ▸ st_541_ok
            · 
              by_cases h38 : i < 543
              · exact (by omega : 542 = i) ▸ st_542_ok
              · exact (by omega : 543 = i) ▸ st_543_ok
        · 
          by_cases h39 : i < 547
          · 
            by_cases h40 : i < 545
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 545; omega)
            · 
              by_cases h41 : i < 546
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 546; omega)
              · exact (by omega : 546 = i) ▸ st_546_ok
          · 
            by_cases h42 : i < 548
            · exact (by omega : 547 = i) ▸ st_547_ok
            · 
              by_cases h43 : i < 549
              · exact (by omega : 548 = i) ▸ st_548_ok
              · exact (by omega : 549 = i) ▸ st_549_ok
  · 
    by_cases h44 : i < 573
    · 
      by_cases h45 : i < 562
      · 
        by_cases h46 : i < 556
        · 
          by_cases h47 : i < 552
          · 
            by_cases h48 : i < 551
            · exact (by omega : 550 = i) ▸ st_550_ok
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 552; omega)
          · 
            by_cases h49 : i < 553
            · exact (by omega : 552 = i) ▸ st_552_ok
            · 
              by_cases h50 : i < 554
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 554; omega)
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 556; omega)
        · 
          by_cases h51 : i < 559
          · 
            by_cases h52 : i < 557
            · exact (by omega : 556 = i) ▸ st_556_ok
            · 
              by_cases h53 : i < 558
              · exact (by omega : 557 = i) ▸ st_557_ok
              · exact (by omega : 558 = i) ▸ st_558_ok
          · 
            by_cases h54 : i < 560
            · exact (by omega : 559 = i) ▸ st_559_ok
            · 
              by_cases h55 : i < 561
              · exact (by omega : 560 = i) ▸ st_560_ok
              · exact (by omega : 561 = i) ▸ st_561_ok
      · 
        by_cases h56 : i < 567
        · 
          by_cases h57 : i < 564
          · 
            by_cases h58 : i < 563
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 563; omega)
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 564; omega)
          · 
            by_cases h59 : i < 565
            · exact (by omega : 564 = i) ▸ st_564_ok
            · 
              by_cases h60 : i < 566
              · exact (by omega : 565 = i) ▸ st_565_ok
              · exact (by omega : 566 = i) ▸ st_566_ok
        · 
          by_cases h61 : i < 570
          · 
            by_cases h62 : i < 568
            · exact (by omega : 567 = i) ▸ st_567_ok
            · 
              by_cases h63 : i < 569
              · exact (by omega : 568 = i) ▸ st_568_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 570; omega)
          · 
            by_cases h64 : i < 571
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 571; omega)
            · 
              by_cases h65 : i < 572
              · exact (by omega : 571 = i) ▸ st_571_ok
              · exact (by omega : 572 = i) ▸ st_572_ok
    · 
      by_cases h66 : i < 584
      · 
        by_cases h67 : i < 578
        · 
          by_cases h68 : i < 575
          · 
            by_cases h69 : i < 574
            · exact (by omega : 573 = i) ▸ st_573_ok
            · exact (by omega : 574 = i) ▸ st_574_ok
          · 
            by_cases h70 : i < 576
            · exact (by omega : 575 = i) ▸ st_575_ok
            · 
              by_cases h71 : i < 577
              · exact (by omega : 576 = i) ▸ st_576_ok
              · exact (by omega : 577 = i) ▸ st_577_ok
        · 
          by_cases h72 : i < 581
          · 
            by_cases h73 : i < 579
            · exact (by omega : 578 = i) ▸ st_578_ok
            · 
              by_cases h74 : i < 580
              · exact (by omega : 579 = i) ▸ st_579_ok
              · exact (by omega : 580 = i) ▸ st_580_ok
          · 
            by_cases h75 : i < 582
            · exact (by omega : 581 = i) ▸ st_581_ok
            · 
              by_cases h76 : i < 583
              · exact (by omega : 582 = i) ▸ st_582_ok
              · exact (by omega : 583 = i) ▸ st_583_ok
      · 
        by_cases h77 : i < 589
        · 
          by_cases h78 : i < 586
          · 
            by_cases h79 : i < 585
            · exact (by omega : 584 = i) ▸ st_584_ok
            · exact (by omega : 585 = i) ▸ st_585_ok
          · 
            by_cases h80 : i < 587
            · exact (by omega : 586 = i) ▸ st_586_ok
            · 
              by_cases h81 : i < 588
              · exact (by omega : 587 = i) ▸ st_587_ok
              · exact (by omega : 588 = i) ▸ st_588_ok
        · 
          by_cases h82 : i < 592
          · 
            by_cases h83 : i < 590
            · exact (by omega : 589 = i) ▸ st_589_ok
            · 
              by_cases h84 : i < 591
              · exact (by omega : 590 = i) ▸ st_590_ok
              · exact (by omega : 591 = i) ▸ st_591_ok
          · 
            by_cases h85 : i < 593
            · exact (by omega : 592 = i) ▸ st_592_ok
            · 
              by_cases h86 : i < 594
              · exact (by omega : 593 = i) ▸ st_593_ok
              · exact (by omega : 594 = i) ▸ st_594_ok

end SigmaS10P8

end XYXAvoid
