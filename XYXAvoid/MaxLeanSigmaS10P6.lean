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
# Pure-Kernel `W_sigma` Verification Part 6 for `S10` (states 480..502)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P6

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

private def st_480 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [])] 1)
private def h2 : HereWit := (DF 7)
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_480 2 [F] h2 = true := rfl
private def h4 : HereWit := (DF 7)
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_480 2 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F,F,F] t5 = true := rfl
private def h7 : HereWit := (DF 7)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_480 2 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F,T,F,F] t8 = true := rfl
private def h10 : HereWit := (DF 7)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_480 2 [T,T,F,F] h10 = true := rfl
private def h12 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h12_ok : checkHereWit certSigmaS10Tbl st_480 2 [F,T,T,F,F] h12 = true := rfl
private def t13 : ShortTree := (PR 7 0)
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F,F,T,T,F,F] t13 = true := rfl
private def h15 : HereWit := (DF 7)
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_480 2 [T,F,T,T,F,F] h15 = true := rfl
private def h17 : HereWit := (DF 7)
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_480 2 [F,T,F,T,T,F,F] h17 = true := rfl
private def t18 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SL (DF 7))) PF)))
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F,F,T,F,T,T,F,F] t18 = true := rfl
private def t19 : ShortTree := PF
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T,F,T,F,T,T,F,F] t19 = true := rfl
private def t16 : ShortTree := SN (some h17) t18 t19
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F,T,F,T,T,F,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t19_ok
private def t20 : ShortTree := PF
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T,T,F,T,T,F,F] t20 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t20
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T,F,T,T,F,F] t14 = true := checkShortTree_node_of h15_ok t16_ok t20_ok
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F,T,T,F,F] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t21 : ShortTree := PF
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T,T,T,F,F] t21 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t21
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T,T,F,F] t9 = true := checkShortTree_node_of h10_ok t11_ok t21_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def t22 : ShortTree := (PR 7 0)
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T,F] t22 = true := rfl
private def t1 : ShortTree := SN (some h2) t3 t22
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_480 2 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t22_ok
private def t23 : ShortTree := (PR 7 0)
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_480 2 F [T] t23 = true := rfl
private def t0 : ShortTree := SN none t1 t23
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_480 2 F [] t0 = true := checkShortTree_node_of rfl t1_ok t23_ok
private theorem st_480_ok : ∃ st mv, certSigmaS10Tbl.get 480 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_480) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_481 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F]] [] [])] 1)
private def t25 : ShortTree := (PL 7 0)
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_481 2 T [F] t25 = true := rfl
private def h27 : HereWit := (DF 7)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_481 2 [T] h27 = true := rfl
private def t28 : ShortTree := (PL 7 0)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,F] t28 = true := rfl
private def h30 : HereWit := (DF 7)
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_481 2 [T,T] h30 = true := rfl
private def h32 : HereWit := (DF 7)
private theorem h32_ok : checkHereWit certSigmaS10Tbl st_481 2 [T,T,F] h32 = true := rfl
private def h34 : HereWit := (DF 7)
private theorem h34_ok : checkHereWit certSigmaS10Tbl st_481 2 [T,T,F,F] h34 = true := rfl
private def t35 : ShortTree := PF
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,F,F,F] t35 = true := rfl
private def h37 : HereWit := (DF 7)
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_481 2 [T,T,F,F,T] h37 = true := rfl
private def t38 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) PF (SN (some (DF 7)) PF (SL (DF 7)))) PF) PF)))
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,F,F,T,F] t38 = true := rfl
private def t39 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,F,F,T,T] t39 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t39
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,F,F,T] t36 = true := checkShortTree_node_of h37_ok t38_ok t39_ok
private def t33 : ShortTree := SN (some h34) t35 t36
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,F,F] t33 = true := checkShortTree_node_of h34_ok t35_ok t36_ok
private def t40 : ShortTree := PF
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,F,T] t40 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t40
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t40_ok
private def t41 : ShortTree := PF
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T,T] t41 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t41
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T,T] t29 = true := checkShortTree_node_of h30_ok t31_ok t41_ok
private def t26 : ShortTree := SN (some h27) t28 t29
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_481 2 T [T] t26 = true := checkShortTree_node_of h27_ok t28_ok t29_ok
private def t24 : ShortTree := SN none t25 t26
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_481 2 T [] t24 = true := checkShortTree_node_of rfl t25_ok t26_ok
private theorem st_481_ok : ∃ st mv, certSigmaS10Tbl.get 481 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_481) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t24) rfl (checkSigmaMove_freeze_of rfl rfl t24_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 482 sl0 = true := rfl

private def st_483 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [] [])] 1)
private def t43 : ShortTree := (PL 7 0)
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_483 2 T [F] t43 = true := rfl
private def h45 : HereWit := (DF 7)
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_483 2 [T] h45 = true := rfl
private def h47 : HereWit := (DF 7)
private theorem h47_ok : checkHereWit certSigmaS10Tbl st_483 2 [T,F] h47 = true := rfl
private def h49 : HereWit := (DF 7)
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_483 2 [T,F,F] h49 = true := rfl
private def t50 : ShortTree := PF
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,F,F] t50 = true := rfl
private def h52 : HereWit := (DF 7)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_483 2 [T,F,F,T] h52 = true := rfl
private def h54 : HereWit := (DF 7)
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_483 2 [T,F,F,T,F] h54 = true := rfl
private def t55 : ShortTree := (PL 7 0)
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,F,T,F,F] t55 = true := rfl
private def t56 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,F,T,F,T] t56 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,F,T,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def t57 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,F,T,T] t57 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t57
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,F,T] t51 = true := checkShortTree_node_of h52_ok t53_ok t57_ok
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,F] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t58 : ShortTree := (PL 7 0)
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F,T] t58 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t58
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,F] t46 = true := checkShortTree_node_of h47_ok t48_ok t58_ok
private def t59 : ShortTree := (PL 7 0)
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T,T] t59 = true := rfl
private def t44 : ShortTree := SN (some h45) t46 t59
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_483 2 T [T] t44 = true := checkShortTree_node_of h45_ok t46_ok t59_ok
private def t42 : ShortTree := SN none t43 t44
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_483 2 T [] t42 = true := checkShortTree_node_of rfl t43_ok t44_ok
private theorem st_483_ok : ∃ st mv, certSigmaS10Tbl.get 483 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_483) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t42) rfl (checkSigmaMove_freeze_of rfl rfl t42_ok)

private def st_484 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [] [])] 1)
private def h62 : HereWit := (DF 7)
private theorem h62_ok : checkHereWit certSigmaS10Tbl st_484 2 [F] h62 = true := rfl
private def h64 : HereWit := (DF 7)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_484 2 [F,F] h64 = true := rfl
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,F] t65 = true := rfl
private def h67 : HereWit := (DF 7)
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_484 2 [F,F,T] h67 = true := rfl
private def h69 : HereWit := (DF 7)
private theorem h69_ok : checkHereWit certSigmaS10Tbl st_484 2 [F,F,T,F] h69 = true := rfl
private def t70 : ShortTree := (PL 7 0)
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,T,F,F] t70 = true := rfl
private def h72 : HereWit := (DF 7)
private theorem h72_ok : checkHereWit certSigmaS10Tbl st_484 2 [F,F,T,F,T] h72 = true := rfl
private def t73 : ShortTree := PF
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,T,F,T,F] t73 = true := rfl
private def t74 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF))) PF) PF)
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,T,F,T,T] t74 = true := rfl
private def t71 : ShortTree := SN (some h72) t73 t74
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,T,F,T] t71 = true := checkShortTree_node_of h72_ok t73_ok t74_ok
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,T,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t75 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)) PF) PF)
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,T,T] t75 = true := rfl
private def t66 : ShortTree := SN (some h67) t68 t75
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F,T] t66 = true := checkShortTree_node_of h67_ok t68_ok t75_ok
private def t63 : ShortTree := SN (some h64) t65 t66
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,F] t63 = true := checkShortTree_node_of h64_ok t65_ok t66_ok
private def t76 : ShortTree := (PL 7 0)
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F,T] t76 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t76
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_484 2 T [F] t61 = true := checkShortTree_node_of h62_ok t63_ok t76_ok
private def t77 : ShortTree := (PL 7 0)
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_484 2 T [T] t77 = true := rfl
private def t60 : ShortTree := SN none t61 t77
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_484 2 T [] t60 = true := checkShortTree_node_of rfl t61_ok t77_ok
private theorem st_484_ok : ∃ st mv, certSigmaS10Tbl.get 484 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_484) (mv := MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t60) rfl (checkSigmaMove_freeze_of rfl rfl t60_ok)

private def st_485 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [])] 1)
private def h80 : HereWit := (DF 7)
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_485 2 [F] h80 = true := rfl
private def h82 : HereWit := (DF 7)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_485 2 [F,F] h82 = true := rfl
private def t83 : ShortTree := PF
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_485 2 F [F,F,F] t83 = true := rfl
private def h85 : HereWit := (DF 7)
private theorem h85_ok : checkHereWit certSigmaS10Tbl st_485 2 [T,F,F] h85 = true := rfl
private def t86 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_485 2 F [F,T,F,F] t86 = true := rfl
private def h88 : HereWit := (DF 7)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_485 2 [T,T,F,F] h88 = true := rfl
private def h90 : HereWit := (DF 7)
private theorem h90_ok : checkHereWit certSigmaS10Tbl st_485 2 [F,T,T,F,F] h90 = true := rfl
private def t91 : ShortTree := (PR 7 0)
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_485 2 F [F,F,T,T,F,F] t91 = true := rfl
private def t92 : ShortTree := (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF))) PF) PF)
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_485 2 F [T,F,T,T,F,F] t92 = true := rfl
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_485 2 F [F,T,T,F,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_485 2 F [T,T,T,F,F] t93 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t93
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_485 2 F [T,T,F,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t93_ok
private def t84 : ShortTree := SN (some h85) t86 t87
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_485 2 F [T,F,F] t84 = true := checkShortTree_node_of h85_ok t86_ok t87_ok
private def t81 : ShortTree := SN (some h82) t83 t84
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_485 2 F [F,F] t81 = true := checkShortTree_node_of h82_ok t83_ok t84_ok
private def t94 : ShortTree := (PR 7 0)
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_485 2 F [T,F] t94 = true := rfl
private def t79 : ShortTree := SN (some h80) t81 t94
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_485 2 F [F] t79 = true := checkShortTree_node_of h80_ok t81_ok t94_ok
private def t95 : ShortTree := (PR 7 0)
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_485 2 F [T] t95 = true := rfl
private def t78 : ShortTree := SN none t79 t95
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_485 2 F [] t78 = true := checkShortTree_node_of rfl t79_ok t95_ok
private theorem st_485_ok : ∃ st mv, certSigmaS10Tbl.get 485 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_485) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t78) rfl (checkSigmaMove_freeze_of rfl rfl t78_ok)

private def st_486 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [] [])] 1)
private def t96 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_486 1 T [] t96 = true := rfl
private theorem st_486_ok : ∃ st mv, certSigmaS10Tbl.get 486 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_486) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t96) rfl (checkSigmaMove_freeze_of rfl rfl t96_ok)

private def st_487 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F] [T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F] [T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F] [T,T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F]] [] [])] 1)
private def t97 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_487 1 T [] t97 = true := rfl
private theorem st_487_ok : ∃ st mv, certSigmaS10Tbl.get 487 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_487) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t97) rfl (checkSigmaMove_freeze_of rfl rfl t97_ok)

private def st_488 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F]] [] [])] 1)
private def t98 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_488 1 T [] t98 = true := rfl
private theorem st_488_ok : ∃ st mv, certSigmaS10Tbl.get 488 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_488) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t98) rfl (checkSigmaMove_freeze_of rfl rfl t98_ok)

private def st_489 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [])] 1)
private def t99 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_489 1 T [] t99 = true := rfl
private theorem st_489_ok : ∃ st mv, certSigmaS10Tbl.get 489 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_489) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t99) rfl (checkSigmaMove_freeze_of rfl rfl t99_ok)

private def st_490 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T]] [] [])] 1)
private def t101 : ShortTree := (PL 4 0)
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_490 1 T [F] t101 = true := rfl
private def h103 : HereWit := (DF 4)
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_490 1 [T] h103 = true := rfl
private def h105 : HereWit := (DF 4)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_490 1 [T,F] h105 = true := rfl
private def t106 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 4)))) PF) PF)) PF) PF)))
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_490 1 T [T,F,F] t106 = true := rfl
private def t107 : ShortTree := (PL 4 0)
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_490 1 T [T,F,T] t107 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t107
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_490 1 T [T,F] t104 = true := checkShortTree_node_of h105_ok t106_ok t107_ok
private def t108 : ShortTree := (PL 4 0)
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_490 1 T [T,T] t108 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t108
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_490 1 T [T] t102 = true := checkShortTree_node_of h103_ok t104_ok t108_ok
private def t100 : ShortTree := SN none t101 t102
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_490 1 T [] t100 = true := checkShortTree_node_of rfl t101_ok t102_ok
private theorem st_490_ok : ∃ st mv, certSigmaS10Tbl.get 490 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_490) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t100) rfl (checkSigmaMove_freeze_of rfl rfl t100_ok)

private def st_491 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T]] [] [])] 1)
private def h111 : HereWit := (DF 4)
private theorem h111_ok : checkHereWit certSigmaS10Tbl st_491 1 [F] h111 = true := rfl
private def t112 : ShortTree := (PR 4 0)
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_491 1 F [F,F] t112 = true := rfl
private def h114 : HereWit := (DF 4)
private theorem h114_ok : checkHereWit certSigmaS10Tbl st_491 1 [T,F] h114 = true := rfl
private def t115 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_491 1 F [F,T,F] t115 = true := rfl
private def t116 : ShortTree := (PR 4 0)
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_491 1 F [T,T,F] t116 = true := rfl
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_491 1 F [T,F] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t110 : ShortTree := SN (some h111) t112 t113
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_491 1 F [F] t110 = true := checkShortTree_node_of h111_ok t112_ok t113_ok
private def t117 : ShortTree := (PR 4 0)
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_491 1 F [T] t117 = true := rfl
private def t109 : ShortTree := SN none t110 t117
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_491 1 F [] t109 = true := checkShortTree_node_of rfl t110_ok t117_ok
private theorem st_491_ok : ∃ st mv, certSigmaS10Tbl.get 491 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_491) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t109) rfl (checkSigmaMove_freeze_of rfl rfl t109_ok)

private def st_492 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [])] 1)
private def h120 : HereWit := (DF 4)
private theorem h120_ok : checkHereWit certSigmaS10Tbl st_492 1 [F] h120 = true := rfl
private def t121 : ShortTree := (PR 4 0)
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_492 1 F [F,F] t121 = true := rfl
private def h123 : HereWit := (DF 4)
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_492 1 [T,F] h123 = true := rfl
private def t124 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_492 1 F [F,T,F] t124 = true := rfl
private def t125 : ShortTree := (PR 4 0)
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_492 1 F [T,T,F] t125 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t125
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_492 1 F [T,F] t122 = true := checkShortTree_node_of h123_ok t124_ok t125_ok
private def t119 : ShortTree := SN (some h120) t121 t122
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_492 1 F [F] t119 = true := checkShortTree_node_of h120_ok t121_ok t122_ok
private def t126 : ShortTree := (PR 4 0)
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_492 1 F [T] t126 = true := rfl
private def t118 : ShortTree := SN none t119 t126
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_492 1 F [] t118 = true := checkShortTree_node_of rfl t119_ok t126_ok
private theorem st_492_ok : ∃ st mv, certSigmaS10Tbl.get 492 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_492) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t118) rfl (checkSigmaMove_freeze_of rfl rfl t118_ok)

private def st_493 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F]] [] [])] 1)
private def h129 : HereWit := (DF 4)
private theorem h129_ok : checkHereWit certSigmaS10Tbl st_493 1 [F] h129 = true := rfl
private def t130 : ShortTree := (PR 4 0)
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_493 1 F [F,F] t130 = true := rfl
private def h132 : HereWit := (DF 4)
private theorem h132_ok : checkHereWit certSigmaS10Tbl st_493 1 [T,F] h132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_493 1 F [F,T,F] t133 = true := rfl
private def t134 : ShortTree := (PR 4 0)
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_493 1 F [T,T,F] t134 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_493 1 F [T,F] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def t128 : ShortTree := SN (some h129) t130 t131
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_493 1 F [F] t128 = true := checkShortTree_node_of h129_ok t130_ok t131_ok
private def t135 : ShortTree := (PR 4 0)
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_493 1 F [T] t135 = true := rfl
private def t127 : ShortTree := SN none t128 t135
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_493 1 F [] t127 = true := checkShortTree_node_of rfl t128_ok t135_ok
private theorem st_493_ok : ∃ st mv, certSigmaS10Tbl.get 493 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_493) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t127) rfl (checkSigmaMove_freeze_of rfl rfl t127_ok)

private def st_494 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [] [])] 1)
private def h138 : HereWit := (DF 4)
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_494 1 [F] h138 = true := rfl
private def t139 : ShortTree := (PR 4 0)
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_494 1 F [F,F] t139 = true := rfl
private def h141 : HereWit := (DF 4)
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_494 1 [T,F] h141 = true := rfl
private def t142 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_494 1 F [F,T,F] t142 = true := rfl
private def t143 : ShortTree := (PR 4 0)
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_494 1 F [T,T,F] t143 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t143
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_494 1 F [T,F] t140 = true := checkShortTree_node_of h141_ok t142_ok t143_ok
private def t137 : ShortTree := SN (some h138) t139 t140
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_494 1 F [F] t137 = true := checkShortTree_node_of h138_ok t139_ok t140_ok
private def t144 : ShortTree := (PR 4 0)
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_494 1 F [T] t144 = true := rfl
private def t136 : ShortTree := SN none t137 t144
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_494 1 F [] t136 = true := checkShortTree_node_of rfl t137_ok t144_ok
private theorem st_494_ok : ∃ st mv, certSigmaS10Tbl.get 494 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_494) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t136) rfl (checkSigmaMove_freeze_of rfl rfl t136_ok)

private def st_495 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [])] 1)
private def h147 : HereWit := (DF 4)
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_495 1 [F] h147 = true := rfl
private def t148 : ShortTree := (PR 4 0)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_495 1 F [F,F] t148 = true := rfl
private def h150 : HereWit := (DF 4)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_495 1 [T,F] h150 = true := rfl
private def t151 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_495 1 F [F,T,F] t151 = true := rfl
private def t152 : ShortTree := (PR 4 0)
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_495 1 F [T,T,F] t152 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_495 1 F [T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_495 1 F [F] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t153 : ShortTree := (PR 4 0)
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_495 1 F [T] t153 = true := rfl
private def t145 : ShortTree := SN none t146 t153
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_495 1 F [] t145 = true := checkShortTree_node_of rfl t146_ok t153_ok
private theorem st_495_ok : ∃ st mv, certSigmaS10Tbl.get 495 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_495) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t145) rfl (checkSigmaMove_freeze_of rfl rfl t145_ok)

private def st_496 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T]] [] [])] 1)
private def h156 : HereWit := (DF 7)
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_496 2 [F] h156 = true := rfl
private def h158 : HereWit := (DF 7)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_496 2 [F,F] h158 = true := rfl
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_496 2 T [F,F,F] t159 = true := rfl
private def t160 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_496 2 T [F,F,T] t160 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_496 2 T [F,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def t161 : ShortTree := (PL 7 0)
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_496 2 T [F,T] t161 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t161
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_496 2 T [F] t155 = true := checkShortTree_node_of h156_ok t157_ok t161_ok
private def t162 : ShortTree := (PL 7 0)
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_496 2 T [T] t162 = true := rfl
private def t154 : ShortTree := SN none t155 t162
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_496 2 T [] t154 = true := checkShortTree_node_of rfl t155_ok t162_ok
private theorem st_496_ok : ∃ st mv, certSigmaS10Tbl.get 496 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_496) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t154) rfl (checkSigmaMove_freeze_of rfl rfl t154_ok)

private def st_497 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F]] [] [])] 1)
private def h165 : HereWit := (DF 7)
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_497 2 [F] h165 = true := rfl
private def t166 : ShortTree := (PL 7 0)
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,F] t166 = true := rfl
private def h168 : HereWit := (DF 7)
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_497 2 [F,T] h168 = true := rfl
private def h170 : HereWit := (DF 7)
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_497 2 [F,T,F] h170 = true := rfl
private def h172 : HereWit := (DF 7)
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_497 2 [F,T,F,F] h172 = true := rfl
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,F,F,F] t173 = true := rfl
private def h175 : HereWit := (DF 7)
private theorem h175_ok : checkHereWit certSigmaS10Tbl st_497 2 [F,T,F,F,T] h175 = true := rfl
private def t176 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (HD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 7)))) PF) PF)))
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,F,F,T,F] t176 = true := rfl
private def t177 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,F,F,T,T] t177 = true := rfl
private def t174 : ShortTree := SN (some h175) t176 t177
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,F,F,T] t174 = true := checkShortTree_node_of h175_ok t176_ok t177_ok
private def t171 : ShortTree := SN (some h172) t173 t174
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,F,F] t171 = true := checkShortTree_node_of h172_ok t173_ok t174_ok
private def t178 : ShortTree := (PL 7 0)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,F,T] t178 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t178
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,F] t169 = true := checkShortTree_node_of h170_ok t171_ok t178_ok
private def t179 : ShortTree := (PL 7 0)
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T,T] t179 = true := rfl
private def t167 : ShortTree := SN (some h168) t169 t179
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F,T] t167 = true := checkShortTree_node_of h168_ok t169_ok t179_ok
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_497 2 T [F] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t180 : ShortTree := (PL 7 0)
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_497 2 T [T] t180 = true := rfl
private def t163 : ShortTree := SN none t164 t180
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_497 2 T [] t163 = true := checkShortTree_node_of rfl t164_ok t180_ok
private theorem st_497_ok : ∃ st mv, certSigmaS10Tbl.get 497 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_497) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t163) rfl (checkSigmaMove_freeze_of rfl rfl t163_ok)

private def st_498 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [])] 1)
private def h183 : HereWit := (DF 4)
private theorem h183_ok : checkHereWit certSigmaS10Tbl st_498 1 [F] h183 = true := rfl
private def t184 : ShortTree := (PR 4 0)
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_498 1 F [F,F] t184 = true := rfl
private def h186 : HereWit := (DF 4)
private theorem h186_ok : checkHereWit certSigmaS10Tbl st_498 1 [T,F] h186 = true := rfl
private def h188 : HereWit := (DF 4)
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_498 1 [F,T,F] h188 = true := rfl
private def h190 : HereWit := (DF 4)
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_498 1 [F,F,T,F] h190 = true := rfl
private def t191 : ShortTree := PF
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_498 1 F [F,F,F,T,F] t191 = true := rfl
private def h193 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h193_ok : checkHereWit certSigmaS10Tbl st_498 1 [T,F,F,T,F] h193 = true := rfl
private def t194 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_498 1 F [F,T,F,F,T,F] t194 = true := rfl
private def t195 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 4)) PF)) PF) PF)) PF)
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_498 1 F [T,T,F,F,T,F] t195 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_498 1 F [T,F,F,T,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_498 1 F [F,F,T,F] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_498 1 F [T,F,T,F] t196 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t196
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_498 1 F [F,T,F] t187 = true := checkShortTree_node_of h188_ok t189_ok t196_ok
private def t197 : ShortTree := (PR 4 0)
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_498 1 F [T,T,F] t197 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t197
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_498 1 F [T,F] t185 = true := checkShortTree_node_of h186_ok t187_ok t197_ok
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_498 1 F [F] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def t198 : ShortTree := (PR 4 0)
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_498 1 F [T] t198 = true := rfl
private def t181 : ShortTree := SN none t182 t198
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_498 1 F [] t181 = true := checkShortTree_node_of rfl t182_ok t198_ok
private theorem st_498_ok : ∃ st mv, certSigmaS10Tbl.get 498 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_498) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t181) rfl (checkSigmaMove_freeze_of rfl rfl t181_ok)

private def st_499 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [] [])] 1)
private def h201 : HereWit := (DF 4)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_499 1 [F] h201 = true := rfl
private def t202 : ShortTree := (PR 4 0)
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_499 1 F [F,F] t202 = true := rfl
private def h204 : HereWit := (DF 4)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_499 1 [T,F] h204 = true := rfl
private def h206 : HereWit := (DF 4)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_499 1 [F,T,F] h206 = true := rfl
private def h208 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_499 1 [F,F,T,F] h208 = true := rfl
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_499 1 F [F,F,F,T,F] t209 = true := rfl
private def h211 : HereWit := (DF 4)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_499 1 [T,F,F,T,F] h211 = true := rfl
private def t212 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_499 1 F [F,T,F,F,T,F] t212 = true := rfl
private def t213 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF)
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_499 1 F [T,T,F,F,T,F] t213 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_499 1 F [T,F,F,T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_499 1 F [F,F,T,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_499 1 F [T,F,T,F] t214 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t214
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_499 1 F [F,T,F] t205 = true := checkShortTree_node_of h206_ok t207_ok t214_ok
private def t215 : ShortTree := (PR 4 0)
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_499 1 F [T,T,F] t215 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t215
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_499 1 F [T,F] t203 = true := checkShortTree_node_of h204_ok t205_ok t215_ok
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_499 1 F [F] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t216 : ShortTree := (PR 4 0)
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_499 1 F [T] t216 = true := rfl
private def t199 : ShortTree := SN none t200 t216
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_499 1 F [] t199 = true := checkShortTree_node_of rfl t200_ok t216_ok
private theorem st_499_ok : ∃ st mv, certSigmaS10Tbl.get 499 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_499) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t199) rfl (checkSigmaMove_freeze_of rfl rfl t199_ok)

private def st_500 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [] [])] 1)
private def h219 : HereWit := (DF 4)
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_500 1 [F] h219 = true := rfl
private def t220 : ShortTree := (PR 4 0)
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_500 1 F [F,F] t220 = true := rfl
private def h222 : HereWit := (DF 4)
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_500 1 [T,F] h222 = true := rfl
private def h224 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h224_ok : checkHereWit certSigmaS10Tbl st_500 1 [F,T,F] h224 = true := rfl
private def h226 : HereWit := (DF 4)
private theorem h226_ok : checkHereWit certSigmaS10Tbl st_500 1 [F,F,T,F] h226 = true := rfl
private def t227 : ShortTree := PF
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_500 1 F [F,F,F,T,F] t227 = true := rfl
private def h229 : HereWit := (DF 4)
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_500 1 [T,F,F,T,F] h229 = true := rfl
private def t230 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_500 1 F [F,T,F,F,T,F] t230 = true := rfl
private def t231 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF)
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_500 1 F [T,T,F,F,T,F] t231 = true := rfl
private def t228 : ShortTree := SN (some h229) t230 t231
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_500 1 F [T,F,F,T,F] t228 = true := checkShortTree_node_of h229_ok t230_ok t231_ok
private def t225 : ShortTree := SN (some h226) t227 t228
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_500 1 F [F,F,T,F] t225 = true := checkShortTree_node_of h226_ok t227_ok t228_ok
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_500 1 F [T,F,T,F] t232 = true := rfl
private def t223 : ShortTree := SN (some h224) t225 t232
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_500 1 F [F,T,F] t223 = true := checkShortTree_node_of h224_ok t225_ok t232_ok
private def t233 : ShortTree := (PR 4 0)
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_500 1 F [T,T,F] t233 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t233
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_500 1 F [T,F] t221 = true := checkShortTree_node_of h222_ok t223_ok t233_ok
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_500 1 F [F] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def t234 : ShortTree := (PR 4 0)
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_500 1 F [T] t234 = true := rfl
private def t217 : ShortTree := SN none t218 t234
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_500 1 F [] t217 = true := checkShortTree_node_of rfl t218_ok t234_ok
private theorem st_500_ok : ∃ st mv, certSigmaS10Tbl.get 500 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_500) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t217) rfl (checkSigmaMove_freeze_of rfl rfl t217_ok)

private def st_501 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F]] [] [])] 1)
private def h237 : HereWit := (DF 4)
private theorem h237_ok : checkHereWit certSigmaS10Tbl st_501 1 [F] h237 = true := rfl
private def t238 : ShortTree := (PR 4 0)
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_501 1 F [F,F] t238 = true := rfl
private def h240 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_501 1 [T,F] h240 = true := rfl
private def h242 : HereWit := (DF 4)
private theorem h242_ok : checkHereWit certSigmaS10Tbl st_501 1 [F,T,F] h242 = true := rfl
private def h244 : HereWit := (DF 4)
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_501 1 [F,F,T,F] h244 = true := rfl
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_501 1 F [F,F,F,T,F] t245 = true := rfl
private def h247 : HereWit := (DF 4)
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_501 1 [T,F,F,T,F] h247 = true := rfl
private def t248 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_501 1 F [F,T,F,F,T,F] t248 = true := rfl
private def t249 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF)
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_501 1 F [T,T,F,F,T,F] t249 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_501 1 F [T,F,F,T,F] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_501 1 F [F,F,T,F] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def t250 : ShortTree := PF
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_501 1 F [T,F,T,F] t250 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t250
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_501 1 F [F,T,F] t241 = true := checkShortTree_node_of h242_ok t243_ok t250_ok
private def t251 : ShortTree := (PR 4 0)
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_501 1 F [T,T,F] t251 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t251
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_501 1 F [T,F] t239 = true := checkShortTree_node_of h240_ok t241_ok t251_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_501 1 F [F] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t252 : ShortTree := (PR 4 0)
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_501 1 F [T] t252 = true := rfl
private def t235 : ShortTree := SN none t236 t252
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_501 1 F [] t235 = true := checkShortTree_node_of rfl t236_ok t252_ok
private theorem st_501_ok : ∃ st mv, certSigmaS10Tbl.get 501 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_501) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t235) rfl (checkSigmaMove_freeze_of rfl rfl t235_ok)

private def st_502 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [])] 1)
private def h255 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_502 1 [F] h255 = true := rfl
private def t256 : ShortTree := (PR 4 0)
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_502 1 F [F,F] t256 = true := rfl
private def h258 : HereWit := (DF 4)
private theorem h258_ok : checkHereWit certSigmaS10Tbl st_502 1 [T,F] h258 = true := rfl
private def h260 : HereWit := (DF 4)
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_502 1 [F,T,F] h260 = true := rfl
private def h262 : HereWit := (DF 4)
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_502 1 [F,F,T,F] h262 = true := rfl
private def t263 : ShortTree := PF
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_502 1 F [F,F,F,T,F] t263 = true := rfl
private def h265 : HereWit := (DF 4)
private theorem h265_ok : checkHereWit certSigmaS10Tbl st_502 1 [T,F,F,T,F] h265 = true := rfl
private def t266 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_502 1 F [F,T,F,F,T,F] t266 = true := rfl
private def t267 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF)
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_502 1 F [T,T,F,F,T,F] t267 = true := rfl
private def t264 : ShortTree := SN (some h265) t266 t267
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_502 1 F [T,F,F,T,F] t264 = true := checkShortTree_node_of h265_ok t266_ok t267_ok
private def t261 : ShortTree := SN (some h262) t263 t264
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_502 1 F [F,F,T,F] t261 = true := checkShortTree_node_of h262_ok t263_ok t264_ok
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_502 1 F [T,F,T,F] t268 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t268
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_502 1 F [F,T,F] t259 = true := checkShortTree_node_of h260_ok t261_ok t268_ok
private def t269 : ShortTree := (PR 4 0)
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_502 1 F [T,T,F] t269 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t269
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_502 1 F [T,F] t257 = true := checkShortTree_node_of h258_ok t259_ok t269_ok
private def t254 : ShortTree := SN (some h255) t256 t257
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_502 1 F [F] t254 = true := checkShortTree_node_of h255_ok t256_ok t257_ok
private def t270 : ShortTree := (PR 4 0)
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_502 1 F [T] t270 = true := rfl
private def t253 : ShortTree := SN none t254 t270
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_502 1 F [] t253 = true := checkShortTree_node_of rfl t254_ok t270_ok
private theorem st_502_ok : ∃ st mv, certSigmaS10Tbl.get 502 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_502) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t253) rfl (checkSigmaMove_freeze_of rfl rfl t253_ok)

theorem sigmaS10P6_ok :
    ∀ i, 480 ≤ i → i < 503 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 491
  · 
    by_cases h1 : i < 485
    · 
      by_cases h2 : i < 482
      · 
        by_cases h3 : i < 481
        · exact (by omega : 480 = i) ▸ st_480_ok
        · exact (by omega : 481 = i) ▸ st_481_ok
      · 
        by_cases h4 : i < 483
        · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 483; omega)
        · 
          by_cases h5 : i < 484
          · exact (by omega : 483 = i) ▸ st_483_ok
          · exact (by omega : 484 = i) ▸ st_484_ok
    · 
      by_cases h6 : i < 488
      · 
        by_cases h7 : i < 486
        · exact (by omega : 485 = i) ▸ st_485_ok
        · 
          by_cases h8 : i < 487
          · exact (by omega : 486 = i) ▸ st_486_ok
          · exact (by omega : 487 = i) ▸ st_487_ok
      · 
        by_cases h9 : i < 489
        · exact (by omega : 488 = i) ▸ st_488_ok
        · 
          by_cases h10 : i < 490
          · exact (by omega : 489 = i) ▸ st_489_ok
          · exact (by omega : 490 = i) ▸ st_490_ok
  · 
    by_cases h11 : i < 497
    · 
      by_cases h12 : i < 494
      · 
        by_cases h13 : i < 492
        · exact (by omega : 491 = i) ▸ st_491_ok
        · 
          by_cases h14 : i < 493
          · exact (by omega : 492 = i) ▸ st_492_ok
          · exact (by omega : 493 = i) ▸ st_493_ok
      · 
        by_cases h15 : i < 495
        · exact (by omega : 494 = i) ▸ st_494_ok
        · 
          by_cases h16 : i < 496
          · exact (by omega : 495 = i) ▸ st_495_ok
          · exact (by omega : 496 = i) ▸ st_496_ok
    · 
      by_cases h17 : i < 500
      · 
        by_cases h18 : i < 498
        · exact (by omega : 497 = i) ▸ st_497_ok
        · 
          by_cases h19 : i < 499
          · exact (by omega : 498 = i) ▸ st_498_ok
          · exact (by omega : 499 = i) ▸ st_499_ok
      · 
        by_cases h20 : i < 501
        · exact (by omega : 500 = i) ▸ st_500_ok
        · 
          by_cases h21 : i < 502
          · exact (by omega : 501 = i) ▸ st_501_ok
          · exact (by omega : 502 = i) ▸ st_502_ok

end SigmaS10P6

end XYXAvoid
