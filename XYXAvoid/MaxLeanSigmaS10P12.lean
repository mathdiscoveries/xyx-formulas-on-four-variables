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
# Pure-Kernel `W_sigma` Verification Part 12 for `S10` (states 1008..1165)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P12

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

private def st_1008 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 0)
private def h2 : HereWit := (DF 0)
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_1008 0 [F] h2 = true := rfl
private def h4 : HereWit := (DF 0)
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_1008 0 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [F,F,F] t5 = true := rfl
private def h7 : HereWit := (DF 0)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_1008 0 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1863 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [F,F,T,F] t8 = true := rfl
private def t9 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1876 2 1 0 0 [5,1,7,6,2,0,4,3])))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [F,F,T,T] t9 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def t10 : ShortTree := (PL 0 0)
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [F,T] t10 = true := rfl
private def t1 : ShortTree := SN (some h2) t3 t10
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t10_ok
private def t11 : ShortTree := (PL 0 0)
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [T] t11 = true := rfl
private def t0 : ShortTree := SN none t1 t11
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_1008 0 T [] t0 = true := checkShortTree_node_of rfl t1_ok t11_ok
private theorem st_1008_ok : ∃ st mv, certSigmaS10Tbl.get 1008 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1008) (mv := MF 0 T (LS (SW 1875 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1009 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [T] [])] 0)
private def h14 : HereWit := (DF 0)
private theorem h14_ok : checkHereWit certSigmaS10Tbl st_1009 0 [F] h14 = true := rfl
private def h16 : HereWit := (DF 0)
private theorem h16_ok : checkHereWit certSigmaS10Tbl st_1009 0 [F,F] h16 = true := rfl
private def t17 : ShortTree := PF
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [F,F,F] t17 = true := rfl
private def h19 : HereWit := (DF 0)
private theorem h19_ok : checkHereWit certSigmaS10Tbl st_1009 0 [F,F,T] h19 = true := rfl
private def t20 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1864 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1874 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [F,F,T,F] t20 = true := rfl
private def t21 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [F,F,T,T] t21 = true := rfl
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [F,F,T] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [F,F] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def t22 : ShortTree := (PL 0 0)
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [F,T] t22 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t22
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [F] t13 = true := checkShortTree_node_of h14_ok t15_ok t22_ok
private def t23 : ShortTree := (PL 0 0)
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [T] t23 = true := rfl
private def t12 : ShortTree := SN none t13 t23
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1009 0 T [] t12 = true := checkShortTree_node_of rfl t13_ok t23_ok
private theorem st_1009_ok : ∃ st mv, certSigmaS10Tbl.get 1009 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1009) (mv := MF 0 T (LS (SW 1877 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t12) rfl (checkSigmaMove_freeze_of rfl rfl t12_ok)

private def st_1010 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 0)
private def h26 : HereWit := (DF 0)
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_1010 0 [F] h26 = true := rfl
private def t27 : ShortTree := (PL 0 0)
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [F,F] t27 = true := rfl
private def h29 : HereWit := (HS (SW 1879 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_1010 0 [F,T] h29 = true := rfl
private def t30 : ShortTree := (PL 0 0)
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [F,T,F] t30 = true := rfl
private def h32 : HereWit := (DF 0)
private theorem h32_ok : checkHereWit certSigmaS10Tbl st_1010 0 [F,T,T] h32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1880 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [F,T,T,F] t33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [F,T,T,T] t34 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [F,T,T] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [F,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def t35 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [T] t35 = true := rfl
private def t24 : ShortTree := SN none t25 t35
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_1010 0 T [] t24 = true := checkShortTree_node_of rfl t25_ok t35_ok
private theorem st_1010_ok : ∃ st mv, certSigmaS10Tbl.get 1010 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1010) (mv := MF 0 T (LS (SW 1878 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t24) rfl (checkSigmaMove_freeze_of rfl rfl t24_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 1881 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1011 sl0 = true := rfl

private def st_1012 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 0)
private def t37 : ShortTree := (PL 0 0)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [F] t37 = true := rfl
private def h39 : HereWit := (DF 0)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_1012 0 [T] h39 = true := rfl
private def h41 : HereWit := (DF 0)
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_1012 0 [T,F] h41 = true := rfl
private def h43 : HereWit := (DF 0)
private theorem h43_ok : checkHereWit certSigmaS10Tbl st_1012 0 [T,F,F] h43 = true := rfl
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,F,F,F] t44 = true := rfl
private def h46 : HereWit := (DF 0)
private theorem h46_ok : checkHereWit certSigmaS10Tbl st_1012 0 [T,F,F,T] h46 = true := rfl
private def t47 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1883 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,F,F,T,F] t47 = true := rfl
private def t48 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,F,F,T,T] t48 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t42 : ShortTree := SN (some h43) t44 t45
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,F,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t45_ok
private def t49 : ShortTree := (PL 0 0)
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,F,T] t49 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t49
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t49_ok
private def t50 : ShortTree := (PL 0 0)
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T,T] t50 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t50
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [T] t38 = true := checkShortTree_node_of h39_ok t40_ok t50_ok
private def t36 : ShortTree := SN none t37 t38
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_1012 0 T [] t36 = true := checkShortTree_node_of rfl t37_ok t38_ok
private theorem st_1012_ok : ∃ st mv, certSigmaS10Tbl.get 1012 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1012) (mv := MF 0 T (LS (SW 1882 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t36) rfl (checkSigmaMove_freeze_of rfl rfl t36_ok)

private def st_1013 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 0)
private def h53 : HereWit := (DF 0)
private theorem h53_ok : checkHereWit certSigmaS10Tbl st_1013 0 [F] h53 = true := rfl
private def h55 : HereWit := (DF 0)
private theorem h55_ok : checkHereWit certSigmaS10Tbl st_1013 0 [F,F] h55 = true := rfl
private def t56 : ShortTree := PF
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [F,F,F] t56 = true := rfl
private def h58 : HereWit := (DF 0)
private theorem h58_ok : checkHereWit certSigmaS10Tbl st_1013 0 [F,F,T] h58 = true := rfl
private def t59 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1865 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1876 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF) PF))) PF) PF)))
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [F,F,T,F] t59 = true := rfl
private def t60 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [F,F,T,T] t60 = true := rfl
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [F,F,T] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [F,F] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t61 : ShortTree := (PL 0 0)
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [F,T] t61 = true := rfl
private def t52 : ShortTree := SN (some h53) t54 t61
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [F] t52 = true := checkShortTree_node_of h53_ok t54_ok t61_ok
private def t62 : ShortTree := (PL 0 0)
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [T] t62 = true := rfl
private def t51 : ShortTree := SN none t52 t62
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1013 0 T [] t51 = true := checkShortTree_node_of rfl t52_ok t62_ok
private theorem st_1013_ok : ∃ st mv, certSigmaS10Tbl.get 1013 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1013) (mv := MF 0 T (LS (SW 1884 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t51) rfl (checkSigmaMove_freeze_of rfl rfl t51_ok)

private def st_1014 : SState := (SS [(SF [0] [] [T,F,T,T] [T,F,T]),(SF [0,0] [[T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T] [T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T]] [T] [])] 0)
private def h65 : HereWit := (DF 0)
private theorem h65_ok : checkHereWit certSigmaS10Tbl st_1014 0 [F] h65 = true := rfl
private def h67 : HereWit := (HS (SW 1842 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_1014 0 [F,F] h67 = true := rfl
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [F,F,F] t68 = true := rfl
private def h70 : HereWit := (DF 0)
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_1014 0 [F,F,T] h70 = true := rfl
private def t71 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [F,F,T,F] t71 = true := rfl
private def t72 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1879 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [F,F,T,T] t72 = true := rfl
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [F,F,T] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t66 : ShortTree := SN (some h67) t68 t69
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [F,F] t66 = true := checkShortTree_node_of h67_ok t68_ok t69_ok
private def t73 : ShortTree := (PL 0 0)
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [F,T] t73 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t73
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [F] t64 = true := checkShortTree_node_of h65_ok t66_ok t73_ok
private def t74 : ShortTree := (PL 0 0)
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [T] t74 = true := rfl
private def t63 : ShortTree := SN none t64 t74
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_1014 0 T [] t63 = true := checkShortTree_node_of rfl t64_ok t74_ok
private theorem st_1014_ok : ∃ st mv, certSigmaS10Tbl.get 1014 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1014) (mv := MF 0 T (LS (SW 1885 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t63) rfl (checkSigmaMove_freeze_of rfl rfl t63_ok)

private def st_1015 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T]] [T] [])] 0)
private def h77 : HereWit := (DF 0)
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_1015 0 [F] h77 = true := rfl
private def h79 : HereWit := (DF 0)
private theorem h79_ok : checkHereWit certSigmaS10Tbl st_1015 0 [F,F] h79 = true := rfl
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [F,F,F] t80 = true := rfl
private def h82 : HereWit := (DF 0)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_1015 0 [T,F,F] h82 = true := rfl
private def t83 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1887 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 1888 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF))) PF) PF))) PF)
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [F,T,F,F] t83 = true := rfl
private def t84 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1889 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [T,T,F,F] t84 = true := rfl
private def t81 : ShortTree := SN (some h82) t83 t84
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [T,F,F] t81 = true := checkShortTree_node_of h82_ok t83_ok t84_ok
private def t78 : ShortTree := SN (some h79) t80 t81
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [F,F] t78 = true := checkShortTree_node_of h79_ok t80_ok t81_ok
private def t85 : ShortTree := (PR 0 0)
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [T,F] t85 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t85
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [F] t76 = true := checkShortTree_node_of h77_ok t78_ok t85_ok
private def t86 : ShortTree := (PR 0 0)
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [T] t86 = true := rfl
private def t75 : ShortTree := SN none t76 t86
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1015 0 F [] t75 = true := checkShortTree_node_of rfl t76_ok t86_ok
private theorem st_1015_ok : ∃ st mv, certSigmaS10Tbl.get 1015 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1015) (mv := MF 0 F (LS (SW 1886 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t75) rfl (checkSigmaMove_freeze_of rfl rfl t75_ok)

private def st_1016 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [T] [])] 0)
private def h89 : HereWit := (DF 0)
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_1016 0 [F] h89 = true := rfl
private def h91 : HereWit := (DF 0)
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_1016 0 [F,F] h91 = true := rfl
private def t92 : ShortTree := PF
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,F,F] t92 = true := rfl
private def h94 : HereWit := (DF 0)
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_1016 0 [F,F,T] h94 = true := rfl
private def h96 : HereWit := (DF 0)
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_1016 0 [F,F,T,F] h96 = true := rfl
private def t97 : ShortTree := (SN (some (HS (SW 1849 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1857 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF) PF)))
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,F,T,F,F] t97 = true := rfl
private def t98 : ShortTree := (PL 0 0)
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,F,T,F,T] t98 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,F,T,F] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t99 : ShortTree := (PL 0 0)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,F,T,T] t99 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t99
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,F,T] t93 = true := checkShortTree_node_of h94_ok t95_ok t99_ok
private def t90 : ShortTree := SN (some h91) t92 t93
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t93_ok
private def t100 : ShortTree := (PL 0 0)
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F,T] t100 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t100
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [F] t88 = true := checkShortTree_node_of h89_ok t90_ok t100_ok
private def t101 : ShortTree := (PL 0 0)
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [T] t101 = true := rfl
private def t87 : ShortTree := SN none t88 t101
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_1016 0 T [] t87 = true := checkShortTree_node_of rfl t88_ok t101_ok
private theorem st_1016_ok : ∃ st mv, certSigmaS10Tbl.get 1016 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1016) (mv := MF 0 T (LS (SW 1890 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t87) rfl (checkSigmaMove_freeze_of rfl rfl t87_ok)

private def st_1017 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [T] [])] 0)
private def t102 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1892 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_1017 0 T [] t102 = true := rfl
private theorem st_1017_ok : ∃ st mv, certSigmaS10Tbl.get 1017 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1017) (mv := MF 0 T (LS (SW 1891 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t102) rfl (checkSigmaMove_freeze_of rfl rfl t102_ok)

private def st_1018 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [T] [])] 0)
private def t103 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1880 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_1018 0 T [] t103 = true := rfl
private theorem st_1018_ok : ∃ st mv, certSigmaS10Tbl.get 1018 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1018) (mv := MF 0 T (LS (SW 1893 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t103) rfl (checkSigmaMove_freeze_of rfl rfl t103_ok)

private def st_1019 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def t104 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1895 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0))
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_1019 0 F [] t104 = true := rfl
private theorem st_1019_ok : ∃ st mv, certSigmaS10Tbl.get 1019 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1019) (mv := MF 0 F (LS (SW 1894 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t104) rfl (checkSigmaMove_freeze_of rfl rfl t104_ok)

private def st_1020 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 0)
private def t106 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1850 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1861 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_1020 0 F [F] t106 = true := rfl
private def t107 : ShortTree := (PR 0 0)
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_1020 0 F [T] t107 = true := rfl
private def t105 : ShortTree := SN none t106 t107
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_1020 0 F [] t105 = true := checkShortTree_node_of rfl t106_ok t107_ok
private theorem st_1020_ok : ∃ st mv, certSigmaS10Tbl.get 1020 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1020) (mv := MF 0 F (LS (SW 1896 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t105) rfl (checkSigmaMove_freeze_of rfl rfl t105_ok)

private def st_1021 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 0)
private def h110 : HereWit := (DF 0)
private theorem h110_ok : checkHereWit certSigmaS10Tbl st_1021 0 [F] h110 = true := rfl
private def h112 : HereWit := (HS (SW 1841 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_1021 0 [F,F] h112 = true := rfl
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [F,F,F] t113 = true := rfl
private def h115 : HereWit := (DF 0)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_1021 0 [T,F,F] h115 = true := rfl
private def t116 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [F,T,F,F] t116 = true := rfl
private def t117 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1867 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [T,T,F,F] t117 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [T,F,F] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t111 : ShortTree := SN (some h112) t113 t114
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [F,F] t111 = true := checkShortTree_node_of h112_ok t113_ok t114_ok
private def t118 : ShortTree := (PR 0 0)
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [T,F] t118 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t118
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [F] t109 = true := checkShortTree_node_of h110_ok t111_ok t118_ok
private def t119 : ShortTree := (PR 0 0)
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [T] t119 = true := rfl
private def t108 : ShortTree := SN none t109 t119
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_1021 0 F [] t108 = true := checkShortTree_node_of rfl t109_ok t119_ok
private theorem st_1021_ok : ∃ st mv, certSigmaS10Tbl.get 1021 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1021) (mv := MF 0 F (LS (SW 1897 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t108) rfl (checkSigmaMove_freeze_of rfl rfl t108_ok)

private def st_1022 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 0)
private def h122 : HereWit := (DF 0)
private theorem h122_ok : checkHereWit certSigmaS10Tbl st_1022 0 [F] h122 = true := rfl
private def h124 : HereWit := (DF 0)
private theorem h124_ok : checkHereWit certSigmaS10Tbl st_1022 0 [F,F] h124 = true := rfl
private def t125 : ShortTree := PF
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [F,F,F] t125 = true := rfl
private def h127 : HereWit := (DF 0)
private theorem h127_ok : checkHereWit certSigmaS10Tbl st_1022 0 [T,F,F] h127 = true := rfl
private def t128 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [F,T,F,F] t128 = true := rfl
private def t129 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1888 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1899 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [T,T,F,F] t129 = true := rfl
private def t126 : ShortTree := SN (some h127) t128 t129
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [T,F,F] t126 = true := checkShortTree_node_of h127_ok t128_ok t129_ok
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [F,F] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t130 : ShortTree := (PR 0 0)
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [T,F] t130 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t130
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [F] t121 = true := checkShortTree_node_of h122_ok t123_ok t130_ok
private def t131 : ShortTree := (PR 0 0)
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [T] t131 = true := rfl
private def t120 : ShortTree := SN none t121 t131
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_1022 0 F [] t120 = true := checkShortTree_node_of rfl t121_ok t131_ok
private theorem st_1022_ok : ∃ st mv, certSigmaS10Tbl.get 1022 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1022) (mv := MF 0 F (LS (SW 1898 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t120) rfl (checkSigmaMove_freeze_of rfl rfl t120_ok)

private def st_1023 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F]),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T]] [T] [])] 0)
private def h134 : HereWit := (HS (SW 1837 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h134_ok : checkHereWit certSigmaS10Tbl st_1023 0 [F] h134 = true := rfl
private def h136 : HereWit := (HS (SW 1840 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h136_ok : checkHereWit certSigmaS10Tbl st_1023 0 [F,F] h136 = true := rfl
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [F,F,F] t137 = true := rfl
private def h139 : HereWit := (DF 0)
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_1023 0 [T,F,F] h139 = true := rfl
private def t140 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [F,T,F,F] t140 = true := rfl
private def t141 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1868 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [T,T,F,F] t141 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t141
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [T,F,F] t138 = true := checkShortTree_node_of h139_ok t140_ok t141_ok
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [F,F] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def h143 : HereWit := (DF 0)
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_1023 0 [T,F] h143 = true := rfl
private def h145 : HereWit := (DF 0)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1023 0 [F,T,F] h145 = true := rfl
private def t146 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF)))
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [F,F,T,F] t146 = true := rfl
private def t147 : ShortTree := PF
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [T,F,T,F] t147 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [F,T,F] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t148 : ShortTree := (PR 0 0)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [T,T,F] t148 = true := rfl
private def t142 : ShortTree := SN (some h143) t144 t148
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [T,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t148_ok
private def t133 : ShortTree := SN (some h134) t135 t142
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [F] t133 = true := checkShortTree_node_of h134_ok t135_ok t142_ok
private def t149 : ShortTree := (PR 0 0)
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [T] t149 = true := rfl
private def t132 : ShortTree := SN none t133 t149
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_1023 0 F [] t132 = true := checkShortTree_node_of rfl t133_ok t149_ok
private theorem st_1023_ok : ∃ st mv, certSigmaS10Tbl.get 1023 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1023) (mv := MF 0 F (LS (SW 1900 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t132) rfl (checkSigmaMove_freeze_of rfl rfl t132_ok)

private def st_1024 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 0)
private def h152 : HereWit := (DF 0)
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_1024 0 [F] h152 = true := rfl
private def h154 : HereWit := (DF 0)
private theorem h154_ok : checkHereWit certSigmaS10Tbl st_1024 0 [F,F] h154 = true := rfl
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_1024 0 T [F,F,F] t155 = true := rfl
private def t156 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1024 0 T [F,F,T] t156 = true := rfl
private def t153 : ShortTree := SN (some h154) t155 t156
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1024 0 T [F,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t156_ok
private def t157 : ShortTree := (PL 0 0)
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_1024 0 T [F,T] t157 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t157
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1024 0 T [F] t151 = true := checkShortTree_node_of h152_ok t153_ok t157_ok
private def t158 : ShortTree := (PL 0 0)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1024 0 T [T] t158 = true := rfl
private def t150 : ShortTree := SN none t151 t158
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_1024 0 T [] t150 = true := checkShortTree_node_of rfl t151_ok t158_ok
private theorem st_1024_ok : ∃ st mv, certSigmaS10Tbl.get 1024 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1024) (mv := MF 0 T (LS (SW 1901 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t150) rfl (checkSigmaMove_freeze_of rfl rfl t150_ok)

private def st_1025 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 0)
private def t159 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (HS (SW 1903 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1025 0 T [] t159 = true := rfl
private theorem st_1025_ok : ∃ st mv, certSigmaS10Tbl.get 1025 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1025) (mv := MF 0 T (LS (SW 1902 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t159) rfl (checkSigmaMove_freeze_of rfl rfl t159_ok)

private def st_1026 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [T] [])] 0)
private def h162 : HereWit := (DF 0)
private theorem h162_ok : checkHereWit certSigmaS10Tbl st_1026 0 [F] h162 = true := rfl
private def h164 : HereWit := (DF 0)
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_1026 0 [F,F] h164 = true := rfl
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [F,F,F] t165 = true := rfl
private def h167 : HereWit := (DF 0)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_1026 0 [T,F,F] h167 = true := rfl
private def t168 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [F,T,F,F] t168 = true := rfl
private def t169 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1887 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1895 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [T,T,F,F] t169 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [T,F,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [F,F] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t170 : ShortTree := (PR 0 0)
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [T,F] t170 = true := rfl
private def t161 : ShortTree := SN (some h162) t163 t170
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [F] t161 = true := checkShortTree_node_of h162_ok t163_ok t170_ok
private def t171 : ShortTree := (PR 0 0)
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [T] t171 = true := rfl
private def t160 : ShortTree := SN none t161 t171
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_1026 0 F [] t160 = true := checkShortTree_node_of rfl t161_ok t171_ok
private theorem st_1026_ok : ∃ st mv, certSigmaS10Tbl.get 1026 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1026) (mv := MF 0 F (LS (SW 1904 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t160) rfl (checkSigmaMove_freeze_of rfl rfl t160_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 1905 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1027 sl1 = true := rfl

private def st_1028 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [T] [])] 0)
private def t173 : ShortTree := (PL 0 0)
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [F] t173 = true := rfl
private def h175 : HereWit := (DF 0)
private theorem h175_ok : checkHereWit certSigmaS10Tbl st_1028 0 [T] h175 = true := rfl
private def h177 : HereWit := (DF 0)
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_1028 0 [T,F] h177 = true := rfl
private def h179 : HereWit := (DF 0)
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_1028 0 [T,F,F] h179 = true := rfl
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,F,F,F] t180 = true := rfl
private def h182 : HereWit := (DF 0)
private theorem h182_ok : checkHereWit certSigmaS10Tbl st_1028 0 [T,F,F,T] h182 = true := rfl
private def t183 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1907 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,F,F,T,F] t183 = true := rfl
private def t184 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,F,F,T,T] t184 = true := rfl
private def t181 : ShortTree := SN (some h182) t183 t184
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,F,F,T] t181 = true := checkShortTree_node_of h182_ok t183_ok t184_ok
private def t178 : ShortTree := SN (some h179) t180 t181
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,F,F] t178 = true := checkShortTree_node_of h179_ok t180_ok t181_ok
private def t185 : ShortTree := (PL 0 0)
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,F,T] t185 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t185
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,F] t176 = true := checkShortTree_node_of h177_ok t178_ok t185_ok
private def t186 : ShortTree := (PL 0 0)
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T,T] t186 = true := rfl
private def t174 : ShortTree := SN (some h175) t176 t186
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [T] t174 = true := checkShortTree_node_of h175_ok t176_ok t186_ok
private def t172 : ShortTree := SN none t173 t174
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_1028 0 T [] t172 = true := checkShortTree_node_of rfl t173_ok t174_ok
private theorem st_1028_ok : ∃ st mv, certSigmaS10Tbl.get 1028 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1028) (mv := MF 0 T (LS (SW 1906 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t172) rfl (checkSigmaMove_freeze_of rfl rfl t172_ok)

private def st_1029 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 0)
private def h189 : HereWit := (DF 0)
private theorem h189_ok : checkHereWit certSigmaS10Tbl st_1029 0 [F] h189 = true := rfl
private def h191 : HereWit := (DF 0)
private theorem h191_ok : checkHereWit certSigmaS10Tbl st_1029 0 [F,F] h191 = true := rfl
private def t192 : ShortTree := PF
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [F,F,F] t192 = true := rfl
private def h194 : HereWit := (DF 0)
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_1029 0 [F,F,T] h194 = true := rfl
private def t195 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1869 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [F,F,T,F] t195 = true := rfl
private def t196 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [F,F,T,T] t196 = true := rfl
private def t193 : ShortTree := SN (some h194) t195 t196
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [F,F,T] t193 = true := checkShortTree_node_of h194_ok t195_ok t196_ok
private def t190 : ShortTree := SN (some h191) t192 t193
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [F,F] t190 = true := checkShortTree_node_of h191_ok t192_ok t193_ok
private def t197 : ShortTree := (PL 0 0)
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [F,T] t197 = true := rfl
private def t188 : ShortTree := SN (some h189) t190 t197
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [F] t188 = true := checkShortTree_node_of h189_ok t190_ok t197_ok
private def t198 : ShortTree := (PL 0 0)
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [T] t198 = true := rfl
private def t187 : ShortTree := SN none t188 t198
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_1029 0 T [] t187 = true := checkShortTree_node_of rfl t188_ok t198_ok
private theorem st_1029_ok : ∃ st mv, certSigmaS10Tbl.get 1029 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1029) (mv := MF 0 T (LS (SW 1908 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t187) rfl (checkSigmaMove_freeze_of rfl rfl t187_ok)

private def st_1030 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def h201 : HereWit := (DF 0)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_1030 0 [F] h201 = true := rfl
private def h203 : HereWit := (DF 0)
private theorem h203_ok : checkHereWit certSigmaS10Tbl st_1030 0 [F,F] h203 = true := rfl
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [F,F,F] t204 = true := rfl
private def h206 : HereWit := (DF 0)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_1030 0 [T,F,F] h206 = true := rfl
private def t207 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (HS (SW 1899 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) PF) PF))) PF)
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [F,T,F,F] t207 = true := rfl
private def t208 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1889 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [T,T,F,F] t208 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [T,F,F] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [F,F] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t209 : ShortTree := (PR 0 0)
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [T,F] t209 = true := rfl
private def t200 : ShortTree := SN (some h201) t202 t209
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [F] t200 = true := checkShortTree_node_of h201_ok t202_ok t209_ok
private def t210 : ShortTree := (PR 0 0)
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [T] t210 = true := rfl
private def t199 : ShortTree := SN none t200 t210
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1030 0 F [] t199 = true := checkShortTree_node_of rfl t200_ok t210_ok
private theorem st_1030_ok : ∃ st mv, certSigmaS10Tbl.get 1030 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1030) (mv := MF 0 F (LS (SW 1909 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t199) rfl (checkSigmaMove_freeze_of rfl rfl t199_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 1910 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1031 sl2 = true := rfl

private def st_1032 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T]] [T] [])] 0)
private def t211 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1883 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1032 0 F [] t211 = true := rfl
private theorem st_1032_ok : ∃ st mv, certSigmaS10Tbl.get 1032 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1032) (mv := MF 0 F (LS (SW 1911 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t211) rfl (checkSigmaMove_freeze_of rfl rfl t211_ok)

private def st_1033 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def t212 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1907 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1033 0 F [] t212 = true := rfl
private theorem st_1033_ok : ∃ st mv, certSigmaS10Tbl.get 1033 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1033) (mv := MF 0 F (LS (SW 1912 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t212) rfl (checkSigmaMove_freeze_of rfl rfl t212_ok)

private def st_1034 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 0)
private def t213 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1853 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1034 0 F [] t213 = true := rfl
private theorem st_1034_ok : ∃ st mv, certSigmaS10Tbl.get 1034 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1034) (mv := MF 0 F (LS (SW 1913 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t213) rfl (checkSigmaMove_freeze_of rfl rfl t213_ok)

private def st_1035 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [T] [])] 0)
private def h216 : HereWit := (DF 0)
private theorem h216_ok : checkHereWit certSigmaS10Tbl st_1035 0 [F] h216 = true := rfl
private def t217 : ShortTree := (PR 0 0)
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [F,F] t217 = true := rfl
private def h219 : HereWit := (DF 0)
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_1035 0 [T,F] h219 = true := rfl
private def h221 : HereWit := (DF 0)
private theorem h221_ok : checkHereWit certSigmaS10Tbl st_1035 0 [F,T,F] h221 = true := rfl
private def h223 : HereWit := (HS (SW 1847 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h223_ok : checkHereWit certSigmaS10Tbl st_1035 0 [F,F,T,F] h223 = true := rfl
private def t224 : ShortTree := PF
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [F,F,F,T,F] t224 = true := rfl
private def t225 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1872 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [T,F,F,T,F] t225 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t225
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [F,F,T,F] t222 = true := checkShortTree_node_of h223_ok t224_ok t225_ok
private def t226 : ShortTree := PF
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [T,F,T,F] t226 = true := rfl
private def t220 : ShortTree := SN (some h221) t222 t226
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [F,T,F] t220 = true := checkShortTree_node_of h221_ok t222_ok t226_ok
private def t227 : ShortTree := (PR 0 0)
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [T,T,F] t227 = true := rfl
private def t218 : ShortTree := SN (some h219) t220 t227
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [T,F] t218 = true := checkShortTree_node_of h219_ok t220_ok t227_ok
private def t215 : ShortTree := SN (some h216) t217 t218
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [F] t215 = true := checkShortTree_node_of h216_ok t217_ok t218_ok
private def t228 : ShortTree := (PR 0 0)
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [T] t228 = true := rfl
private def t214 : ShortTree := SN none t215 t228
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_1035 0 F [] t214 = true := checkShortTree_node_of rfl t215_ok t228_ok
private theorem st_1035_ok : ∃ st mv, certSigmaS10Tbl.get 1035 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1035) (mv := MF 0 F (LS (SW 1914 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t214) rfl (checkSigmaMove_freeze_of rfl rfl t214_ok)

private def st_1036 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 0)
private def h231 : HereWit := (HS (SW 1838 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h231_ok : checkHereWit certSigmaS10Tbl st_1036 0 [F] h231 = true := rfl
private def t232 : ShortTree := (PR 0 0)
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [F,F] t232 = true := rfl
private def h234 : HereWit := (DF 0)
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_1036 0 [T,F] h234 = true := rfl
private def h236 : HereWit := (DF 0)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_1036 0 [F,T,F] h236 = true := rfl
private def h238 : HereWit := (DF 0)
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_1036 0 [F,F,T,F] h238 = true := rfl
private def t239 : ShortTree := PF
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [F,F,F,T,F] t239 = true := rfl
private def t240 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1892 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [T,F,F,T,F] t240 = true := rfl
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [F,F,T,F] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def t241 : ShortTree := PF
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [T,F,T,F] t241 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t241
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [F,T,F] t235 = true := checkShortTree_node_of h236_ok t237_ok t241_ok
private def t242 : ShortTree := (PR 0 0)
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [T,T,F] t242 = true := rfl
private def t233 : ShortTree := SN (some h234) t235 t242
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [T,F] t233 = true := checkShortTree_node_of h234_ok t235_ok t242_ok
private def t230 : ShortTree := SN (some h231) t232 t233
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [F] t230 = true := checkShortTree_node_of h231_ok t232_ok t233_ok
private def t243 : ShortTree := (PR 0 0)
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [T] t243 = true := rfl
private def t229 : ShortTree := SN none t230 t243
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_1036 0 F [] t229 = true := checkShortTree_node_of rfl t230_ok t243_ok
private theorem st_1036_ok : ∃ st mv, certSigmaS10Tbl.get 1036 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1036) (mv := MF 0 F (LS (SW 1915 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t229) rfl (checkSigmaMove_freeze_of rfl rfl t229_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 1916 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1037 sl3 = true := rfl

private def st_1038 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 0)
private def t244 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1903 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_1038 0 F [] t244 = true := rfl
private theorem st_1038_ok : ∃ st mv, certSigmaS10Tbl.get 1038 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1038) (mv := MF 0 F (LS (SW 1917 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t244) rfl (checkSigmaMove_freeze_of rfl rfl t244_ok)

private def st_1039 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 1)
private def h247 : HereWit := (DF 0)
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F] h247 = true := rfl
private def t248 : ShortTree := (PR 0 2)
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F] t248 = true := rfl
private def h250 : HereWit := (HS (SW 1040 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h250_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F] h250 = true := rfl
private def h252 : HereWit := (HS (SW 1041 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,T,F] h252 = true := rfl
private def h254 : HereWit := (DF 0)
private theorem h254_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,F,T,F] h254 = true := rfl
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,F,T,F] t255 = true := rfl
private def h257 : HereWit := (DF 0)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F,F,T,F] h257 = true := rfl
private def t258 : ShortTree := (PR 0 2)
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F,F,T,F] t258 = true := rfl
private def t259 : ShortTree := (SN (some (HS (SW 1042 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1043 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1044 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1045 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 1046 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (HS (SW 1047 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF))) (PR 0 2)) PF)
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F,F,T,F] t259 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t259
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,F,T,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t259_ok
private def t253 : ShortTree := SN (some h254) t255 t256
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,T,F] t253 = true := checkShortTree_node_of h254_ok t255_ok t256_ok
private def t260 : ShortTree := PF
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,T,F] t260 = true := rfl
private def t251 : ShortTree := SN (some h252) t253 t260
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F] t251 = true := checkShortTree_node_of h252_ok t253_ok t260_ok
private def h262 : HereWit := (HS (SW 1048 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,T,F] h262 = true := rfl
private def h264 : HereWit := (HS (SW 1049 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,T,T,F] h264 = true := rfl
private def h266 : HereWit := (DF 0)
private theorem h266_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,F,T,T,F] h266 = true := rfl
private def t267 : ShortTree := PF
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,F,T,T,F] t267 = true := rfl
private def h269 : HereWit := (HS (SW 1050 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h269_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F,F,T,T,F] h269 = true := rfl
private def t270 : ShortTree := (SN (some (HS (SW 1051 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1052 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1053 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) PF) PF))) PF)
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F,F,T,T,F] t270 = true := rfl
private def t271 : ShortTree := (SN (some (HS (SW 1054 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1055 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1056 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (HS (SW 1057 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF) PF)) PF)
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F,F,T,T,F] t271 = true := rfl
private def t268 : ShortTree := SN (some h269) t270 t271
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,F,T,T,F] t268 = true := checkShortTree_node_of h269_ok t270_ok t271_ok
private def t265 : ShortTree := SN (some h266) t267 t268
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,T,T,F] t265 = true := checkShortTree_node_of h266_ok t267_ok t268_ok
private def h273 : HereWit := (HS (SW 1058 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F,T,T,F] h273 = true := rfl
private def h275 : HereWit := (HS (SW 1059 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,T,F,T,T,F] h275 = true := rfl
private def t276 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 1060 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1061 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1062 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) (SN (some (HS (SW 1063 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1064 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1065 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF)) PF)))
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,T,F,T,T,F] t276 = true := rfl
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,T,F,T,T,F] t277 = true := rfl
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F,T,T,F] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def t278 : ShortTree := PF
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F,T,T,F] t278 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t278
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,T,T,F] t272 = true := checkShortTree_node_of h273_ok t274_ok t278_ok
private def t263 : ShortTree := SN (some h264) t265 t272
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,T,F] t263 = true := checkShortTree_node_of h264_ok t265_ok t272_ok
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,T,F] t279 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t279
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F] t261 = true := checkShortTree_node_of h262_ok t263_ok t279_ok
private def t249 : ShortTree := SN (some h250) t251 t261
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F] t249 = true := checkShortTree_node_of h250_ok t251_ok t261_ok
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def h281 : HereWit := (HS (SW 1066 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h281_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T] h281 = true := rfl
private def h283 : HereWit := (HS (SW 1067 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,T] h283 = true := rfl
private def h285 : HereWit := (DF 0)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,F,T] h285 = true := rfl
private def t286 : ShortTree := PF
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,F,T] t286 = true := rfl
private def h288 : HereWit := (HS (SW 1068 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h288_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F,F,T] h288 = true := rfl
private def t289 : ShortTree := (SN (some (HS (SW 1069 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1070 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1071 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1072 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1073 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1074 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) PF))) PF)
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F,F,T] t289 = true := rfl
private def h291 : HereWit := (HS (SW 1075 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,T,F,F,T] h291 = true := rfl
private def h293 : HereWit := (HS (SW 1076 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,T,T,F,F,T] h293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 1077 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1078 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1079 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) (SN (some (HS (SW 1080 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1081 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1082 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF)) PF)))
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,T,T,F,F,T] t294 = true := rfl
private def t295 : ShortTree := (SN (some (HS (SW 1083 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1084 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1085 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1086 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,T,T,F,F,T] t295 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,T,F,F,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t296 : ShortTree := PF
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,T,F,F,T] t296 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t296
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F,F,T] t290 = true := checkShortTree_node_of h291_ok t292_ok t296_ok
private def t287 : ShortTree := SN (some h288) t289 t290
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,F,T] t287 = true := checkShortTree_node_of h288_ok t289_ok t290_ok
private def t284 : ShortTree := SN (some h285) t286 t287
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,T] t284 = true := checkShortTree_node_of h285_ok t286_ok t287_ok
private def t297 : ShortTree := (PR 0 2)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,T] t297 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t297
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T] t282 = true := checkShortTree_node_of h283_ok t284_ok t297_ok
private def h299 : HereWit := (HS (SW 1087 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,T] h299 = true := rfl
private def h301 : HereWit := (HS (SW 1088 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h301_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,T,T] h301 = true := rfl
private def h303 : HereWit := (DF 0)
private theorem h303_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,F,T,T] h303 = true := rfl
private def t304 : ShortTree := PF
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,F,T,T] t304 = true := rfl
private def h306 : HereWit := (HS (SW 1089 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h306_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F,F,T,T] h306 = true := rfl
private def t307 : ShortTree := (SN (some (HS (SW 1090 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1091 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1092 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F,F,T,T] t307 = true := rfl
private def t308 : ShortTree := (SN (some (HS (SW 1093 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1094 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1095 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1096 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1097 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1098 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) PF)) PF)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F,F,T,T] t308 = true := rfl
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,F,T,T] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t302 : ShortTree := SN (some h303) t304 t305
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,T,T] t302 = true := checkShortTree_node_of h303_ok t304_ok t305_ok
private def h310 : HereWit := (HS (SW 1099 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F,T,T] h310 = true := rfl
private def h312 : HereWit := (HS (SW 1100 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,T,F,T,T] h312 = true := rfl
private def h314 : HereWit := (DF 0)
private theorem h314_ok : checkHereWit certSigmaS10Tbl st_1039 1 [F,F,T,F,T,T] h314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,F,T,F,T,T] t315 = true := rfl
private def h317 : HereWit := (HS (SW 1101 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_1039 1 [T,F,F,T,F,T,T] h317 = true := rfl
private def t318 : ShortTree := (SN (some (HS (SW 1102 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1103 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1104 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF))) PF)
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F,F,T,F,T,T] t318 = true := rfl
private def t319 : ShortTree := (SN (some (HS (SW 1105 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1106 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1107 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) PF) PF)) PF)
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F,F,T,F,T,T] t319 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,F,T,F,T,T] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,F,T,F,T,T] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,T,F,T,T] t320 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t320
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,F,T,T] t311 = true := checkShortTree_node_of h312_ok t313_ok t320_ok
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,F,T,T] t321 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t321
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,F,T,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t321_ok
private def t300 : ShortTree := SN (some h301) t302 t309
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [F,T,T] t300 = true := checkShortTree_node_of h301_ok t302_ok t309_ok
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T,T] t322 = true := rfl
private def t298 : ShortTree := SN (some h299) t300 t322
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T,T] t298 = true := checkShortTree_node_of h299_ok t300_ok t322_ok
private def t280 : ShortTree := SN (some h281) t282 t298
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [T] t280 = true := checkShortTree_node_of h281_ok t282_ok t298_ok
private def t245 : ShortTree := SN none t246 t280
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_1039 1 F [] t245 = true := checkShortTree_node_of rfl t246_ok t280_ok
private theorem st_1039_ok : ∃ st mv, certSigmaS10Tbl.get 1039 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1039) (mv := MF 1 F (LS (SW 1918 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t245) rfl (checkSigmaMove_freeze_of rfl rfl t245_ok)

private def st_1040 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F] [F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F]] [] [F])] 0)
private def h325 : HereWit := (DF 0)
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_1040 0 [F] h325 = true := rfl
private def t326 : ShortTree := (PR 0 0)
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [F,F] t326 = true := rfl
private def h328 : HereWit := (DF 0)
private theorem h328_ok : checkHereWit certSigmaS10Tbl st_1040 0 [T,F] h328 = true := rfl
private def t329 : ShortTree := (PR 0 0)
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [F,T,F] t329 = true := rfl
private def h331 : HereWit := (HS (SW 1920 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_1040 0 [T,T,F] h331 = true := rfl
private def t332 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1921 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF))) (PR 0 0))
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [F,T,T,F] t332 = true := rfl
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [T,T,T,F] t333 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [T,T,F] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t327 : ShortTree := SN (some h328) t329 t330
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [T,F] t327 = true := checkShortTree_node_of h328_ok t329_ok t330_ok
private def t324 : ShortTree := SN (some h325) t326 t327
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [F] t324 = true := checkShortTree_node_of h325_ok t326_ok t327_ok
private def t334 : ShortTree := (PR 0 0)
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [T] t334 = true := rfl
private def t323 : ShortTree := SN none t324 t334
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1040 0 F [] t323 = true := checkShortTree_node_of rfl t324_ok t334_ok
private theorem st_1040_ok : ∃ st mv, certSigmaS10Tbl.get 1040 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1040) (mv := MF 0 F (LS (SW 1919 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t323) rfl (checkSigmaMove_freeze_of rfl rfl t323_ok)

private def st_1041 : SState := (SS [(SF [0] [] [F,T,F,F] [F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F] [F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F] [F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F]] [] [F])] 0)
private def t336 : ShortTree := (PR 0 0)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [F] t336 = true := rfl
private def h338 : HereWit := (DF 0)
private theorem h338_ok : checkHereWit certSigmaS10Tbl st_1041 0 [T] h338 = true := rfl
private def t339 : ShortTree := (PR 0 0)
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [F,T] t339 = true := rfl
private def h341 : HereWit := (HS (SW 1923 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_1041 0 [T,T] h341 = true := rfl
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_1041 0 [F,T,T] h343 = true := rfl
private def h345 : HereWit := (DF 0)
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_1041 0 [F,F,T,T] h345 = true := rfl
private def t346 : ShortTree := PF
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [F,F,F,T,T] t346 = true := rfl
private def h348 : HereWit := (DF 0)
private theorem h348_ok : checkHereWit certSigmaS10Tbl st_1041 0 [T,F,F,T,T] h348 = true := rfl
private def t349 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [F,T,F,F,T,T] t349 = true := rfl
private def t350 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1924 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [T,T,F,F,T,T] t350 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t350
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [T,F,F,T,T] t347 = true := checkShortTree_node_of h348_ok t349_ok t350_ok
private def t344 : ShortTree := SN (some h345) t346 t347
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [F,F,T,T] t344 = true := checkShortTree_node_of h345_ok t346_ok t347_ok
private def t351 : ShortTree := (PR 0 0)
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [T,F,T,T] t351 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t351
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [F,T,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t351_ok
private def t352 : ShortTree := PF
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [T,T,T] t352 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t352
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [T,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t352_ok
private def t337 : ShortTree := SN (some h338) t339 t340
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [T] t337 = true := checkShortTree_node_of h338_ok t339_ok t340_ok
private def t335 : ShortTree := SN none t336 t337
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1041 0 F [] t335 = true := checkShortTree_node_of rfl t336_ok t337_ok
private theorem st_1041_ok : ∃ st mv, certSigmaS10Tbl.get 1041 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1041) (mv := MF 0 F (LS (SW 1922 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t335) rfl (checkSigmaMove_freeze_of rfl rfl t335_ok)

private def st_1042 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] [F])] 0)
private def h355 : HereWit := (DF 0)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_1042 0 [F] h355 = true := rfl
private def t356 : ShortTree := (PR 0 0)
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_1042 0 F [F,F] t356 = true := rfl
private def h358 : HereWit := (DF 0)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_1042 0 [T,F] h358 = true := rfl
private def t359 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1042 0 F [F,T,F] t359 = true := rfl
private def t360 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1926 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1927 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1042 0 F [T,T,F] t360 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1042 0 F [T,F] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_1042 0 F [F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t361 : ShortTree := (PR 0 0)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_1042 0 F [T] t361 = true := rfl
private def t353 : ShortTree := SN none t354 t361
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_1042 0 F [] t353 = true := checkShortTree_node_of rfl t354_ok t361_ok
private theorem st_1042_ok : ∃ st mv, certSigmaS10Tbl.get 1042 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1042) (mv := MF 0 F (LS (SW 1925 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t353) rfl (checkSigmaMove_freeze_of rfl rfl t353_ok)

private def st_1043 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [] [F])] 0)
private def t363 : ShortTree := (PL 0 0)
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [F] t363 = true := rfl
private def h365 : HereWit := (DF 0)
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_1043 0 [T] h365 = true := rfl
private def h367 : HereWit := (DF 0)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_1043 0 [T,F] h367 = true := rfl
private def t368 : ShortTree := (PL 0 0)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [T,F,F] t368 = true := rfl
private def h370 : HereWit := (DF 0)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_1043 0 [T,F,T] h370 = true := rfl
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [T,F,T,F] t371 = true := rfl
private def t372 : ShortTree := (SN (some (HS (SW 1929 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1930 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF)) PF) PF))) PF) PF)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [T,F,T,T] t372 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [T,F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [T,F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t373 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [T,T] t373 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t373
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [T] t364 = true := checkShortTree_node_of h365_ok t366_ok t373_ok
private def t362 : ShortTree := SN none t363 t364
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1043 0 T [] t362 = true := checkShortTree_node_of rfl t363_ok t364_ok
private theorem st_1043_ok : ∃ st mv, certSigmaS10Tbl.get 1043 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1043) (mv := MF 0 T (LS (SW 1928 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t362) rfl (checkSigmaMove_freeze_of rfl rfl t362_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LS (SW 1931 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 1))) PF) PF))) (PL 1 1))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1044 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 1932 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1045 sl5 = true := rfl

private def st_1046 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 0)
private def t375 : ShortTree := (PR 0 0)
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [F] t375 = true := rfl
private def h377 : HereWit := (HS (SW 1934 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_1046 0 [T] h377 = true := rfl
private def h379 : HereWit := (DF 0)
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_1046 0 [F,T] h379 = true := rfl
private def h381 : HereWit := (DF 0)
private theorem h381_ok : checkHereWit certSigmaS10Tbl st_1046 0 [F,F,T] h381 = true := rfl
private def t382 : ShortTree := PF
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [F,F,F,T] t382 = true := rfl
private def h384 : HereWit := (DF 0)
private theorem h384_ok : checkHereWit certSigmaS10Tbl st_1046 0 [T,F,F,T] h384 = true := rfl
private def t385 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [F,T,F,F,T] t385 = true := rfl
private def t386 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1935 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [T,T,F,F,T] t386 = true := rfl
private def t383 : ShortTree := SN (some h384) t385 t386
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [T,F,F,T] t383 = true := checkShortTree_node_of h384_ok t385_ok t386_ok
private def t380 : ShortTree := SN (some h381) t382 t383
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [F,F,T] t380 = true := checkShortTree_node_of h381_ok t382_ok t383_ok
private def t387 : ShortTree := (PR 0 0)
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [T,F,T] t387 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t387
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [F,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t387_ok
private def t388 : ShortTree := (PR 0 0)
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [T,T] t388 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t388
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [T] t376 = true := checkShortTree_node_of h377_ok t378_ok t388_ok
private def t374 : ShortTree := SN none t375 t376
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_1046 0 F [] t374 = true := checkShortTree_node_of rfl t375_ok t376_ok
private theorem st_1046_ok : ∃ st mv, certSigmaS10Tbl.get 1046 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1046) (mv := MF 0 F (LS (SW 1933 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t374) rfl (checkSigmaMove_freeze_of rfl rfl t374_ok)

private def st_1047 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 0)
private def h391 : HereWit := (DF 0)
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_1047 0 [F] h391 = true := rfl
private def t392 : ShortTree := (PR 0 0)
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_1047 0 F [F,F] t392 = true := rfl
private def h394 : HereWit := (DF 0)
private theorem h394_ok : checkHereWit certSigmaS10Tbl st_1047 0 [T,F] h394 = true := rfl
private def t395 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_1047 0 F [F,T,F] t395 = true := rfl
private def t396 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1937 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1938 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_1047 0 F [T,T,F] t396 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1047 0 F [T,F] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t390 : ShortTree := SN (some h391) t392 t393
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1047 0 F [F] t390 = true := checkShortTree_node_of h391_ok t392_ok t393_ok
private def t397 : ShortTree := (PR 0 0)
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_1047 0 F [T] t397 = true := rfl
private def t389 : ShortTree := SN none t390 t397
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_1047 0 F [] t389 = true := checkShortTree_node_of rfl t390_ok t397_ok
private theorem st_1047_ok : ∃ st mv, certSigmaS10Tbl.get 1047 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1047) (mv := MF 0 F (LS (SW 1936 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t389) rfl (checkSigmaMove_freeze_of rfl rfl t389_ok)

private def st_1048 : SState := (SS [(SF [0] [] [T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F] [F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F]] [] [F])] 0)
private def t399 : ShortTree := (PL 0 0)
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [F] t399 = true := rfl
private def h401 : HereWit := (HS (SW 1940 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h401_ok : checkHereWit certSigmaS10Tbl st_1048 0 [T] h401 = true := rfl
private def h403 : HereWit := (HS (SW 1920 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_1048 0 [T,F] h403 = true := rfl
private def h405 : HereWit := (DF 0)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_1048 0 [T,F,F] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,F,F,F] t406 = true := rfl
private def h408 : HereWit := (DF 1)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_1048 0 [T,F,F,T] h408 = true := rfl
private def t409 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1941 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,F,F,T,F] t409 = true := rfl
private def t410 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,F,F,T,T] t410 = true := rfl
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,F,F,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,F,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t411 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF) PF))) PF) PF))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,F,T] t411 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t411
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t411_ok
private def t412 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T,T] t412 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t412
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [T] t400 = true := checkShortTree_node_of h401_ok t402_ok t412_ok
private def t398 : ShortTree := SN none t399 t400
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_1048 0 T [] t398 = true := checkShortTree_node_of rfl t399_ok t400_ok
private theorem st_1048_ok : ∃ st mv, certSigmaS10Tbl.get 1048 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1048) (mv := MF 0 T (LS (SW 1939 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t398) rfl (checkSigmaMove_freeze_of rfl rfl t398_ok)

private def st_1049 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F]] [] [F])] 0)
private def t414 : ShortTree := (PL 0 0)
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [F] t414 = true := rfl
private def h416 : HereWit := (HS (SW 1943 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_1049 0 [T] h416 = true := rfl
private def h418 : HereWit := (DF 0)
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_1049 0 [T,F] h418 = true := rfl
private def h420 : HereWit := (DF 0)
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_1049 0 [T,F,F] h420 = true := rfl
private def t421 : ShortTree := PF
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,F,F,F] t421 = true := rfl
private def h423 : HereWit := (DF 0)
private theorem h423_ok : checkHereWit certSigmaS10Tbl st_1049 0 [T,F,F,T] h423 = true := rfl
private def t424 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1944 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,F,F,T,F] t424 = true := rfl
private def t425 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,F,F,T,T] t425 = true := rfl
private def t422 : ShortTree := SN (some h423) t424 t425
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,F,F,T] t422 = true := checkShortTree_node_of h423_ok t424_ok t425_ok
private def t419 : ShortTree := SN (some h420) t421 t422
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,F,F] t419 = true := checkShortTree_node_of h420_ok t421_ok t422_ok
private def t426 : ShortTree := (PL 1 1)
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,F,T] t426 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t426
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,F] t417 = true := checkShortTree_node_of h418_ok t419_ok t426_ok
private def t427 : ShortTree := (PL 1 1)
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T,T] t427 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t427
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [T] t415 = true := checkShortTree_node_of h416_ok t417_ok t427_ok
private def t413 : ShortTree := SN none t414 t415
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_1049 0 T [] t413 = true := checkShortTree_node_of rfl t414_ok t415_ok
private theorem st_1049_ok : ∃ st mv, certSigmaS10Tbl.get 1049 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1049) (mv := MF 0 T (LS (SW 1942 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t413) rfl (checkSigmaMove_freeze_of rfl rfl t413_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 1945 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1050 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 1946 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1051 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LS (SW 1947 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1052 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 T (LS (SW 1948 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1053 sl9 = true := rfl

private def st_1054 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [] [F])] 0)
private def t429 : ShortTree := (PR 0 0)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [F] t429 = true := rfl
private def h431 : HereWit := (DF 0)
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_1054 0 [T] h431 = true := rfl
private def h433 : HereWit := (DF 0)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_1054 0 [F,T] h433 = true := rfl
private def h435 : HereWit := (DF 0)
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_1054 0 [F,F,T] h435 = true := rfl
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [F,F,F,T] t436 = true := rfl
private def h438 : HereWit := (HS (SW 1950 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_1054 0 [T,F,F,T] h438 = true := rfl
private def t439 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [F,T,F,F,T] t439 = true := rfl
private def t440 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1951 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [T,T,F,F,T] t440 = true := rfl
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [T,F,F,T] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t434 : ShortTree := SN (some h435) t436 t437
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [F,F,T] t434 = true := checkShortTree_node_of h435_ok t436_ok t437_ok
private def t441 : ShortTree := (PR 0 0)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [T,F,T] t441 = true := rfl
private def t432 : ShortTree := SN (some h433) t434 t441
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [F,T] t432 = true := checkShortTree_node_of h433_ok t434_ok t441_ok
private def t442 : ShortTree := (PR 0 0)
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [T,T] t442 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t442
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [T] t430 = true := checkShortTree_node_of h431_ok t432_ok t442_ok
private def t428 : ShortTree := SN none t429 t430
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_1054 0 F [] t428 = true := checkShortTree_node_of rfl t429_ok t430_ok
private theorem st_1054_ok : ∃ st mv, certSigmaS10Tbl.get 1054 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1054) (mv := MF 0 F (LS (SW 1949 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t428) rfl (checkSigmaMove_freeze_of rfl rfl t428_ok)

private def st_1055 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 0)
private def t444 : ShortTree := (PL 0 0)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [F] t444 = true := rfl
private def h446 : HereWit := (DF 0)
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_1055 0 [T] h446 = true := rfl
private def h448 : HereWit := (HS (SW 1921 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_1055 0 [T,F] h448 = true := rfl
private def h450 : HereWit := (DF 0)
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_1055 0 [T,F,F] h450 = true := rfl
private def t451 : ShortTree := PF
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,F,F,F] t451 = true := rfl
private def h453 : HereWit := (DF 0)
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_1055 0 [T,F,F,T] h453 = true := rfl
private def t454 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1953 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,F,F,T,F] t454 = true := rfl
private def t455 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,F,F,T,T] t455 = true := rfl
private def t452 : ShortTree := SN (some h453) t454 t455
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,F,F,T] t452 = true := checkShortTree_node_of h453_ok t454_ok t455_ok
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,F,F] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def t456 : ShortTree := (PL 0 0)
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,F,T] t456 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t456
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t456_ok
private def t457 : ShortTree := (PL 0 0)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T,T] t457 = true := rfl
private def t445 : ShortTree := SN (some h446) t447 t457
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [T] t445 = true := checkShortTree_node_of h446_ok t447_ok t457_ok
private def t443 : ShortTree := SN none t444 t445
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_1055 0 T [] t443 = true := checkShortTree_node_of rfl t444_ok t445_ok
private theorem st_1055_ok : ∃ st mv, certSigmaS10Tbl.get 1055 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1055) (mv := MF 0 T (LS (SW 1952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t443) rfl (checkSigmaMove_freeze_of rfl rfl t443_ok)

private def st_1056 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 0)
private def t459 : ShortTree := (PL 0 0)
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [F] t459 = true := rfl
private def h461 : HereWit := (HS (SW 1955 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_1056 0 [T] h461 = true := rfl
private def h463 : HereWit := (DF 0)
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_1056 0 [T,F] h463 = true := rfl
private def h465 : HereWit := (DF 0)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_1056 0 [T,F,F] h465 = true := rfl
private def t466 : ShortTree := PF
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,F,F,F] t466 = true := rfl
private def h468 : HereWit := (DF 0)
private theorem h468_ok : checkHereWit certSigmaS10Tbl st_1056 0 [T,F,F,T] h468 = true := rfl
private def t469 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1956 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,F,F,T,F] t469 = true := rfl
private def t470 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,F,F,T,T] t470 = true := rfl
private def t467 : ShortTree := SN (some h468) t469 t470
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,F,F,T] t467 = true := checkShortTree_node_of h468_ok t469_ok t470_ok
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,F,F] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t471 : ShortTree := (PL 0 0)
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,F,T] t471 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t471
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,F] t462 = true := checkShortTree_node_of h463_ok t464_ok t471_ok
private def t472 : ShortTree := (PL 0 0)
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T,T] t472 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t472
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [T] t460 = true := checkShortTree_node_of h461_ok t462_ok t472_ok
private def t458 : ShortTree := SN none t459 t460
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_1056 0 T [] t458 = true := checkShortTree_node_of rfl t459_ok t460_ok
private theorem st_1056_ok : ∃ st mv, certSigmaS10Tbl.get 1056 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1056) (mv := MF 0 T (LS (SW 1954 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t458) rfl (checkSigmaMove_freeze_of rfl rfl t458_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 1957 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1057 sl10 = true := rfl

private def st_1058 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F]] [] [F])] 0)
private def h475 : HereWit := (DF 0)
private theorem h475_ok : checkHereWit certSigmaS10Tbl st_1058 0 [F] h475 = true := rfl
private def t476 : ShortTree := (PR 0 0)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_1058 0 F [F,F] t476 = true := rfl
private def h478 : HereWit := (DF 0)
private theorem h478_ok : checkHereWit certSigmaS10Tbl st_1058 0 [T,F] h478 = true := rfl
private def t479 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1926 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1937 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF))) (PR 0 0)) PF))) PF)
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_1058 0 F [F,T,F] t479 = true := rfl
private def t480 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1959 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_1058 0 F [T,T,F] t480 = true := rfl
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1058 0 F [T,F] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t474 : ShortTree := SN (some h475) t476 t477
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_1058 0 F [F] t474 = true := checkShortTree_node_of h475_ok t476_ok t477_ok
private def t481 : ShortTree := (PR 0 0)
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_1058 0 F [T] t481 = true := rfl
private def t473 : ShortTree := SN none t474 t481
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_1058 0 F [] t473 = true := checkShortTree_node_of rfl t474_ok t481_ok
private theorem st_1058_ok : ∃ st mv, certSigmaS10Tbl.get 1058 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1058) (mv := MF 0 F (LS (SW 1958 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t473) rfl (checkSigmaMove_freeze_of rfl rfl t473_ok)

private def st_1059 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F]] [] [F])] 0)
private def t483 : ShortTree := (PL 0 0)
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_1059 0 T [F] t483 = true := rfl
private def h485 : HereWit := (DF 0)
private theorem h485_ok : checkHereWit certSigmaS10Tbl st_1059 0 [T] h485 = true := rfl
private def t486 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1961 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 0)) PF)) PF) PF))) PF) PF)))
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_1059 0 T [T,F] t486 = true := rfl
private def h488 : HereWit := (DF 0)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_1059 0 [T,T] h488 = true := rfl
private def t489 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1962 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1963 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_1059 0 T [T,T,F] t489 = true := rfl
private def t490 : ShortTree := PF
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_1059 0 T [T,T,T] t490 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_1059 0 T [T,T] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t484 : ShortTree := SN (some h485) t486 t487
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1059 0 T [T] t484 = true := checkShortTree_node_of h485_ok t486_ok t487_ok
private def t482 : ShortTree := SN none t483 t484
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1059 0 T [] t482 = true := checkShortTree_node_of rfl t483_ok t484_ok
private theorem st_1059_ok : ∃ st mv, certSigmaS10Tbl.get 1059 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1059) (mv := MF 0 T (LS (SW 1960 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t482) rfl (checkSigmaMove_freeze_of rfl rfl t482_ok)

private def st_1060 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def h493 : HereWit := (DF 0)
private theorem h493_ok : checkHereWit certSigmaS10Tbl st_1060 0 [F] h493 = true := rfl
private def t494 : ShortTree := (PR 0 0)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [F,F] t494 = true := rfl
private def h496 : HereWit := (DF 0)
private theorem h496_ok : checkHereWit certSigmaS10Tbl st_1060 0 [T,F] h496 = true := rfl
private def t497 : ShortTree := (PR 0 0)
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [F,T,F] t497 = true := rfl
private def h499 : HereWit := (HS (SW 1941 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_1060 0 [T,T,F] h499 = true := rfl
private def t500 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1953 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [F,T,T,F] t500 = true := rfl
private def t501 : ShortTree := PF
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [T,T,T,F] t501 = true := rfl
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [T,T,F] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def t495 : ShortTree := SN (some h496) t497 t498
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [T,F] t495 = true := checkShortTree_node_of h496_ok t497_ok t498_ok
private def t492 : ShortTree := SN (some h493) t494 t495
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [F] t492 = true := checkShortTree_node_of h493_ok t494_ok t495_ok
private def t502 : ShortTree := (PR 0 0)
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [T] t502 = true := rfl
private def t491 : ShortTree := SN none t492 t502
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1060 0 F [] t491 = true := checkShortTree_node_of rfl t492_ok t502_ok
private theorem st_1060_ok : ∃ st mv, certSigmaS10Tbl.get 1060 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1060) (mv := MF 0 F (LS (SW 1964 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t491) rfl (checkSigmaMove_freeze_of rfl rfl t491_ok)

private def st_1061 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def t504 : ShortTree := (PR 0 0)
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [F] t504 = true := rfl
private def h506 : HereWit := (DF 0)
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_1061 0 [T] h506 = true := rfl
private def t507 : ShortTree := (PR 0 0)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [F,T] t507 = true := rfl
private def h509 : HereWit := (DF 0)
private theorem h509_ok : checkHereWit certSigmaS10Tbl st_1061 0 [T,T] h509 = true := rfl
private def h511 : HereWit := (DF 0)
private theorem h511_ok : checkHereWit certSigmaS10Tbl st_1061 0 [F,T,T] h511 = true := rfl
private def h513 : HereWit := (DF 0)
private theorem h513_ok : checkHereWit certSigmaS10Tbl st_1061 0 [F,F,T,T] h513 = true := rfl
private def t514 : ShortTree := PF
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [F,F,F,T,T] t514 = true := rfl
private def t515 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1966 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [T,F,F,T,T] t515 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t515
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [F,F,T,T] t512 = true := checkShortTree_node_of h513_ok t514_ok t515_ok
private def t516 : ShortTree := (PR 0 0)
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [T,F,T,T] t516 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t516
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [F,T,T] t510 = true := checkShortTree_node_of h511_ok t512_ok t516_ok
private def t517 : ShortTree := PF
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [T,T,T] t517 = true := rfl
private def t508 : ShortTree := SN (some h509) t510 t517
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [T,T] t508 = true := checkShortTree_node_of h509_ok t510_ok t517_ok
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [T] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t503 : ShortTree := SN none t504 t505
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1061 0 F [] t503 = true := checkShortTree_node_of rfl t504_ok t505_ok
private theorem st_1061_ok : ∃ st mv, certSigmaS10Tbl.get 1061 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1061) (mv := MF 0 F (LS (SW 1965 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t503) rfl (checkSigmaMove_freeze_of rfl rfl t503_ok)

private def st_1062 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def h520 : HereWit := (DF 0)
private theorem h520_ok : checkHereWit certSigmaS10Tbl st_1062 0 [F] h520 = true := rfl
private def t521 : ShortTree := (PR 0 0)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_1062 0 F [F,F] t521 = true := rfl
private def h523 : HereWit := (DF 0)
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_1062 0 [T,F] h523 = true := rfl
private def t524 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1938 1 2 0 0 [0,2,3,4,1,5,6,7])))) PF))) (PR 0 0)) PF))) PF)
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_1062 0 F [F,T,F] t524 = true := rfl
private def t525 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1959 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_1062 0 F [T,T,F] t525 = true := rfl
private def t522 : ShortTree := SN (some h523) t524 t525
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1062 0 F [T,F] t522 = true := checkShortTree_node_of h523_ok t524_ok t525_ok
private def t519 : ShortTree := SN (some h520) t521 t522
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1062 0 F [F] t519 = true := checkShortTree_node_of h520_ok t521_ok t522_ok
private def t526 : ShortTree := (PR 0 0)
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_1062 0 F [T] t526 = true := rfl
private def t518 : ShortTree := SN none t519 t526
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_1062 0 F [] t518 = true := checkShortTree_node_of rfl t519_ok t526_ok
private theorem st_1062_ok : ∃ st mv, certSigmaS10Tbl.get 1062 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1062) (mv := MF 0 F (LS (SW 1967 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def st_1063 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def t527 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1969 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_1063 0 F [] t527 = true := rfl
private theorem st_1063_ok : ∃ st mv, certSigmaS10Tbl.get 1063 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1063) (mv := MF 0 F (LS (SW 1968 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t527) rfl (checkSigmaMove_freeze_of rfl rfl t527_ok)

private def st_1064 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def t529 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1927 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF) (PR 0 0)))
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1064 0 F [F] t529 = true := rfl
private def t530 : ShortTree := (PR 0 0)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_1064 0 F [T] t530 = true := rfl
private def t528 : ShortTree := SN none t529 t530
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_1064 0 F [] t528 = true := checkShortTree_node_of rfl t529_ok t530_ok
private theorem st_1064_ok : ∃ st mv, certSigmaS10Tbl.get 1064 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1064) (mv := MF 0 F (LS (SW 1970 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t528) rfl (checkSigmaMove_freeze_of rfl rfl t528_ok)

private def st_1065 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 0)
private def t532 : ShortTree := (PL 0 0)
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_1065 0 T [F] t532 = true := rfl
private def h534 : HereWit := (DF 0)
private theorem h534_ok : checkHereWit certSigmaS10Tbl st_1065 0 [T] h534 = true := rfl
private def t535 : ShortTree := (PL 0 0)
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_1065 0 T [T,F] t535 = true := rfl
private def h537 : HereWit := (DF 0)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_1065 0 [T,T] h537 = true := rfl
private def t538 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1972 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1973 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_1065 0 T [T,T,F] t538 = true := rfl
private def t539 : ShortTree := PF
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_1065 0 T [T,T,T] t539 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_1065 0 T [T,T] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t533 : ShortTree := SN (some h534) t535 t536
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_1065 0 T [T] t533 = true := checkShortTree_node_of h534_ok t535_ok t536_ok
private def t531 : ShortTree := SN none t532 t533
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1065 0 T [] t531 = true := checkShortTree_node_of rfl t532_ok t533_ok
private theorem st_1065_ok : ∃ st mv, certSigmaS10Tbl.get 1065 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1065) (mv := MF 0 T (LS (SW 1971 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t531) rfl (checkSigmaMove_freeze_of rfl rfl t531_ok)

private def st_1066 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F] [F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 0)
private def h542 : HereWit := (DF 0)
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_1066 0 [F] h542 = true := rfl
private def t543 : ShortTree := (PR 0 0)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [F,F] t543 = true := rfl
private def h545 : HereWit := (DF 0)
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_1066 0 [T,F] h545 = true := rfl
private def t546 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 1934 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [F,T,F] t546 = true := rfl
private def h548 : HereWit := (HS (SW 1940 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h548_ok : checkHereWit certSigmaS10Tbl st_1066 0 [T,T,F] h548 = true := rfl
private def h550 : HereWit := (HS (SW 1943 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_1066 0 [F,T,T,F] h550 = true := rfl
private def t551 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1955 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [F,F,T,T,F] t551 = true := rfl
private def t552 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [T,F,T,T,F] t552 = true := rfl
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [F,T,T,F] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t553 : ShortTree := PF
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [T,T,T,F] t553 = true := rfl
private def t547 : ShortTree := SN (some h548) t549 t553
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [T,T,F] t547 = true := checkShortTree_node_of h548_ok t549_ok t553_ok
private def t544 : ShortTree := SN (some h545) t546 t547
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [T,F] t544 = true := checkShortTree_node_of h545_ok t546_ok t547_ok
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [F] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def t554 : ShortTree := (PR 0 0)
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [T] t554 = true := rfl
private def t540 : ShortTree := SN none t541 t554
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_1066 0 F [] t540 = true := checkShortTree_node_of rfl t541_ok t554_ok
private theorem st_1066_ok : ∃ st mv, certSigmaS10Tbl.get 1066 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1066) (mv := MF 0 F (LS (SW 1974 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t540) rfl (checkSigmaMove_freeze_of rfl rfl t540_ok)

private def st_1067 : SState := (SS [(SF [0] [] [F,T,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F] [F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F]] [] [F])] 0)
private def t556 : ShortTree := (PR 0 0)
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [F] t556 = true := rfl
private def h558 : HereWit := (DF 0)
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_1067 0 [T] h558 = true := rfl
private def t559 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (HS (SW 1976 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [F,T] t559 = true := rfl
private def h561 : HereWit := (HS (SW 1977 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_1067 0 [T,T] h561 = true := rfl
private def h563 : HereWit := (HS (SW 1978 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_1067 0 [F,T,T] h563 = true := rfl
private def h565 : HereWit := (DF 0)
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_1067 0 [F,F,T,T] h565 = true := rfl
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [F,F,F,T,T] t566 = true := rfl
private def h568 : HereWit := (DF 0)
private theorem h568_ok : checkHereWit certSigmaS10Tbl st_1067 0 [T,F,F,T,T] h568 = true := rfl
private def t569 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [F,T,F,F,T,T] t569 = true := rfl
private def t570 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1979 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 1)))) PF) PF)) PF)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [T,T,F,F,T,T] t570 = true := rfl
private def t567 : ShortTree := SN (some h568) t569 t570
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [T,F,F,T,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t570_ok
private def t564 : ShortTree := SN (some h565) t566 t567
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [F,F,T,T] t564 = true := checkShortTree_node_of h565_ok t566_ok t567_ok
private def t571 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) PF) (PR 0 0))) PF) PF)
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [T,F,T,T] t571 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t571
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [F,T,T] t562 = true := checkShortTree_node_of h563_ok t564_ok t571_ok
private def t572 : ShortTree := PF
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [T,T,T] t572 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t572
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [T,T] t560 = true := checkShortTree_node_of h561_ok t562_ok t572_ok
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [T] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t555 : ShortTree := SN none t556 t557
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_1067 0 F [] t555 = true := checkShortTree_node_of rfl t556_ok t557_ok
private theorem st_1067_ok : ∃ st mv, certSigmaS10Tbl.get 1067 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1067) (mv := MF 0 F (LS (SW 1975 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t555) rfl (checkSigmaMove_freeze_of rfl rfl t555_ok)

private def st_1068 : SState := (SS [(SF [0] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F]] [] [F])] 0)
private def h575 : HereWit := (DF 0)
private theorem h575_ok : checkHereWit certSigmaS10Tbl st_1068 0 [F] h575 = true := rfl
private def t576 : ShortTree := (PR 0 0)
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [F,F] t576 = true := rfl
private def h578 : HereWit := (DF 0)
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_1068 0 [T,F] h578 = true := rfl
private def t579 : ShortTree := (PR 0 0)
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [F,T,F] t579 = true := rfl
private def h581 : HereWit := (DF 0)
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_1068 0 [T,T,F] h581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (HS (SW 1950 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [F,T,T,F] t582 = true := rfl
private def t583 : ShortTree := PF
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [T,T,T,F] t583 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [T,T,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [T,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t574 : ShortTree := SN (some h575) t576 t577
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [F] t574 = true := checkShortTree_node_of h575_ok t576_ok t577_ok
private def t584 : ShortTree := (PR 0 0)
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [T] t584 = true := rfl
private def t573 : ShortTree := SN none t574 t584
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_1068 0 F [] t573 = true := checkShortTree_node_of rfl t574_ok t584_ok
private theorem st_1068_ok : ∃ st mv, certSigmaS10Tbl.get 1068 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1068) (mv := MF 0 F (LS (SW 1980 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t573) rfl (checkSigmaMove_freeze_of rfl rfl t573_ok)

private def st_1069 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F]] [] [F])] 0)
private def t586 : ShortTree := (PL 0 0)
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [F] t586 = true := rfl
private def h588 : HereWit := (DF 0)
private theorem h588_ok : checkHereWit certSigmaS10Tbl st_1069 0 [T] h588 = true := rfl
private def t589 : ShortTree := (PL 0 0)
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,F] t589 = true := rfl
private def h591 : HereWit := (DF 0)
private theorem h591_ok : checkHereWit certSigmaS10Tbl st_1069 0 [T,T] h591 = true := rfl
private def h593 : HereWit := (DF 0)
private theorem h593_ok : checkHereWit certSigmaS10Tbl st_1069 0 [T,T,F] h593 = true := rfl
private def h595 : HereWit := (DF 0)
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_1069 0 [T,T,F,F] h595 = true := rfl
private def t596 : ShortTree := PF
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,T,F,F,F] t596 = true := rfl
private def t597 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1982 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,T,F,F,T] t597 = true := rfl
private def t594 : ShortTree := SN (some h595) t596 t597
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,T,F,F] t594 = true := checkShortTree_node_of h595_ok t596_ok t597_ok
private def t598 : ShortTree := PF
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,T,F,T] t598 = true := rfl
private def t592 : ShortTree := SN (some h593) t594 t598
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,T,F] t592 = true := checkShortTree_node_of h593_ok t594_ok t598_ok
private def t599 : ShortTree := PF
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,T,T] t599 = true := rfl
private def t590 : ShortTree := SN (some h591) t592 t599
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T,T] t590 = true := checkShortTree_node_of h591_ok t592_ok t599_ok
private def t587 : ShortTree := SN (some h588) t589 t590
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [T] t587 = true := checkShortTree_node_of h588_ok t589_ok t590_ok
private def t585 : ShortTree := SN none t586 t587
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_1069 0 T [] t585 = true := checkShortTree_node_of rfl t586_ok t587_ok
private theorem st_1069_ok : ∃ st mv, certSigmaS10Tbl.get 1069 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1069) (mv := MF 0 T (LS (SW 1981 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t585) rfl (checkSigmaMove_freeze_of rfl rfl t585_ok)

private def st_1070 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F]] [] [F])] 0)
private def t601 : ShortTree := (PL 0 0)
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [F] t601 = true := rfl
private def h603 : HereWit := (DF 0)
private theorem h603_ok : checkHereWit certSigmaS10Tbl st_1070 0 [T] h603 = true := rfl
private def t604 : ShortTree := (PL 0 0)
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,F] t604 = true := rfl
private def h606 : HereWit := (DF 0)
private theorem h606_ok : checkHereWit certSigmaS10Tbl st_1070 0 [T,T] h606 = true := rfl
private def h608 : HereWit := (DF 0)
private theorem h608_ok : checkHereWit certSigmaS10Tbl st_1070 0 [T,T,F] h608 = true := rfl
private def h610 : HereWit := (DF 0)
private theorem h610_ok : checkHereWit certSigmaS10Tbl st_1070 0 [T,T,F,F] h610 = true := rfl
private def t611 : ShortTree := PF
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,T,F,F,F] t611 = true := rfl
private def t612 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1969 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,T,F,F,T] t612 = true := rfl
private def t609 : ShortTree := SN (some h610) t611 t612
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,T,F,F] t609 = true := checkShortTree_node_of h610_ok t611_ok t612_ok
private def t613 : ShortTree := PF
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,T,F,T] t613 = true := rfl
private def t607 : ShortTree := SN (some h608) t609 t613
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,T,F] t607 = true := checkShortTree_node_of h608_ok t609_ok t613_ok
private def t614 : ShortTree := PF
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,T,T] t614 = true := rfl
private def t605 : ShortTree := SN (some h606) t607 t614
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T,T] t605 = true := checkShortTree_node_of h606_ok t607_ok t614_ok
private def t602 : ShortTree := SN (some h603) t604 t605
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [T] t602 = true := checkShortTree_node_of h603_ok t604_ok t605_ok
private def t600 : ShortTree := SN none t601 t602
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_1070 0 T [] t600 = true := checkShortTree_node_of rfl t601_ok t602_ok
private theorem st_1070_ok : ∃ st mv, certSigmaS10Tbl.get 1070 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1070) (mv := MF 0 T (LS (SW 1983 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t600) rfl (checkSigmaMove_freeze_of rfl rfl t600_ok)

private def st_1071 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 0)
private def t616 : ShortTree := (PL 0 0)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [F] t616 = true := rfl
private def h618 : HereWit := (DF 0)
private theorem h618_ok : checkHereWit certSigmaS10Tbl st_1071 0 [T] h618 = true := rfl
private def t619 : ShortTree := (PL 0 0)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,F] t619 = true := rfl
private def h621 : HereWit := (DF 0)
private theorem h621_ok : checkHereWit certSigmaS10Tbl st_1071 0 [T,T] h621 = true := rfl
private def h623 : HereWit := (DF 0)
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_1071 0 [T,T,F] h623 = true := rfl
private def h625 : HereWit := (DF 0)
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_1071 0 [T,T,F,F] h625 = true := rfl
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,T,F,F,F] t626 = true := rfl
private def t627 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1985 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,T,F,F,T] t627 = true := rfl
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,T,F,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t628 : ShortTree := PF
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,T,F,T] t628 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t628
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,T,F] t622 = true := checkShortTree_node_of h623_ok t624_ok t628_ok
private def t629 : ShortTree := PF
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,T,T] t629 = true := rfl
private def t620 : ShortTree := SN (some h621) t622 t629
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T,T] t620 = true := checkShortTree_node_of h621_ok t622_ok t629_ok
private def t617 : ShortTree := SN (some h618) t619 t620
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [T] t617 = true := checkShortTree_node_of h618_ok t619_ok t620_ok
private def t615 : ShortTree := SN none t616 t617
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_1071 0 T [] t615 = true := checkShortTree_node_of rfl t616_ok t617_ok
private theorem st_1071_ok : ∃ st mv, certSigmaS10Tbl.get 1071 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1071) (mv := MF 0 T (LS (SW 1984 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t615) rfl (checkSigmaMove_freeze_of rfl rfl t615_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LS (SW 1986 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (PL 1 1))) PF) PF))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1072 sl11 = true := rfl

private def st_1073 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 0)
private def t630 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1988 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) PF))) (PL 0 0))) PF) PF)))
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_1073 0 T [] t630 = true := rfl
private theorem st_1073_ok : ∃ st mv, certSigmaS10Tbl.get 1073 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1073) (mv := MF 0 T (LS (SW 1987 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def st_1074 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 0)
private def t631 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1990 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_1074 0 F [] t631 = true := rfl
private theorem st_1074_ok : ∃ st mv, certSigmaS10Tbl.get 1074 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1074) (mv := MF 0 F (LS (SW 1989 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t631) rfl (checkSigmaMove_freeze_of rfl rfl t631_ok)

private def st_1075 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F]] [] [F])] 0)
private def h634 : HereWit := (DF 0)
private theorem h634_ok : checkHereWit certSigmaS10Tbl st_1075 0 [F] h634 = true := rfl
private def t635 : ShortTree := (PL 0 0)
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_1075 0 T [F,F] t635 = true := rfl
private def h637 : HereWit := (DF 1)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_1075 0 [F,T] h637 = true := rfl
private def t638 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1962 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1972 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_1075 0 T [F,T,F] t638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_1075 0 T [F,T,T] t639 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_1075 0 T [F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_1075 0 T [F] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t640 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 1990 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF)) PF) PF))) PF) PF))
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1075 0 T [T] t640 = true := rfl
private def t632 : ShortTree := SN none t633 t640
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_1075 0 T [] t632 = true := checkShortTree_node_of rfl t633_ok t640_ok
private theorem st_1075_ok : ∃ st mv, certSigmaS10Tbl.get 1075 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1075) (mv := MF 0 T (LS (SW 1991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t632) rfl (checkSigmaMove_freeze_of rfl rfl t632_ok)

private def st_1076 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F]] [] [F])] 0)
private def h643 : HereWit := (DF 0)
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_1076 0 [F] h643 = true := rfl
private def t644 : ShortTree := (PL 0 0)
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_1076 0 T [F,F] t644 = true := rfl
private def h646 : HereWit := (DF 0)
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_1076 0 [F,T] h646 = true := rfl
private def t647 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1993 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1994 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_1076 0 T [F,T,F] t647 = true := rfl
private def t648 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_1076 0 T [F,T,T] t648 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t648
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_1076 0 T [F,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t648_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_1076 0 T [F] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def t649 : ShortTree := (PL 1 1)
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_1076 0 T [T] t649 = true := rfl
private def t641 : ShortTree := SN none t642 t649
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_1076 0 T [] t641 = true := checkShortTree_node_of rfl t642_ok t649_ok
private theorem st_1076_ok : ∃ st mv, certSigmaS10Tbl.get 1076 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1076) (mv := MF 0 T (LS (SW 1992 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t641) rfl (checkSigmaMove_freeze_of rfl rfl t641_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 1995 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1077 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 1996 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1078 sl13 = true := rfl

private def st_1079 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F])] 0)
private def t650 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1973 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0))
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_1079 0 T [] t650 = true := rfl
private theorem st_1079_ok : ∃ st mv, certSigmaS10Tbl.get 1079 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1079) (mv := MF 0 T (LS (SW 1997 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t650) rfl (checkSigmaMove_freeze_of rfl rfl t650_ok)

private def st_1080 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 0)
private def t652 : ShortTree := (PR 0 0)
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [F] t652 = true := rfl
private def h654 : HereWit := (DF 0)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_1080 0 [T] h654 = true := rfl
private def h656 : HereWit := (HS (SW 1976 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_1080 0 [F,T] h656 = true := rfl
private def h658 : HereWit := (DF 0)
private theorem h658_ok : checkHereWit certSigmaS10Tbl st_1080 0 [F,F,T] h658 = true := rfl
private def t659 : ShortTree := PF
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [F,F,F,T] t659 = true := rfl
private def h661 : HereWit := (DF 0)
private theorem h661_ok : checkHereWit certSigmaS10Tbl st_1080 0 [T,F,F,T] h661 = true := rfl
private def t662 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [F,T,F,F,T] t662 = true := rfl
private def t663 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1999 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [T,T,F,F,T] t663 = true := rfl
private def t660 : ShortTree := SN (some h661) t662 t663
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [T,F,F,T] t660 = true := checkShortTree_node_of h661_ok t662_ok t663_ok
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [F,F,T] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t664 : ShortTree := (PR 0 0)
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [T,F,T] t664 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t664
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [F,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t664_ok
private def t665 : ShortTree := (PR 0 0)
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [T,T] t665 = true := rfl
private def t653 : ShortTree := SN (some h654) t655 t665
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [T] t653 = true := checkShortTree_node_of h654_ok t655_ok t665_ok
private def t651 : ShortTree := SN none t652 t653
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_1080 0 F [] t651 = true := checkShortTree_node_of rfl t652_ok t653_ok
private theorem st_1080_ok : ∃ st mv, certSigmaS10Tbl.get 1080 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1080) (mv := MF 0 F (LS (SW 1998 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t651) rfl (checkSigmaMove_freeze_of rfl rfl t651_ok)

private def st_1081 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 0)
private def h668 : HereWit := (DF 0)
private theorem h668_ok : checkHereWit certSigmaS10Tbl st_1081 0 [F] h668 = true := rfl
private def t669 : ShortTree := (PR 0 0)
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_1081 0 F [F,F] t669 = true := rfl
private def h671 : HereWit := (DF 0)
private theorem h671_ok : checkHereWit certSigmaS10Tbl st_1081 0 [T,F] h671 = true := rfl
private def t672 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_1081 0 F [F,T,F] t672 = true := rfl
private def t673 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1961 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_1081 0 F [T,T,F] t673 = true := rfl
private def t670 : ShortTree := SN (some h671) t672 t673
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_1081 0 F [T,F] t670 = true := checkShortTree_node_of h671_ok t672_ok t673_ok
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_1081 0 F [F] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def t674 : ShortTree := (PR 0 0)
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_1081 0 F [T] t674 = true := rfl
private def t666 : ShortTree := SN none t667 t674
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_1081 0 F [] t666 = true := checkShortTree_node_of rfl t667_ok t674_ok
private theorem st_1081_ok : ∃ st mv, certSigmaS10Tbl.get 1081 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1081) (mv := MF 0 F (LS (SW 2000 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t666) rfl (checkSigmaMove_freeze_of rfl rfl t666_ok)

private def st_1082 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 0)
private def t676 : ShortTree := (PR 0 0)
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_1082 0 F [F] t676 = true := rfl
private def h678 : HereWit := (DF 0)
private theorem h678_ok : checkHereWit certSigmaS10Tbl st_1082 0 [T] h678 = true := rfl
private def t679 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_1082 0 F [F,T] t679 = true := rfl
private def t680 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 2002 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 2003 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1082 0 F [T,T] t680 = true := rfl
private def t677 : ShortTree := SN (some h678) t679 t680
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_1082 0 F [T] t677 = true := checkShortTree_node_of h678_ok t679_ok t680_ok
private def t675 : ShortTree := SN none t676 t677
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_1082 0 F [] t675 = true := checkShortTree_node_of rfl t676_ok t677_ok
private theorem st_1082_ok : ∃ st mv, certSigmaS10Tbl.get 1082 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1082) (mv := MF 0 F (LS (SW 2001 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t675) rfl (checkSigmaMove_freeze_of rfl rfl t675_ok)

private def st_1083 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F]] [] [F])] 0)
private def t681 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1935 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_1083 0 T [] t681 = true := rfl
private theorem st_1083_ok : ∃ st mv, certSigmaS10Tbl.get 1083 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1083) (mv := MF 0 T (LS (SW 2004 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t681) rfl (checkSigmaMove_freeze_of rfl rfl t681_ok)

private def st_1084 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F]] [] [F])] 0)
private def t682 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1999 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_1084 0 T [] t682 = true := rfl
private theorem st_1084_ok : ∃ st mv, certSigmaS10Tbl.get 1084 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1084) (mv := MF 0 T (LS (SW 2005 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t682) rfl (checkSigmaMove_freeze_of rfl rfl t682_ok)

private def st_1085 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F])] 0)
private def t683 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1951 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_1085 0 T [] t683 = true := rfl
private theorem st_1085_ok : ∃ st mv, certSigmaS10Tbl.get 1085 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1085) (mv := MF 0 T (LS (SW 2006 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t683) rfl (checkSigmaMove_freeze_of rfl rfl t683_ok)

private def st_1086 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F])] 0)
private def t684 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2008 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_1086 0 T [] t684 = true := rfl
private theorem st_1086_ok : ∃ st mv, certSigmaS10Tbl.get 1086 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1086) (mv := MF 0 T (LS (SW 2007 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t684) rfl (checkSigmaMove_freeze_of rfl rfl t684_ok)

private def st_1087 : SState := (SS [(SF [0] [] [T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F] [F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F]] [] [F])] 0)
private def h687 : HereWit := (DF 0)
private theorem h687_ok : checkHereWit certSigmaS10Tbl st_1087 0 [F] h687 = true := rfl
private def t688 : ShortTree := (PL 0 0)
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,F] t688 = true := rfl
private def h690 : HereWit := (HS (SW 1977 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h690_ok : checkHereWit certSigmaS10Tbl st_1087 0 [F,T] h690 = true := rfl
private def h692 : HereWit := (HS (SW 1923 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_1087 0 [F,T,F] h692 = true := rfl
private def h694 : HereWit := (DF 0)
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_1087 0 [F,T,F,F] h694 = true := rfl
private def t695 : ShortTree := PF
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,T,F,F,F] t695 = true := rfl
private def t696 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,T,F,F,T] t696 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,T,F,F] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t697 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF))
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,T,F,T] t697 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t697
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,T,F] t691 = true := checkShortTree_node_of h692_ok t693_ok t697_ok
private def t698 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,T,T] t698 = true := rfl
private def t689 : ShortTree := SN (some h690) t691 t698
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F,T] t689 = true := checkShortTree_node_of h690_ok t691_ok t698_ok
private def t686 : ShortTree := SN (some h687) t688 t689
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [F] t686 = true := checkShortTree_node_of h687_ok t688_ok t689_ok
private def t699 : ShortTree := (PL 0 0)
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [T] t699 = true := rfl
private def t685 : ShortTree := SN none t686 t699
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_1087 0 T [] t685 = true := checkShortTree_node_of rfl t686_ok t699_ok
private theorem st_1087_ok : ∃ st mv, certSigmaS10Tbl.get 1087 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1087) (mv := MF 0 T (LS (SW 2009 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t685) rfl (checkSigmaMove_freeze_of rfl rfl t685_ok)

private def st_1088 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F] [F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F]] [] [F])] 0)
private def h702 : HereWit := (DF 0)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_1088 0 [F] h702 = true := rfl
private def t703 : ShortTree := (PL 0 0)
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,F] t703 = true := rfl
private def h705 : HereWit := (HS (SW 1978 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h705_ok : checkHereWit certSigmaS10Tbl st_1088 0 [F,T] h705 = true := rfl
private def h707 : HereWit := (DF 0)
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_1088 0 [F,T,F] h707 = true := rfl
private def h709 : HereWit := (DF 0)
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_1088 0 [F,T,F,F] h709 = true := rfl
private def t710 : ShortTree := PF
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,T,F,F,F] t710 = true := rfl
private def t711 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,T,F,F,T] t711 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t711
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,T,F,F] t708 = true := checkShortTree_node_of h709_ok t710_ok t711_ok
private def t712 : ShortTree := (PL 1 1)
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,T,F,T] t712 = true := rfl
private def t706 : ShortTree := SN (some h707) t708 t712
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,T,F] t706 = true := checkShortTree_node_of h707_ok t708_ok t712_ok
private def t713 : ShortTree := (PL 1 1)
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,T,T] t713 = true := rfl
private def t704 : ShortTree := SN (some h705) t706 t713
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F,T] t704 = true := checkShortTree_node_of h705_ok t706_ok t713_ok
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [F] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def t714 : ShortTree := (PL 0 0)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [T] t714 = true := rfl
private def t700 : ShortTree := SN none t701 t714
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_1088 0 T [] t700 = true := checkShortTree_node_of rfl t701_ok t714_ok
private theorem st_1088_ok : ∃ st mv, certSigmaS10Tbl.get 1088 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1088) (mv := MF 0 T (LS (SW 2010 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t700) rfl (checkSigmaMove_freeze_of rfl rfl t700_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LS (SW 2011 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1089 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LS (SW 2012 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1090 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LS (SW 2013 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1091 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 T (LS (SW 2014 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1092 sl17 = true := rfl

private def st_1093 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F]] [] [F])] 0)
private def h717 : HereWit := (DF 0)
private theorem h717_ok : checkHereWit certSigmaS10Tbl st_1093 0 [F] h717 = true := rfl
private def t718 : ShortTree := (PL 0 0)
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,F] t718 = true := rfl
private def h720 : HereWit := (DF 0)
private theorem h720_ok : checkHereWit certSigmaS10Tbl st_1093 0 [F,T] h720 = true := rfl
private def h722 : HereWit := (DF 0)
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_1093 0 [F,T,F] h722 = true := rfl
private def h724 : HereWit := (DF 0)
private theorem h724_ok : checkHereWit certSigmaS10Tbl st_1093 0 [F,T,F,F] h724 = true := rfl
private def t725 : ShortTree := PF
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,F,F,F] t725 = true := rfl
private def h727 : HereWit := (DF 1)
private theorem h727_ok : checkHereWit certSigmaS10Tbl st_1093 0 [F,T,F,F,T] h727 = true := rfl
private def t728 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2008 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,F,F,T,F] t728 = true := rfl
private def t729 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,F,F,T,T] t729 = true := rfl
private def t726 : ShortTree := SN (some h727) t728 t729
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,F,F,T] t726 = true := checkShortTree_node_of h727_ok t728_ok t729_ok
private def t723 : ShortTree := SN (some h724) t725 t726
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,F,F] t723 = true := checkShortTree_node_of h724_ok t725_ok t726_ok
private def t730 : ShortTree := (PL 0 0)
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,F,T] t730 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t730
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,F] t721 = true := checkShortTree_node_of h722_ok t723_ok t730_ok
private def t731 : ShortTree := (PL 0 0)
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T,T] t731 = true := rfl
private def t719 : ShortTree := SN (some h720) t721 t731
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F,T] t719 = true := checkShortTree_node_of h720_ok t721_ok t731_ok
private def t716 : ShortTree := SN (some h717) t718 t719
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [F] t716 = true := checkShortTree_node_of h717_ok t718_ok t719_ok
private def t732 : ShortTree := (PL 0 0)
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [T] t732 = true := rfl
private def t715 : ShortTree := SN none t716 t732
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_1093 0 T [] t715 = true := checkShortTree_node_of rfl t716_ok t732_ok
private theorem st_1093_ok : ∃ st mv, certSigmaS10Tbl.get 1093 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1093) (mv := MF 0 T (LS (SW 2015 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t715) rfl (checkSigmaMove_freeze_of rfl rfl t715_ok)

private def st_1094 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F]] [] [F])] 0)
private def h735 : HereWit := (DF 0)
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_1094 0 [F] h735 = true := rfl
private def t736 : ShortTree := (PL 0 0)
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,F] t736 = true := rfl
private def h738 : HereWit := (DF 0)
private theorem h738_ok : checkHereWit certSigmaS10Tbl st_1094 0 [F,T] h738 = true := rfl
private def h740 : HereWit := (HS (SW 1924 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h740_ok : checkHereWit certSigmaS10Tbl st_1094 0 [F,T,F] h740 = true := rfl
private def h742 : HereWit := (DF 0)
private theorem h742_ok : checkHereWit certSigmaS10Tbl st_1094 0 [F,T,F,F] h742 = true := rfl
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,F,F,F] t743 = true := rfl
private def h745 : HereWit := (DF 0)
private theorem h745_ok : checkHereWit certSigmaS10Tbl st_1094 0 [F,T,F,F,T] h745 = true := rfl
private def t746 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1966 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,F,F,T,F] t746 = true := rfl
private def t747 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,F,F,T,T] t747 = true := rfl
private def t744 : ShortTree := SN (some h745) t746 t747
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,F,F,T] t744 = true := checkShortTree_node_of h745_ok t746_ok t747_ok
private def t741 : ShortTree := SN (some h742) t743 t744
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,F,F] t741 = true := checkShortTree_node_of h742_ok t743_ok t744_ok
private def t748 : ShortTree := (PL 0 0)
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,F,T] t748 = true := rfl
private def t739 : ShortTree := SN (some h740) t741 t748
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,F] t739 = true := checkShortTree_node_of h740_ok t741_ok t748_ok
private def t749 : ShortTree := (PL 0 0)
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T,T] t749 = true := rfl
private def t737 : ShortTree := SN (some h738) t739 t749
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F,T] t737 = true := checkShortTree_node_of h738_ok t739_ok t749_ok
private def t734 : ShortTree := SN (some h735) t736 t737
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [F] t734 = true := checkShortTree_node_of h735_ok t736_ok t737_ok
private def t750 : ShortTree := (PL 0 0)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [T] t750 = true := rfl
private def t733 : ShortTree := SN none t734 t750
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_1094 0 T [] t733 = true := checkShortTree_node_of rfl t734_ok t750_ok
private theorem st_1094_ok : ∃ st mv, certSigmaS10Tbl.get 1094 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1094) (mv := MF 0 T (LS (SW 2016 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t733) rfl (checkSigmaMove_freeze_of rfl rfl t733_ok)

private def st_1095 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 0)
private def h753 : HereWit := (DF 0)
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_1095 0 [F] h753 = true := rfl
private def t754 : ShortTree := (PL 0 0)
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,F] t754 = true := rfl
private def h756 : HereWit := (HS (SW 1979 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_1095 0 [F,T] h756 = true := rfl
private def h758 : HereWit := (DF 0)
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_1095 0 [F,T,F] h758 = true := rfl
private def h760 : HereWit := (DF 0)
private theorem h760_ok : checkHereWit certSigmaS10Tbl st_1095 0 [F,T,F,F] h760 = true := rfl
private def t761 : ShortTree := PF
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,F,F,F] t761 = true := rfl
private def h763 : HereWit := (DF 0)
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_1095 0 [F,T,F,F,T] h763 = true := rfl
private def t764 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 2018 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,F,F,T,F] t764 = true := rfl
private def t765 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,F,F,T,T] t765 = true := rfl
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,F,F,T] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t759 : ShortTree := SN (some h760) t761 t762
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,F,F] t759 = true := checkShortTree_node_of h760_ok t761_ok t762_ok
private def t766 : ShortTree := (PL 0 0)
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,F,T] t766 = true := rfl
private def t757 : ShortTree := SN (some h758) t759 t766
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,F] t757 = true := checkShortTree_node_of h758_ok t759_ok t766_ok
private def t767 : ShortTree := (PL 0 0)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T,T] t767 = true := rfl
private def t755 : ShortTree := SN (some h756) t757 t767
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F,T] t755 = true := checkShortTree_node_of h756_ok t757_ok t767_ok
private def t752 : ShortTree := SN (some h753) t754 t755
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [F] t752 = true := checkShortTree_node_of h753_ok t754_ok t755_ok
private def t768 : ShortTree := (PL 0 0)
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [T] t768 = true := rfl
private def t751 : ShortTree := SN none t752 t768
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_1095 0 T [] t751 = true := checkShortTree_node_of rfl t752_ok t768_ok
private theorem st_1095_ok : ∃ st mv, certSigmaS10Tbl.get 1095 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1095) (mv := MF 0 T (LS (SW 2017 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t751) rfl (checkSigmaMove_freeze_of rfl rfl t751_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LS (SW 2019 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1096 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 0 T (LS (SW 2020 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1097 sl19 = true := rfl

private def st_1098 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 0)
private def t769 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1982 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1988 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_1098 0 F [] t769 = true := rfl
private theorem st_1098_ok : ∃ st mv, certSigmaS10Tbl.get 1098 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1098) (mv := MF 0 F (LS (SW 2021 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t769) rfl (checkSigmaMove_freeze_of rfl rfl t769_ok)

private def st_1099 : SState := (SS [(SF [0] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F]] [] [F])] 0)
private def h772 : HereWit := (DF 0)
private theorem h772_ok : checkHereWit certSigmaS10Tbl st_1099 0 [F] h772 = true := rfl
private def t773 : ShortTree := (PL 0 0)
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_1099 0 T [F,F] t773 = true := rfl
private def h775 : HereWit := (DF 0)
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_1099 0 [F,T] h775 = true := rfl
private def t776 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_1099 0 T [F,T,F] t776 = true := rfl
private def t777 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1929 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_1099 0 T [F,T,T] t777 = true := rfl
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_1099 0 T [F,T] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t771 : ShortTree := SN (some h772) t773 t774
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_1099 0 T [F] t771 = true := checkShortTree_node_of h772_ok t773_ok t774_ok
private def t778 : ShortTree := (PL 0 0)
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_1099 0 T [T] t778 = true := rfl
private def t770 : ShortTree := SN none t771 t778
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_1099 0 T [] t770 = true := checkShortTree_node_of rfl t771_ok t778_ok
private theorem st_1099_ok : ∃ st mv, certSigmaS10Tbl.get 1099 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1099) (mv := MF 0 T (LS (SW 2022 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t770) rfl (checkSigmaMove_freeze_of rfl rfl t770_ok)

private def st_1100 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F]] [] [F])] 0)
private def h781 : HereWit := (DF 0)
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_1100 0 [F] h781 = true := rfl
private def t782 : ShortTree := (PL 0 0)
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1100 0 T [F,F] t782 = true := rfl
private def h784 : HereWit := (DF 0)
private theorem h784_ok : checkHereWit certSigmaS10Tbl st_1100 0 [F,T] h784 = true := rfl
private def t785 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2002 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF))) PF) PF)))
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_1100 0 T [F,T,F] t785 = true := rfl
private def t786 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1993 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 2024 2 1 0 0 [5,1,7,6,2,0,4,3]))))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_1100 0 T [F,T,T] t786 = true := rfl
private def t783 : ShortTree := SN (some h784) t785 t786
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_1100 0 T [F,T] t783 = true := checkShortTree_node_of h784_ok t785_ok t786_ok
private def t780 : ShortTree := SN (some h781) t782 t783
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_1100 0 T [F] t780 = true := checkShortTree_node_of h781_ok t782_ok t783_ok
private def t787 : ShortTree := (PL 0 0)
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_1100 0 T [T] t787 = true := rfl
private def t779 : ShortTree := SN none t780 t787
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1100 0 T [] t779 = true := checkShortTree_node_of rfl t780_ok t787_ok
private theorem st_1100_ok : ∃ st mv, certSigmaS10Tbl.get 1100 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1100) (mv := MF 0 T (LS (SW 2023 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t779) rfl (checkSigmaMove_freeze_of rfl rfl t779_ok)

private def st_1101 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def h790 : HereWit := (DF 0)
private theorem h790_ok : checkHereWit certSigmaS10Tbl st_1101 0 [F] h790 = true := rfl
private def t791 : ShortTree := (PR 0 0)
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [F,F] t791 = true := rfl
private def h793 : HereWit := (DF 0)
private theorem h793_ok : checkHereWit certSigmaS10Tbl st_1101 0 [T,F] h793 = true := rfl
private def t794 : ShortTree := (PR 0 0)
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [F,T,F] t794 = true := rfl
private def h796 : HereWit := (DF 0)
private theorem h796_ok : checkHereWit certSigmaS10Tbl st_1101 0 [T,T,F] h796 = true := rfl
private def h798 : HereWit := (HS (SW 1944 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h798_ok : checkHereWit certSigmaS10Tbl st_1101 0 [F,T,T,F] h798 = true := rfl
private def t799 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1956 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [F,F,T,T,F] t799 = true := rfl
private def t800 : ShortTree := (PR 0 0)
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [T,F,T,T,F] t800 = true := rfl
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [F,T,T,F] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t801 : ShortTree := PF
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [T,T,T,F] t801 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t801
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [T,T,F] t795 = true := checkShortTree_node_of h796_ok t797_ok t801_ok
private def t792 : ShortTree := SN (some h793) t794 t795
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [T,F] t792 = true := checkShortTree_node_of h793_ok t794_ok t795_ok
private def t789 : ShortTree := SN (some h790) t791 t792
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [F] t789 = true := checkShortTree_node_of h790_ok t791_ok t792_ok
private def t802 : ShortTree := (PR 0 0)
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [T] t802 = true := rfl
private def t788 : ShortTree := SN none t789 t802
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_1101 0 F [] t788 = true := checkShortTree_node_of rfl t789_ok t802_ok
private theorem st_1101_ok : ∃ st mv, certSigmaS10Tbl.get 1101 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1101) (mv := MF 0 F (LS (SW 2025 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t788) rfl (checkSigmaMove_freeze_of rfl rfl t788_ok)

private def st_1102 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t804 : ShortTree := (PR 0 0)
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [F] t804 = true := rfl
private def h806 : HereWit := (DF 0)
private theorem h806_ok : checkHereWit certSigmaS10Tbl st_1102 0 [T] h806 = true := rfl
private def t807 : ShortTree := (PR 0 0)
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [F,T] t807 = true := rfl
private def h809 : HereWit := (DF 0)
private theorem h809_ok : checkHereWit certSigmaS10Tbl st_1102 0 [T,T] h809 = true := rfl
private def h811 : HereWit := (DF 0)
private theorem h811_ok : checkHereWit certSigmaS10Tbl st_1102 0 [F,T,T] h811 = true := rfl
private def h813 : HereWit := (DF 0)
private theorem h813_ok : checkHereWit certSigmaS10Tbl st_1102 0 [F,F,T,T] h813 = true := rfl
private def t814 : ShortTree := PF
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [F,F,F,T,T] t814 = true := rfl
private def t815 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 2018 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [T,F,F,T,T] t815 = true := rfl
private def t812 : ShortTree := SN (some h813) t814 t815
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [F,F,T,T] t812 = true := checkShortTree_node_of h813_ok t814_ok t815_ok
private def t816 : ShortTree := (PR 0 0)
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [T,F,T,T] t816 = true := rfl
private def t810 : ShortTree := SN (some h811) t812 t816
private theorem t810_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [F,T,T] t810 = true := checkShortTree_node_of h811_ok t812_ok t816_ok
private def t817 : ShortTree := PF
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [T,T,T] t817 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t817
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [T,T] t808 = true := checkShortTree_node_of h809_ok t810_ok t817_ok
private def t805 : ShortTree := SN (some h806) t807 t808
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [T] t805 = true := checkShortTree_node_of h806_ok t807_ok t808_ok
private def t803 : ShortTree := SN none t804 t805
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_1102 0 F [] t803 = true := checkShortTree_node_of rfl t804_ok t805_ok
private theorem st_1102_ok : ∃ st mv, certSigmaS10Tbl.get 1102 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1102) (mv := MF 0 F (LS (SW 2026 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t803) rfl (checkSigmaMove_freeze_of rfl rfl t803_ok)

private def st_1103 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def h820 : HereWit := (DF 0)
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_1103 0 [F] h820 = true := rfl
private def t821 : ShortTree := (PL 0 0)
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_1103 0 T [F,F] t821 = true := rfl
private def h823 : HereWit := (DF 0)
private theorem h823_ok : checkHereWit certSigmaS10Tbl st_1103 0 [F,T] h823 = true := rfl
private def t824 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1963 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_1103 0 T [F,T,F] t824 = true := rfl
private def t825 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_1103 0 T [F,T,T] t825 = true := rfl
private def t822 : ShortTree := SN (some h823) t824 t825
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_1103 0 T [F,T] t822 = true := checkShortTree_node_of h823_ok t824_ok t825_ok
private def t819 : ShortTree := SN (some h820) t821 t822
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_1103 0 T [F] t819 = true := checkShortTree_node_of h820_ok t821_ok t822_ok
private def t826 : ShortTree := (PL 0 0)
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_1103 0 T [T] t826 = true := rfl
private def t818 : ShortTree := SN none t819 t826
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1103 0 T [] t818 = true := checkShortTree_node_of rfl t819_ok t826_ok
private theorem st_1103_ok : ∃ st mv, certSigmaS10Tbl.get 1103 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1103) (mv := MF 0 T (LS (SW 2027 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t818) rfl (checkSigmaMove_freeze_of rfl rfl t818_ok)

private def st_1104 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def h829 : HereWit := (DF 0)
private theorem h829_ok : checkHereWit certSigmaS10Tbl st_1104 0 [F] h829 = true := rfl
private def t830 : ShortTree := (PL 0 0)
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_1104 0 T [F,F] t830 = true := rfl
private def h832 : HereWit := (DF 0)
private theorem h832_ok : checkHereWit certSigmaS10Tbl st_1104 0 [F,T] h832 = true := rfl
private def t833 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 2024 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2003 1 2 0 0 [0,2,3,4,1,5,6,7])))) PF) PF))) PF) PF)))
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_1104 0 T [F,T,F] t833 = true := rfl
private def t834 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_1104 0 T [F,T,T] t834 = true := rfl
private def t831 : ShortTree := SN (some h832) t833 t834
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_1104 0 T [F,T] t831 = true := checkShortTree_node_of h832_ok t833_ok t834_ok
private def t828 : ShortTree := SN (some h829) t830 t831
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_1104 0 T [F] t828 = true := checkShortTree_node_of h829_ok t830_ok t831_ok
private def t835 : ShortTree := (PL 0 0)
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_1104 0 T [T] t835 = true := rfl
private def t827 : ShortTree := SN none t828 t835
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_1104 0 T [] t827 = true := checkShortTree_node_of rfl t828_ok t835_ok
private theorem st_1104_ok : ∃ st mv, certSigmaS10Tbl.get 1104 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1104) (mv := MF 0 T (LS (SW 2028 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t827) rfl (checkSigmaMove_freeze_of rfl rfl t827_ok)

private def st_1105 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t836 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1985 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_1105 0 F [] t836 = true := rfl
private theorem st_1105_ok : ∃ st mv, certSigmaS10Tbl.get 1105 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1105) (mv := MF 0 F (LS (SW 2029 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t836) rfl (checkSigmaMove_freeze_of rfl rfl t836_ok)

private def st_1106 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t838 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1930 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_1106 0 T [F] t838 = true := rfl
private def t839 : ShortTree := (PL 0 0)
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_1106 0 T [T] t839 = true := rfl
private def t837 : ShortTree := SN none t838 t839
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_1106 0 T [] t837 = true := checkShortTree_node_of rfl t838_ok t839_ok
private theorem st_1106_ok : ∃ st mv, certSigmaS10Tbl.get 1106 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1106) (mv := MF 0 T (LS (SW 2030 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t837) rfl (checkSigmaMove_freeze_of rfl rfl t837_ok)

private def st_1107 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 0)
private def t841 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1994 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_1107 0 T [F] t841 = true := rfl
private def t842 : ShortTree := (PL 0 0)
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1107 0 T [T] t842 = true := rfl
private def t840 : ShortTree := SN none t841 t842
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_1107 0 T [] t840 = true := checkShortTree_node_of rfl t841_ok t842_ok
private theorem st_1107_ok : ∃ st mv, certSigmaS10Tbl.get 1107 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1107) (mv := MF 0 T (LS (SW 2031 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t840) rfl (checkSigmaMove_freeze_of rfl rfl t840_ok)

private def st_1108 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 1)
private def t844 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 5)) (PL 5 2) (SN (some (HS (SW 2033 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 2034 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 2035 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 5)) (PL 5 2) (PL 0 1)) (PL 0 1))) PF) PF)))
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [F] t844 = true := rfl
private def h846 : HereWit := (HS (SW 2036 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h846_ok : checkHereWit certSigmaS10Tbl st_1108 1 [T] h846 = true := rfl
private def h848 : HereWit := (HS (SW 2037 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h848_ok : checkHereWit certSigmaS10Tbl st_1108 1 [T,F] h848 = true := rfl
private def h850 : HereWit := (DF 0)
private theorem h850_ok : checkHereWit certSigmaS10Tbl st_1108 1 [T,F,F] h850 = true := rfl
private def t851 : ShortTree := PF
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,F,F,F] t851 = true := rfl
private def h853 : HereWit := (HS (SW 2038 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h853_ok : checkHereWit certSigmaS10Tbl st_1108 1 [T,F,F,T] h853 = true := rfl
private def t854 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (HS (SW 2039 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 2040 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 5)) (PL 5 2) (SN (some (HS (SW 2041 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 2042 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF))) PF) PF)))
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,F,F,T,F] t854 = true := rfl
private def t855 : ShortTree := (SN (some (HS (SW 2043 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 2044 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 2045 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 2046 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 2047 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) (PL 0 1))) PF) PF)) PF) PF)
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,F,F,T,T] t855 = true := rfl
private def t852 : ShortTree := SN (some h853) t854 t855
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,F,F,T] t852 = true := checkShortTree_node_of h853_ok t854_ok t855_ok
private def t849 : ShortTree := SN (some h850) t851 t852
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,F,F] t849 = true := checkShortTree_node_of h850_ok t851_ok t852_ok
private def t856 : ShortTree := (PL 5 2)
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,F,T] t856 = true := rfl
private def t847 : ShortTree := SN (some h848) t849 t856
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,F] t847 = true := checkShortTree_node_of h848_ok t849_ok t856_ok
private def t857 : ShortTree := (PL 5 2)
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T,T] t857 = true := rfl
private def t845 : ShortTree := SN (some h846) t847 t857
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [T] t845 = true := checkShortTree_node_of h846_ok t847_ok t857_ok
private def t843 : ShortTree := SN none t844 t845
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_1108 1 T [] t843 = true := checkShortTree_node_of rfl t844_ok t845_ok
private theorem st_1108_ok : ∃ st mv, certSigmaS10Tbl.get 1108 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1108) (mv := MF 1 T (LS (SW 2032 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t843) rfl (checkSigmaMove_freeze_of rfl rfl t843_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LS (SW 2048 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 3)) (PL 3 2) (PL 1 1))) (PL 0 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1109 sl20 = true := rfl

private def st_1110 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 0)
private def t859 : ShortTree := (PL 0 0)
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [F] t859 = true := rfl
private def h861 : HereWit := (HS (SW 2050 1 2 0 0 [2,0,3,4,5,1,7,6]))
private theorem h861_ok : checkHereWit certSigmaS10Tbl st_1110 0 [T] h861 = true := rfl
private def h863 : HereWit := (DF 0)
private theorem h863_ok : checkHereWit certSigmaS10Tbl st_1110 0 [T,F] h863 = true := rfl
private def h865 : HereWit := (DF 0)
private theorem h865_ok : checkHereWit certSigmaS10Tbl st_1110 0 [T,F,F] h865 = true := rfl
private def t866 : ShortTree := PF
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,F,F,F] t866 = true := rfl
private def h868 : HereWit := (DF 0)
private theorem h868_ok : checkHereWit certSigmaS10Tbl st_1110 0 [T,F,F,T] h868 = true := rfl
private def t869 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 2051 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,F,F,T,F] t869 = true := rfl
private def t870 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,F,F,T,T] t870 = true := rfl
private def t867 : ShortTree := SN (some h868) t869 t870
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,F,F,T] t867 = true := checkShortTree_node_of h868_ok t869_ok t870_ok
private def t864 : ShortTree := SN (some h865) t866 t867
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,F,F] t864 = true := checkShortTree_node_of h865_ok t866_ok t867_ok
private def t871 : ShortTree := (PL 1 1)
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,F,T] t871 = true := rfl
private def t862 : ShortTree := SN (some h863) t864 t871
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,F] t862 = true := checkShortTree_node_of h863_ok t864_ok t871_ok
private def t872 : ShortTree := (PL 1 1)
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T,T] t872 = true := rfl
private def t860 : ShortTree := SN (some h861) t862 t872
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [T] t860 = true := checkShortTree_node_of h861_ok t862_ok t872_ok
private def t858 : ShortTree := SN none t859 t860
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_1110 0 T [] t858 = true := checkShortTree_node_of rfl t859_ok t860_ok
private theorem st_1110_ok : ∃ st mv, certSigmaS10Tbl.get 1110 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1110) (mv := MF 0 T (LS (SW 2049 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t858) rfl (checkSigmaMove_freeze_of rfl rfl t858_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LS (SW 2052 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 1111 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 0 T (LS (SW 2053 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 2054 1 2 0 0 [0,2,3,4,1,5,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 3 2)))),
  (MF 0 T (LS (SW 2055 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 3 2)) (PL 3 2)))),
  (MF 0 T (LS (SW 2056 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 1 1) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 1112 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 T (LS (SW 2057 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 2058 1 2 0 0 [0,2,3,4,1,5,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0))),
  (MF 0 T (LS (SW 2059 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 2)) (PL 3 2)))),
  (MF 0 T (LS (SW 2060 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 0 0))) (PL 0 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 1115 sl23 = true := rfl

private def sl24 : List SigmaMove := [
  (MF 0 T (LS (SW 2061 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 2062 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 0 0))) (PL 0 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 1118 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 0 T (LS (SW 2063 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 2064 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 1 1))) (PL 0 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 1120 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 T (LS (SW 2065 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 2)) (PL 1 1)))),
  (MF 0 T (LS (SW 2066 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 1122 sl26 = true := rfl

private def st_1124 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 1)
private def t874 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 8)) (PL 8 1) (SN (some (HS (SW 2068 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 2069 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 2070 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 8)) (PL 8 1) (PL 0 1)) (PL 0 1))) PF) PF)))
private theorem t874_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [F] t874 = true := rfl
private def h876 : HereWit := (HS (SW 2071 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))
private theorem h876_ok : checkHereWit certSigmaS10Tbl st_1124 1 [T] h876 = true := rfl
private def h878 : HereWit := (HS (SW 2072 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))
private theorem h878_ok : checkHereWit certSigmaS10Tbl st_1124 1 [T,F] h878 = true := rfl
private def h880 : HereWit := (DF 0)
private theorem h880_ok : checkHereWit certSigmaS10Tbl st_1124 1 [T,F,F] h880 = true := rfl
private def t881 : ShortTree := PF
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,F,F,F] t881 = true := rfl
private def h883 : HereWit := (HS (SW 2073 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))
private theorem h883_ok : checkHereWit certSigmaS10Tbl st_1124 1 [T,F,F,T] h883 = true := rfl
private def t884 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (HS (SW 2074 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 2075 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 8)) (PL 8 1) (SN (some (HS (SW 2076 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SL (HS (SW 2077 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) PF))) PF) PF)))
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,F,F,T,F] t884 = true := rfl
private def t885 : ShortTree := (SN (some (HS (SW 2078 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 2079 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 2080 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 2081 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 2082 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SL (DF 0)) (PL 0 1))) PF) PF)) PF) PF)
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,F,F,T,T] t885 = true := rfl
private def t882 : ShortTree := SN (some h883) t884 t885
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,F,F,T] t882 = true := checkShortTree_node_of h883_ok t884_ok t885_ok
private def t879 : ShortTree := SN (some h880) t881 t882
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,F,F] t879 = true := checkShortTree_node_of h880_ok t881_ok t882_ok
private def t886 : ShortTree := (PL 8 1)
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,F,T] t886 = true := rfl
private def t877 : ShortTree := SN (some h878) t879 t886
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,F] t877 = true := checkShortTree_node_of h878_ok t879_ok t886_ok
private def t887 : ShortTree := (PL 8 1)
private theorem t887_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T,T] t887 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t887
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [T] t875 = true := checkShortTree_node_of h876_ok t877_ok t887_ok
private def t873 : ShortTree := SN none t874 t875
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_1124 1 T [] t873 = true := checkShortTree_node_of rfl t874_ok t875_ok
private theorem st_1124_ok : ∃ st mv, certSigmaS10Tbl.get 1124 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1124) (mv := MF 1 T (LS (SW 2067 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t873) rfl (checkSigmaMove_freeze_of rfl rfl t873_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LS (SW 2083 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 7)) (PL 7 1) (PL 1 1))) (PL 0 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 1125 sl27 = true := rfl

private def st_1126 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T])] 0)
private def h890 : HereWit := (DF 6)
private theorem h890_ok : checkHereWit certSigmaS10Tbl st_1126 2 [F] h890 = true := rfl
private def h892 : HereWit := (DF 5)
private theorem h892_ok : checkHereWit certSigmaS10Tbl st_1126 2 [F,F] h892 = true := rfl
private def t893 : ShortTree := PF
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [F,F,F] t893 = true := rfl
private def h895 : HereWit := (DF 9)
private theorem h895_ok : checkHereWit certSigmaS10Tbl st_1126 2 [T,F,F] h895 = true := rfl
private def t896 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (HS (SW 2085 0 1 0 0 [0,6,1,2,3,7,4,5]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (SL (DF 5)) PF) (SN (some (DF 6)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [F,T,F,F] t896 = true := rfl
private def t897 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 5))) PF) (PR 6 0))) PF) PF)) PF)
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [T,T,F,F] t897 = true := rfl
private def t894 : ShortTree := SN (some h895) t896 t897
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [T,F,F] t894 = true := checkShortTree_node_of h895_ok t896_ok t897_ok
private def t891 : ShortTree := SN (some h892) t893 t894
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [F,F] t891 = true := checkShortTree_node_of h892_ok t893_ok t894_ok
private def t898 : ShortTree := (PR 6 0)
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [T,F] t898 = true := rfl
private def t889 : ShortTree := SN (some h890) t891 t898
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [F] t889 = true := checkShortTree_node_of h890_ok t891_ok t898_ok
private def t899 : ShortTree := (PR 6 0)
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [T] t899 = true := rfl
private def t888 : ShortTree := SN none t889 t899
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_1126 2 F [] t888 = true := checkShortTree_node_of rfl t889_ok t899_ok
private theorem st_1126_ok : ∃ st mv, certSigmaS10Tbl.get 1126 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1126) (mv := MF 2 F (LS (SW 2084 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t888) rfl (checkSigmaMove_freeze_of rfl rfl t888_ok)

private def sl28 : List SigmaMove := [
  (MF 0 T (LS (SW 2086 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 7 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 7 1) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 1127 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 T (LS (SW 2087 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 7 1) (SN (some (DF 0)) (SN (some (HS (SW 2088 1 2 0 0 [0,1,2,3,4,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 7 1) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 7 1)))),
  (MF 0 T (LS (SW 2089 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 7 1)) (PL 7 1)))),
  (MF 0 T (LS (SW 2090 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 1 1) (SN (some (DF 0)) (PL 0 0) (PL 7 1))))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 1128 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 T (LS (SW 2091 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 7 1) (SN (some (DF 0)) (SN (some (HS (SW 2092 1 2 0 0 [0,1,2,3,4,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 7 1) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0))),
  (MF 0 T (LS (SW 2093 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 7 1)) (PL 7 1)))),
  (MF 0 T (LS (SW 2094 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 7 1) (PL 0 0))) (PL 0 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 1131 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LS (SW 2095 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 2096 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 7 1) (PL 0 0))) (PL 0 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 1134 sl31 = true := rfl

private def sl32 : List SigmaMove := [
  (MF 0 T (LS (SW 2097 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 7 1) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 2098 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 7 1) (PL 1 1))) (PL 0 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 1136 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 0 T (LS (SW 2099 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 7 1)) (PL 1 1)))),
  (MF 0 T (LS (SW 2100 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 7 1))))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 1138 sl33 = true := rfl

private def st_1140 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 1)
private def t901 : ShortTree := (SN (some (HS (SW 2102 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 5 2) (SN (some (HS (SW 2103 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2104 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 1 1) (PL 5 2)) (PL 5 2))) PF) PF)))
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [F] t901 = true := rfl
private def h903 : HereWit := (DF 1)
private theorem h903_ok : checkHereWit certSigmaS10Tbl st_1140 2 [T] h903 = true := rfl
private def h905 : HereWit := (DF 1)
private theorem h905_ok : checkHereWit certSigmaS10Tbl st_1140 2 [T,F] h905 = true := rfl
private def h907 : HereWit := (HS (SW 2105 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h907_ok : checkHereWit certSigmaS10Tbl st_1140 2 [T,F,F] h907 = true := rfl
private def t908 : ShortTree := PF
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,F,F,F] t908 = true := rfl
private def h910 : HereWit := (HS (SW 2106 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h910_ok : checkHereWit certSigmaS10Tbl st_1140 2 [T,F,F,T] h910 = true := rfl
private def t911 : ShortTree := (SN (some (HS (SW 2107 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 5 2) (SN (some (HS (SW 2108 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2109 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 2110 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,F,F,T,F] t911 = true := rfl
private def t912 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2111 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2112 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 5)) (SL (HS (SW 2113 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 5 2))) PF) PF)) PF) PF)
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,F,F,T,T] t912 = true := rfl
private def t909 : ShortTree := SN (some h910) t911 t912
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,F,F,T] t909 = true := checkShortTree_node_of h910_ok t911_ok t912_ok
private def t906 : ShortTree := SN (some h907) t908 t909
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,F,F] t906 = true := checkShortTree_node_of h907_ok t908_ok t909_ok
private def t913 : ShortTree := (PL 1 1)
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,F,T] t913 = true := rfl
private def t904 : ShortTree := SN (some h905) t906 t913
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,F] t904 = true := checkShortTree_node_of h905_ok t906_ok t913_ok
private def t914 : ShortTree := (PL 1 1)
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T,T] t914 = true := rfl
private def t902 : ShortTree := SN (some h903) t904 t914
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [T] t902 = true := checkShortTree_node_of h903_ok t904_ok t914_ok
private def t900 : ShortTree := SN none t901 t902
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_1140 2 T [] t900 = true := checkShortTree_node_of rfl t901_ok t902_ok
private theorem st_1140_ok : ∃ st mv, certSigmaS10Tbl.get 1140 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1140) (mv := MF 2 T (LS (SW 2101 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) t900) rfl (checkSigmaMove_freeze_of rfl rfl t900_ok)

private def st_1141 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t916 : ShortTree := (PL 9 1)
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [F] t916 = true := rfl
private def h918 : HereWit := (DF 6)
private theorem h918_ok : checkHereWit certSigmaS10Tbl st_1141 2 [T] h918 = true := rfl
private def h920 : HereWit := (DF 6)
private theorem h920_ok : checkHereWit certSigmaS10Tbl st_1141 2 [T,F] h920 = true := rfl
private def h922 : HereWit := (HS (SW 2115 0 1 0 0 [0,6,1,2,7,3,4,5]))
private theorem h922_ok : checkHereWit certSigmaS10Tbl st_1141 2 [T,F,F] h922 = true := rfl
private def t923 : ShortTree := PF
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,F,F,F] t923 = true := rfl
private def h925 : HereWit := (DF 6)
private theorem h925_ok : checkHereWit certSigmaS10Tbl st_1141 2 [T,F,F,T] h925 = true := rfl
private def t926 : ShortTree := (SN (some (DF 6)) (PL 5 1) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF)))
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,F,F,T,F] t926 = true := rfl
private def t927 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HS (SW 2116 0 1 0 0 [0,6,1,2,7,3,4,5]))) PF (SN (some (DF 5)) (SL (DF 6)) (PL 5 1))) PF) PF)) PF) PF)
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,F,F,T,T] t927 = true := rfl
private def t924 : ShortTree := SN (some h925) t926 t927
private theorem t924_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,F,F,T] t924 = true := checkShortTree_node_of h925_ok t926_ok t927_ok
private def t921 : ShortTree := SN (some h922) t923 t924
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,F,F] t921 = true := checkShortTree_node_of h922_ok t923_ok t924_ok
private def t928 : ShortTree := (PL 6 0)
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,F,T] t928 = true := rfl
private def t919 : ShortTree := SN (some h920) t921 t928
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,F] t919 = true := checkShortTree_node_of h920_ok t921_ok t928_ok
private def t929 : ShortTree := (PL 6 0)
private theorem t929_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T,T] t929 = true := rfl
private def t917 : ShortTree := SN (some h918) t919 t929
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [T] t917 = true := checkShortTree_node_of h918_ok t919_ok t929_ok
private def t915 : ShortTree := SN none t916 t917
private theorem t915_ok : checkShortTree certSigmaS10Tbl st_1141 2 T [] t915 = true := checkShortTree_node_of rfl t916_ok t917_ok
private theorem st_1141_ok : ∃ st mv, certSigmaS10Tbl.get 1141 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1141) (mv := MF 2 T (LS (SW 2114 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t915) rfl (checkSigmaMove_freeze_of rfl rfl t915_ok)

private def sl34 : List SigmaMove := [
  (MF 0 T (LS (SW 2117 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2118 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 1142 sl34 = true := rfl

private def sl35 : List SigmaMove := [
  (MF 2 T (LS (SW 2119 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (HS (SW 2120 0 1 0 0 [6,0,1,2,7,3,5,4]))) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 9)) PF (SN (some (DF 5)) (PL 9 1) (PL 5 1))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 5 1) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0)))),
  (MF 0 T (LS (SW 2121 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 1144 sl35 = true := rfl

private def st_1146 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t930 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 9 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SL (HS (SW 2123 0 1 0 0 [0,6,1,2,7,3,4,5]))) (PL 5 1))) PF) PF)) PF) PF))) (PL 6 0)) (PL 6 0)))
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_1146 2 T [] t930 = true := rfl
private theorem st_1146_ok : ∃ st mv, certSigmaS10Tbl.get 1146 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1146) (mv := MF 2 T (LS (SW 2122 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t930) rfl (checkSigmaMove_freeze_of rfl rfl t930_ok)

private def sl36 : List SigmaMove := [
  (MF 0 T (LS (SW 2124 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 2 T (LS (SW 2125 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (PL 9 1) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 5 1) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0)))),
  (MF 0 T (LS (SW 2126 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2127 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 1147 sl36 = true := rfl

private def sl37 : List SigmaMove := [
  (MF 0 T (LS (SW 2128 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 1151 sl37 = true := rfl

private def st_1152 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t931 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2130 1 2 0 0 [0,1,2,3,4,6,5,7]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_1152 0 T [] t931 = true := rfl
private theorem st_1152_ok : ∃ st mv, certSigmaS10Tbl.get 1152 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1152) (mv := MF 0 T (LS (SW 2129 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t931) rfl (checkSigmaMove_freeze_of rfl rfl t931_ok)

private def st_1153 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 1)
private def t933 : ShortTree := (SN (some (HS (SW 1154 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PL 3 1) (SN (some (HS (SW 1155 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1156 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 1 1) (PL 3 1)) (PL 3 1))) PF) PF)))
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [F] t933 = true := rfl
private def h935 : HereWit := (DF 1)
private theorem h935_ok : checkHereWit certSigmaS10Tbl st_1153 2 [T] h935 = true := rfl
private def h937 : HereWit := (DF 1)
private theorem h937_ok : checkHereWit certSigmaS10Tbl st_1153 2 [T,F] h937 = true := rfl
private def h939 : HereWit := (HS (SW 1157 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))
private theorem h939_ok : checkHereWit certSigmaS10Tbl st_1153 2 [T,F,F] h939 = true := rfl
private def t940 : ShortTree := PF
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,F,F,F] t940 = true := rfl
private def h942 : HereWit := (HS (SW 1158 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))
private theorem h942_ok : checkHereWit certSigmaS10Tbl st_1153 2 [T,F,F,T] h942 = true := rfl
private def t943 : ShortTree := (SN (some (HS (SW 1159 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PL 3 1) (SN (some (HS (SW 1160 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1161 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (HS (SW 1162 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,F,F,T,F] t943 = true := rfl
private def t944 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1163 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1164 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (DF 3)) (SL (HS (SW 1165 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PL 3 1))) PF) PF)) PF) PF)
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,F,F,T,T] t944 = true := rfl
private def t941 : ShortTree := SN (some h942) t943 t944
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,F,F,T] t941 = true := checkShortTree_node_of h942_ok t943_ok t944_ok
private def t938 : ShortTree := SN (some h939) t940 t941
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,F,F] t938 = true := checkShortTree_node_of h939_ok t940_ok t941_ok
private def t945 : ShortTree := (PL 1 1)
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,F,T] t945 = true := rfl
private def t936 : ShortTree := SN (some h937) t938 t945
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,F] t936 = true := checkShortTree_node_of h937_ok t938_ok t945_ok
private def t946 : ShortTree := (PL 1 1)
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T,T] t946 = true := rfl
private def t934 : ShortTree := SN (some h935) t936 t946
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [T] t934 = true := checkShortTree_node_of h935_ok t936_ok t946_ok
private def t932 : ShortTree := SN none t933 t934
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_1153 2 T [] t932 = true := checkShortTree_node_of rfl t933_ok t934_ok
private theorem st_1153_ok : ∃ st mv, certSigmaS10Tbl.get 1153 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1153) (mv := MF 2 T (LS (SW 2131 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) t932) rfl (checkSigmaMove_freeze_of rfl rfl t932_ok)

private def st_1154 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t948 : ShortTree := (PL 9 1)
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [F] t948 = true := rfl
private def h950 : HereWit := (DF 7)
private theorem h950_ok : checkHereWit certSigmaS10Tbl st_1154 2 [T] h950 = true := rfl
private def h952 : HereWit := (DF 7)
private theorem h952_ok : checkHereWit certSigmaS10Tbl st_1154 2 [T,F] h952 = true := rfl
private def h954 : HereWit := (HS (SW 2133 0 1 0 0 [0,1,3,2,7,4,5,6]))
private theorem h954_ok : checkHereWit certSigmaS10Tbl st_1154 2 [T,F,F] h954 = true := rfl
private def t955 : ShortTree := PF
private theorem t955_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,F,F,F] t955 = true := rfl
private def h957 : HereWit := (DF 7)
private theorem h957_ok : checkHereWit certSigmaS10Tbl st_1154 2 [T,F,F,T] h957 = true := rfl
private def t958 : ShortTree := (SN (some (DF 7)) (PL 3 1) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,F,F,T,F] t958 = true := rfl
private def t959 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2134 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SL (DF 7)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,F,F,T,T] t959 = true := rfl
private def t956 : ShortTree := SN (some h957) t958 t959
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,F,F,T] t956 = true := checkShortTree_node_of h957_ok t958_ok t959_ok
private def t953 : ShortTree := SN (some h954) t955 t956
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,F,F] t953 = true := checkShortTree_node_of h954_ok t955_ok t956_ok
private def t960 : ShortTree := (PL 7 0)
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,F,T] t960 = true := rfl
private def t951 : ShortTree := SN (some h952) t953 t960
private theorem t951_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,F] t951 = true := checkShortTree_node_of h952_ok t953_ok t960_ok
private def t961 : ShortTree := (PL 7 0)
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T,T] t961 = true := rfl
private def t949 : ShortTree := SN (some h950) t951 t961
private theorem t949_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [T] t949 = true := checkShortTree_node_of h950_ok t951_ok t961_ok
private def t947 : ShortTree := SN none t948 t949
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_1154 2 T [] t947 = true := checkShortTree_node_of rfl t948_ok t949_ok
private theorem st_1154_ok : ∃ st mv, certSigmaS10Tbl.get 1154 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1154) (mv := MF 2 T (LS (SW 2132 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) t947) rfl (checkSigmaMove_freeze_of rfl rfl t947_ok)

private def sl38 : List SigmaMove := [
  (MF 0 T (LS (SW 2135 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2136 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 1155 sl38 = true := rfl

private def sl39 : List SigmaMove := [
  (MF 2 T (LS (SW 2137 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (HS (SW 2133 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PL 3 1) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (PL 9 1) (PL 3 1))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))),
  (MF 0 T (LS (SW 2138 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 1157 sl39 = true := rfl

private def st_1159 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t962 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SL (HS (SW 2140 0 1 0 0 [0,1,3,2,7,4,5,6]))) (PL 3 1))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0)))
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_1159 2 T [] t962 = true := rfl
private theorem st_1159_ok : ∃ st mv, certSigmaS10Tbl.get 1159 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1159) (mv := MF 2 T (LS (SW 2139 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) t962) rfl (checkSigmaMove_freeze_of rfl rfl t962_ok)

private def sl40 : List SigmaMove := [
  (MF 0 T (LS (SW 2141 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 2 T (LS (SW 2142 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (PL 9 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))),
  (MF 0 T (LS (SW 2143 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2144 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 1160 sl40 = true := rfl

private def sl41 : List SigmaMove := [
  (MF 0 T (LS (SW 2145 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 1164 sl41 = true := rfl

private def st_1165 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t963 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2147 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_1165 0 T [] t963 = true := rfl
private theorem st_1165_ok : ∃ st mv, certSigmaS10Tbl.get 1165 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1165) (mv := MF 0 T (LS (SW 2146 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t963) rfl (checkSigmaMove_freeze_of rfl rfl t963_ok)

theorem sigmaS10P12_ok :
    ∀ i, 1008 ≤ i → i < 1166 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1075
  · 
    by_cases h1 : i < 1041
    · 
      by_cases h2 : i < 1024
      · 
        by_cases h3 : i < 1016
        · 
          by_cases h4 : i < 1012
          · 
            by_cases h5 : i < 1010
            · 
              by_cases h6 : i < 1009
              · exact (by omega : 1008 = i) ▸ st_1008_ok
              · exact (by omega : 1009 = i) ▸ st_1009_ok
            · 
              by_cases h7 : i < 1011
              · exact (by omega : 1010 = i) ▸ st_1010_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1012; omega)
          · 
            by_cases h8 : i < 1014
            · 
              by_cases h9 : i < 1013
              · exact (by omega : 1012 = i) ▸ st_1012_ok
              · exact (by omega : 1013 = i) ▸ st_1013_ok
            · 
              by_cases h10 : i < 1015
              · exact (by omega : 1014 = i) ▸ st_1014_ok
              · exact (by omega : 1015 = i) ▸ st_1015_ok
        · 
          by_cases h11 : i < 1020
          · 
            by_cases h12 : i < 1018
            · 
              by_cases h13 : i < 1017
              · exact (by omega : 1016 = i) ▸ st_1016_ok
              · exact (by omega : 1017 = i) ▸ st_1017_ok
            · 
              by_cases h14 : i < 1019
              · exact (by omega : 1018 = i) ▸ st_1018_ok
              · exact (by omega : 1019 = i) ▸ st_1019_ok
          · 
            by_cases h15 : i < 1022
            · 
              by_cases h16 : i < 1021
              · exact (by omega : 1020 = i) ▸ st_1020_ok
              · exact (by omega : 1021 = i) ▸ st_1021_ok
            · 
              by_cases h17 : i < 1023
              · exact (by omega : 1022 = i) ▸ st_1022_ok
              · exact (by omega : 1023 = i) ▸ st_1023_ok
      · 
        by_cases h18 : i < 1032
        · 
          by_cases h19 : i < 1028
          · 
            by_cases h20 : i < 1026
            · 
              by_cases h21 : i < 1025
              · exact (by omega : 1024 = i) ▸ st_1024_ok
              · exact (by omega : 1025 = i) ▸ st_1025_ok
            · 
              by_cases h22 : i < 1027
              · exact (by omega : 1026 = i) ▸ st_1026_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1028; omega)
          · 
            by_cases h23 : i < 1030
            · 
              by_cases h24 : i < 1029
              · exact (by omega : 1028 = i) ▸ st_1028_ok
              · exact (by omega : 1029 = i) ▸ st_1029_ok
            · 
              by_cases h25 : i < 1031
              · exact (by omega : 1030 = i) ▸ st_1030_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1032; omega)
        · 
          by_cases h26 : i < 1036
          · 
            by_cases h27 : i < 1034
            · 
              by_cases h28 : i < 1033
              · exact (by omega : 1032 = i) ▸ st_1032_ok
              · exact (by omega : 1033 = i) ▸ st_1033_ok
            · 
              by_cases h29 : i < 1035
              · exact (by omega : 1034 = i) ▸ st_1034_ok
              · exact (by omega : 1035 = i) ▸ st_1035_ok
          · 
            by_cases h30 : i < 1038
            · 
              by_cases h31 : i < 1037
              · exact (by omega : 1036 = i) ▸ st_1036_ok
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1038; omega)
            · 
              by_cases h32 : i < 1039
              · exact (by omega : 1038 = i) ▸ st_1038_ok
              · 
                by_cases h33 : i < 1040
                · exact (by omega : 1039 = i) ▸ st_1039_ok
                · exact (by omega : 1040 = i) ▸ st_1040_ok
    · 
      by_cases h34 : i < 1058
      · 
        by_cases h35 : i < 1049
        · 
          by_cases h36 : i < 1045
          · 
            by_cases h37 : i < 1043
            · 
              by_cases h38 : i < 1042
              · exact (by omega : 1041 = i) ▸ st_1041_ok
              · exact (by omega : 1042 = i) ▸ st_1042_ok
            · 
              by_cases h39 : i < 1044
              · exact (by omega : 1043 = i) ▸ st_1043_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1045; omega)
          · 
            by_cases h40 : i < 1047
            · 
              by_cases h41 : i < 1046
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1046; omega)
              · exact (by omega : 1046 = i) ▸ st_1046_ok
            · 
              by_cases h42 : i < 1048
              · exact (by omega : 1047 = i) ▸ st_1047_ok
              · exact (by omega : 1048 = i) ▸ st_1048_ok
        · 
          by_cases h43 : i < 1053
          · 
            by_cases h44 : i < 1051
            · 
              by_cases h45 : i < 1050
              · exact (by omega : 1049 = i) ▸ st_1049_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1051; omega)
            · 
              by_cases h46 : i < 1052
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1052; omega)
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1053; omega)
          · 
            by_cases h47 : i < 1055
            · 
              by_cases h48 : i < 1054
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1054; omega)
              · exact (by omega : 1054 = i) ▸ st_1054_ok
            · 
              by_cases h49 : i < 1056
              · exact (by omega : 1055 = i) ▸ st_1055_ok
              · 
                by_cases h50 : i < 1057
                · exact (by omega : 1056 = i) ▸ st_1056_ok
                · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1058; omega)
      · 
        by_cases h51 : i < 1066
        · 
          by_cases h52 : i < 1062
          · 
            by_cases h53 : i < 1060
            · 
              by_cases h54 : i < 1059
              · exact (by omega : 1058 = i) ▸ st_1058_ok
              · exact (by omega : 1059 = i) ▸ st_1059_ok
            · 
              by_cases h55 : i < 1061
              · exact (by omega : 1060 = i) ▸ st_1060_ok
              · exact (by omega : 1061 = i) ▸ st_1061_ok
          · 
            by_cases h56 : i < 1064
            · 
              by_cases h57 : i < 1063
              · exact (by omega : 1062 = i) ▸ st_1062_ok
              · exact (by omega : 1063 = i) ▸ st_1063_ok
            · 
              by_cases h58 : i < 1065
              · exact (by omega : 1064 = i) ▸ st_1064_ok
              · exact (by omega : 1065 = i) ▸ st_1065_ok
        · 
          by_cases h59 : i < 1070
          · 
            by_cases h60 : i < 1068
            · 
              by_cases h61 : i < 1067
              · exact (by omega : 1066 = i) ▸ st_1066_ok
              · exact (by omega : 1067 = i) ▸ st_1067_ok
            · 
              by_cases h62 : i < 1069
              · exact (by omega : 1068 = i) ▸ st_1068_ok
              · exact (by omega : 1069 = i) ▸ st_1069_ok
          · 
            by_cases h63 : i < 1072
            · 
              by_cases h64 : i < 1071
              · exact (by omega : 1070 = i) ▸ st_1070_ok
              · exact (by omega : 1071 = i) ▸ st_1071_ok
            · 
              by_cases h65 : i < 1073
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1073; omega)
              · 
                by_cases h66 : i < 1074
                · exact (by omega : 1073 = i) ▸ st_1073_ok
                · exact (by omega : 1074 = i) ▸ st_1074_ok
  · 
    by_cases h67 : i < 1108
    · 
      by_cases h68 : i < 1091
      · 
        by_cases h69 : i < 1083
        · 
          by_cases h70 : i < 1079
          · 
            by_cases h71 : i < 1077
            · 
              by_cases h72 : i < 1076
              · exact (by omega : 1075 = i) ▸ st_1075_ok
              · exact (by omega : 1076 = i) ▸ st_1076_ok
            · 
              by_cases h73 : i < 1078
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1078; omega)
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1079; omega)
          · 
            by_cases h74 : i < 1081
            · 
              by_cases h75 : i < 1080
              · exact (by omega : 1079 = i) ▸ st_1079_ok
              · exact (by omega : 1080 = i) ▸ st_1080_ok
            · 
              by_cases h76 : i < 1082
              · exact (by omega : 1081 = i) ▸ st_1081_ok
              · exact (by omega : 1082 = i) ▸ st_1082_ok
        · 
          by_cases h77 : i < 1087
          · 
            by_cases h78 : i < 1085
            · 
              by_cases h79 : i < 1084
              · exact (by omega : 1083 = i) ▸ st_1083_ok
              · exact (by omega : 1084 = i) ▸ st_1084_ok
            · 
              by_cases h80 : i < 1086
              · exact (by omega : 1085 = i) ▸ st_1085_ok
              · exact (by omega : 1086 = i) ▸ st_1086_ok
          · 
            by_cases h81 : i < 1089
            · 
              by_cases h82 : i < 1088
              · exact (by omega : 1087 = i) ▸ st_1087_ok
              · exact (by omega : 1088 = i) ▸ st_1088_ok
            · 
              by_cases h83 : i < 1090
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1090; omega)
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1091; omega)
      · 
        by_cases h84 : i < 1099
        · 
          by_cases h85 : i < 1095
          · 
            by_cases h86 : i < 1093
            · 
              by_cases h87 : i < 1092
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1092; omega)
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1093; omega)
            · 
              by_cases h88 : i < 1094
              · exact (by omega : 1093 = i) ▸ st_1093_ok
              · exact (by omega : 1094 = i) ▸ st_1094_ok
          · 
            by_cases h89 : i < 1097
            · 
              by_cases h90 : i < 1096
              · exact (by omega : 1095 = i) ▸ st_1095_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1097; omega)
            · 
              by_cases h91 : i < 1098
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1098; omega)
              · exact (by omega : 1098 = i) ▸ st_1098_ok
        · 
          by_cases h92 : i < 1103
          · 
            by_cases h93 : i < 1101
            · 
              by_cases h94 : i < 1100
              · exact (by omega : 1099 = i) ▸ st_1099_ok
              · exact (by omega : 1100 = i) ▸ st_1100_ok
            · 
              by_cases h95 : i < 1102
              · exact (by omega : 1101 = i) ▸ st_1101_ok
              · exact (by omega : 1102 = i) ▸ st_1102_ok
          · 
            by_cases h96 : i < 1105
            · 
              by_cases h97 : i < 1104
              · exact (by omega : 1103 = i) ▸ st_1103_ok
              · exact (by omega : 1104 = i) ▸ st_1104_ok
            · 
              by_cases h98 : i < 1106
              · exact (by omega : 1105 = i) ▸ st_1105_ok
              · 
                by_cases h99 : i < 1107
                · exact (by omega : 1106 = i) ▸ st_1106_ok
                · exact (by omega : 1107 = i) ▸ st_1107_ok
    · 
      by_cases h100 : i < 1138
      · 
        by_cases h101 : i < 1122
        · 
          by_cases h102 : i < 1112
          · 
            by_cases h103 : i < 1110
            · 
              by_cases h104 : i < 1109
              · exact (by omega : 1108 = i) ▸ st_1108_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1110; omega)
            · 
              by_cases h105 : i < 1111
              · exact (by omega : 1110 = i) ▸ st_1110_ok
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1112; omega)
          · 
            by_cases h106 : i < 1118
            · 
              by_cases h107 : i < 1115
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1115; omega)
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1118; omega)
            · 
              by_cases h108 : i < 1120
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1120; omega)
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1122; omega)
        · 
          by_cases h109 : i < 1127
          · 
            by_cases h110 : i < 1125
            · 
              by_cases h111 : i < 1124
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1124; omega)
              · exact (by omega : 1124 = i) ▸ st_1124_ok
            · 
              by_cases h112 : i < 1126
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1126; omega)
              · exact (by omega : 1126 = i) ▸ st_1126_ok
          · 
            by_cases h113 : i < 1131
            · 
              by_cases h114 : i < 1128
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1128; omega)
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1131; omega)
            · 
              by_cases h115 : i < 1134
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1134; omega)
              · 
                by_cases h116 : i < 1136
                · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1136; omega)
                · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 1138; omega)
      · 
        by_cases h117 : i < 1152
        · 
          by_cases h118 : i < 1144
          · 
            by_cases h119 : i < 1141
            · 
              by_cases h120 : i < 1140
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 1140; omega)
              · exact (by omega : 1140 = i) ▸ st_1140_ok
            · 
              by_cases h121 : i < 1142
              · exact (by omega : 1141 = i) ▸ st_1141_ok
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 1144; omega)
          · 
            by_cases h122 : i < 1147
            · 
              by_cases h123 : i < 1146
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 1146; omega)
              · exact (by omega : 1146 = i) ▸ st_1146_ok
            · 
              by_cases h124 : i < 1151
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 1151; omega)
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 1152; omega)
        · 
          by_cases h125 : i < 1157
          · 
            by_cases h126 : i < 1154
            · 
              by_cases h127 : i < 1153
              · exact (by omega : 1152 = i) ▸ st_1152_ok
              · exact (by omega : 1153 = i) ▸ st_1153_ok
            · 
              by_cases h128 : i < 1155
              · exact (by omega : 1154 = i) ▸ st_1154_ok
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 1157; omega)
          · 
            by_cases h129 : i < 1160
            · 
              by_cases h130 : i < 1159
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 1159; omega)
              · exact (by omega : 1159 = i) ▸ st_1159_ok
            · 
              by_cases h131 : i < 1164
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 1164; omega)
              · 
                by_cases h132 : i < 1165
                · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 1165; omega)
                · exact (by omega : 1165 = i) ▸ st_1165_ok

end SigmaS10P12

end XYXAvoid
