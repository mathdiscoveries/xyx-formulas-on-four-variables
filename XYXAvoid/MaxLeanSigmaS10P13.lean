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
# Pure-Kernel `W_sigma` Verification Part 13 for `S10` (states 1166..1292)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P13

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

private def st_1166 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 1)
private def t1 : ShortTree := (SN (some (HS (SW 2149 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PL 5 1) (SN (some (HS (SW 2150 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2151 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 2 1) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [F] t1 = true := rfl
private def h3 : HereWit := (DF 2)
private theorem h3_ok : checkHereWit certSigmaS10Tbl st_1166 3 [T] h3 = true := rfl
private def h5 : HereWit := (DF 2)
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_1166 3 [T,F] h5 = true := rfl
private def h7 : HereWit := (HS (SW 2152 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_1166 3 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,F,F,F] t8 = true := rfl
private def h10 : HereWit := (HS (SW 2153 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_1166 3 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (HS (SW 2154 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PL 5 1) (SN (some (HS (SW 2155 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2156 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (HS (SW 2157 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,F,F,T,F] t11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2158 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2159 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (DF 5)) (SL (HS (SW 2160 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PL 5 1))) PF) PF)) PF) PF)
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,F,F,T,T] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t13 : ShortTree := (PL 2 1)
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,F,T] t13 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t13
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t13_ok
private def t14 : ShortTree := (PL 2 1)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T,T] t14 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_1166 3 T [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_1166_ok : ∃ st mv, certSigmaS10Tbl.get 1166 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1166) (mv := MF 3 T (LS (SW 2148 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1167 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 0)
private def t16 : ShortTree := (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2162 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_1167 0 T [F] t16 = true := rfl
private def t17 : ShortTree := (SN (some (HS (SW 2163 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2164 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1))) (PL 0 0)) (PL 0 0))
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1167 0 T [T] t17 = true := rfl
private def t15 : ShortTree := SN none t16 t17
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_1167 0 T [] t15 = true := checkShortTree_node_of rfl t16_ok t17_ok
private theorem st_1167_ok : ∃ st mv, certSigmaS10Tbl.get 1167 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1167) (mv := MF 0 T (LS (SW 2161 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 2165 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2166 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1168 sl0 = true := rfl

private def st_1170 : SState := (SS [(SF [0] [] [T,F,F,T] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 0)
private def t18 : ShortTree := (SN none (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF))) (SN (some (DF 0)) (SN (some (HS (SW 2168 1 2 0 0 [0,2,3,4,1,5,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_1170 0 T [] t18 = true := rfl
private theorem st_1170_ok : ∃ st mv, certSigmaS10Tbl.get 1170 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1170) (mv := MF 0 T (LS (SW 2167 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t18) rfl (checkSigmaMove_freeze_of rfl rfl t18_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 2169 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1171 sl1 = true := rfl

private def st_1172 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 0)
private def t19 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2171 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) PF) (PR 7 0))) PF) (PR 3 2))) (PR 7 0))
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_1172 2 F [] t19 = true := rfl
private theorem st_1172_ok : ∃ st mv, certSigmaS10Tbl.get 1172 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1172) (mv := MF 2 F (LS (SW 2170 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t19) rfl (checkSigmaMove_freeze_of rfl rfl t19_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 2172 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 2 T (LS (SW 2173 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (SN none (SN (some (DF 7)) (PL 3 1) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (PL 7 0) (PL 3 1))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1173 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 2174 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2175 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2176 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1175 sl3 = true := rfl

private def st_1178 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 0)
private def t20 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2178 1 2 0 0 [0,2,3,4,1,5,7,6]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_1178 0 T [] t20 = true := rfl
private theorem st_1178_ok : ∃ st mv, certSigmaS10Tbl.get 1178 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1178) (mv := MF 0 T (LS (SW 2177 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t20) rfl (checkSigmaMove_freeze_of rfl rfl t20_ok)

private def st_1179 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 1)
private def t22 : ShortTree := (SN (some (HS (SW 2180 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 4 1) (SN (some (HS (SW 2181 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2182 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 1 1) (PL 4 1)) (PL 4 1))) PF) PF)))
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [F] t22 = true := rfl
private def h24 : HereWit := (DF 1)
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_1179 2 [T] h24 = true := rfl
private def h26 : HereWit := (DF 1)
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_1179 2 [T,F] h26 = true := rfl
private def h28 : HereWit := (HS (SW 2183 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_1179 2 [T,F,F] h28 = true := rfl
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,F,F,F] t29 = true := rfl
private def h31 : HereWit := (HS (SW 2184 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h31_ok : checkHereWit certSigmaS10Tbl st_1179 2 [T,F,F,T] h31 = true := rfl
private def t32 : ShortTree := (SN (some (HS (SW 2185 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 4 1) (SN (some (HS (SW 2186 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2187 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 2188 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,F,F,T,F] t32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2189 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2190 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 4)) (SL (HS (SW 2191 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 4 1))) PF) PF)) PF) PF)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,F,F,T,T] t33 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t33
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,F,F,T] t30 = true := checkShortTree_node_of h31_ok t32_ok t33_ok
private def t27 : ShortTree := SN (some h28) t29 t30
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,F,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t30_ok
private def t34 : ShortTree := (PL 1 1)
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,F,T] t34 = true := rfl
private def t25 : ShortTree := SN (some h26) t27 t34
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t34_ok
private def t35 : ShortTree := (PL 1 1)
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T,T] t35 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t35
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [T] t23 = true := checkShortTree_node_of h24_ok t25_ok t35_ok
private def t21 : ShortTree := SN none t22 t23
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_1179 2 T [] t21 = true := checkShortTree_node_of rfl t22_ok t23_ok
private theorem st_1179_ok : ∃ st mv, certSigmaS10Tbl.get 1179 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1179) (mv := MF 2 T (LS (SW 2179 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) t21) rfl (checkSigmaMove_freeze_of rfl rfl t21_ok)

private def st_1180 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t37 : ShortTree := (PL 9 1)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [F] t37 = true := rfl
private def h39 : HereWit := (DF 6)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_1180 2 [T] h39 = true := rfl
private def h41 : HereWit := (DF 6)
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_1180 2 [T,F] h41 = true := rfl
private def h43 : HereWit := (HS (SW 2193 0 1 0 0 [0,1,3,2,4,7,5,6]))
private theorem h43_ok : checkHereWit certSigmaS10Tbl st_1180 2 [T,F,F] h43 = true := rfl
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,F,F,F] t44 = true := rfl
private def h46 : HereWit := (DF 7)
private theorem h46_ok : checkHereWit certSigmaS10Tbl st_1180 2 [T,F,F,T] h46 = true := rfl
private def t47 : ShortTree := (SN (some (DF 7)) (PL 3 1) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 6 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,F,F,T,F] t47 = true := rfl
private def t48 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2194 0 1 0 0 [0,1,3,2,4,7,5,6]))) PF (SN (some (DF 3)) (SL (DF 7)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,F,F,T,T] t48 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t42 : ShortTree := SN (some h43) t44 t45
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,F,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t45_ok
private def t49 : ShortTree := (PL 6 1)
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,F,T] t49 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t49
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t49_ok
private def t50 : ShortTree := (PL 6 1)
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T,T] t50 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t50
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [T] t38 = true := checkShortTree_node_of h39_ok t40_ok t50_ok
private def t36 : ShortTree := SN none t37 t38
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_1180 2 T [] t36 = true := checkShortTree_node_of rfl t37_ok t38_ok
private theorem st_1180_ok : ∃ st mv, certSigmaS10Tbl.get 1180 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1180) (mv := MF 2 T (LS (SW 2192 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) t36) rfl (checkSigmaMove_freeze_of rfl rfl t36_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 2195 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 1 T (LS (SW 2196 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (PL 4 0) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1181 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 2 T (LS (SW 2197 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (HS (SW 2198 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PL 3 1) (SN (some (DF 7)) (PL 6 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (PL 9 1) (PL 3 1))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 0)) (PL 7 0))) (PL 6 1)) (PL 6 1)))),
  (MF 1 T (LS (SW 2199 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1183 sl5 = true := rfl

private def st_1185 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t51 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 2201 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1185 1 F [] t51 = true := rfl
private theorem st_1185_ok : ∃ st mv, certSigmaS10Tbl.get 1185 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1185) (mv := MF 1 F (LS (SW 2200 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) t51) rfl (checkSigmaMove_freeze_of rfl rfl t51_ok)

private def sl6 : List SigmaMove := [
  (MF 1 T (LS (SW 2202 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 2 T (LS (SW 2203 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (PL 9 1) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 0)) (PL 7 0))) (PL 6 1)) (PL 6 1)))),
  (MF 1 T (LS (SW 2204 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 1 T (LS (SW 2205 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1186 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 2206 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1190 sl7 = true := rfl

private def st_1191 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t52 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2208 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_1191 0 T [] t52 = true := rfl
private theorem st_1191_ok : ∃ st mv, certSigmaS10Tbl.get 1191 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1191) (mv := MF 0 T (LS (SW 2207 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t52) rfl (checkSigmaMove_freeze_of rfl rfl t52_ok)

private def st_1192 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 1)
private def t54 : ShortTree := (SN (some (HS (SW 1193 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PL 6 1) (SN (some (HS (SW 1194 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1195 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 2 1) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [F] t54 = true := rfl
private def h56 : HereWit := (DF 2)
private theorem h56_ok : checkHereWit certSigmaS10Tbl st_1192 3 [T] h56 = true := rfl
private def h58 : HereWit := (DF 2)
private theorem h58_ok : checkHereWit certSigmaS10Tbl st_1192 3 [T,F] h58 = true := rfl
private def h60 : HereWit := (HS (SW 1196 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_1192 3 [T,F,F] h60 = true := rfl
private def t61 : ShortTree := PF
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,F,F,F] t61 = true := rfl
private def h63 : HereWit := (HS (SW 1197 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_1192 3 [T,F,F,T] h63 = true := rfl
private def t64 : ShortTree := (SN (some (HS (SW 1198 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PL 6 1) (SN (some (HS (SW 1199 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1200 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (HS (SW 1201 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,F,F,T,F] t64 = true := rfl
private def t65 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1202 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1203 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (DF 6)) (SL (HS (SW 1204 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PL 6 1))) PF) PF)) PF) PF)
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,F,F,T,T] t65 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t65
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,F,F,T] t62 = true := checkShortTree_node_of h63_ok t64_ok t65_ok
private def t59 : ShortTree := SN (some h60) t61 t62
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,F,F] t59 = true := checkShortTree_node_of h60_ok t61_ok t62_ok
private def t66 : ShortTree := (PL 2 1)
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,F,T] t66 = true := rfl
private def t57 : ShortTree := SN (some h58) t59 t66
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,F] t57 = true := checkShortTree_node_of h58_ok t59_ok t66_ok
private def t67 : ShortTree := (PL 2 1)
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T,T] t67 = true := rfl
private def t55 : ShortTree := SN (some h56) t57 t67
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [T] t55 = true := checkShortTree_node_of h56_ok t57_ok t67_ok
private def t53 : ShortTree := SN none t54 t55
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_1192 3 T [] t53 = true := checkShortTree_node_of rfl t54_ok t55_ok
private theorem st_1192_ok : ∃ st mv, certSigmaS10Tbl.get 1192 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1192) (mv := MF 3 T (LS (SW 2209 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) t53) rfl (checkSigmaMove_freeze_of rfl rfl t53_ok)

private def st_1193 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t69 : ShortTree := (PL 9 1)
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [F] t69 = true := rfl
private def h71 : HereWit := (DF 6)
private theorem h71_ok : checkHereWit certSigmaS10Tbl st_1193 2 [T] h71 = true := rfl
private def h73 : HereWit := (DF 6)
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_1193 2 [T,F] h73 = true := rfl
private def h75 : HereWit := (HS (SW 2211 0 1 0 0 [0,6,1,2,3,7,4,5]))
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_1193 2 [T,F,F] h75 = true := rfl
private def t76 : ShortTree := PF
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,F,F,F] t76 = true := rfl
private def h78 : HereWit := (DF 6)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_1193 2 [T,F,F,T] h78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 6)) (PL 5 1) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF)))
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,F,F,T,F] t79 = true := rfl
private def t80 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HS (SW 2212 0 1 0 0 [0,6,1,2,3,7,4,5]))) PF (SN (some (DF 5)) (SL (DF 6)) (PL 5 1))) PF) PF)) PF) PF)
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,F,F,T,T] t80 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,F,F,T] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,F,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t81 : ShortTree := (PL 6 0)
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,F,T] t81 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t81
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t81_ok
private def t82 : ShortTree := (PL 6 0)
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T,T] t82 = true := rfl
private def t70 : ShortTree := SN (some h71) t72 t82
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [T] t70 = true := checkShortTree_node_of h71_ok t72_ok t82_ok
private def t68 : ShortTree := SN none t69 t70
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_1193 2 T [] t68 = true := checkShortTree_node_of rfl t69_ok t70_ok
private theorem st_1193_ok : ∃ st mv, certSigmaS10Tbl.get 1193 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1193) (mv := MF 2 T (LS (SW 2210 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t68) rfl (checkSigmaMove_freeze_of rfl rfl t68_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LS (SW 2213 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2214 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1194 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 2 T (LS (SW 2215 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (HS (SW 2211 1 0 0 0 [7,3,5,4,6,0,2,1]))) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 9)) PF (SN (some (DF 5)) (PL 9 1) (PL 5 1))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 5 1) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0)))),
  (MF 0 T (LS (SW 2216 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1196 sl9 = true := rfl

private def st_1198 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t83 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 9 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SL (HS (SW 2218 0 1 0 0 [0,6,1,2,3,7,4,5]))) (PL 5 1))) PF) PF)) PF) PF))) (PL 6 0)) (PL 6 0)))
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_1198 2 T [] t83 = true := rfl
private theorem st_1198_ok : ∃ st mv, certSigmaS10Tbl.get 1198 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1198) (mv := MF 2 T (LS (SW 2217 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t83) rfl (checkSigmaMove_freeze_of rfl rfl t83_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 2219 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 2 T (LS (SW 2220 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (PL 9 1) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 5 1) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0)))),
  (MF 0 T (LS (SW 2221 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 2222 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1199 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 T (LS (SW 2223 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1203 sl11 = true := rfl

private def st_1204 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t84 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2225 1 2 0 0 [0,1,2,3,4,6,5,7]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_1204 0 T [] t84 = true := rfl
private theorem st_1204_ok : ∃ st mv, certSigmaS10Tbl.get 1204 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1204) (mv := MF 0 T (LS (SW 2224 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t84) rfl (checkSigmaMove_freeze_of rfl rfl t84_ok)

private def st_1205 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 1)
private def t86 : ShortTree := (SN (some (HS (SW 2227 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PL 4 1) (SN (some (HS (SW 2228 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2229 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 1 1) (PL 4 1)) (PL 4 1))) PF) PF)))
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [F] t86 = true := rfl
private def h88 : HereWit := (DF 1)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_1205 2 [T] h88 = true := rfl
private def h90 : HereWit := (DF 1)
private theorem h90_ok : checkHereWit certSigmaS10Tbl st_1205 2 [T,F] h90 = true := rfl
private def h92 : HereWit := (HS (SW 2230 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))
private theorem h92_ok : checkHereWit certSigmaS10Tbl st_1205 2 [T,F,F] h92 = true := rfl
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,F,F,F] t93 = true := rfl
private def h95 : HereWit := (HS (SW 2231 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))
private theorem h95_ok : checkHereWit certSigmaS10Tbl st_1205 2 [T,F,F,T] h95 = true := rfl
private def t96 : ShortTree := (SN (some (HS (SW 2232 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PL 4 1) (SN (some (HS (SW 2233 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2234 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (HS (SW 2235 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,F,F,T,F] t96 = true := rfl
private def t97 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2236 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2237 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (DF 4)) (SL (HS (SW 2238 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PL 4 1))) PF) PF)) PF) PF)
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,F,F,T,T] t97 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t97
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,F,F,T] t94 = true := checkShortTree_node_of h95_ok t96_ok t97_ok
private def t91 : ShortTree := SN (some h92) t93 t94
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,F,F] t91 = true := checkShortTree_node_of h92_ok t93_ok t94_ok
private def t98 : ShortTree := (PL 1 1)
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,F,T] t98 = true := rfl
private def t89 : ShortTree := SN (some h90) t91 t98
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t98_ok
private def t99 : ShortTree := (PL 1 1)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T,T] t99 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t99
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [T] t87 = true := checkShortTree_node_of h88_ok t89_ok t99_ok
private def t85 : ShortTree := SN none t86 t87
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_1205 2 T [] t85 = true := checkShortTree_node_of rfl t86_ok t87_ok
private theorem st_1205_ok : ∃ st mv, certSigmaS10Tbl.get 1205 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1205) (mv := MF 2 T (LS (SW 2226 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) t85) rfl (checkSigmaMove_freeze_of rfl rfl t85_ok)

private def st_1206 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t101 : ShortTree := (PL 9 1)
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [F] t101 = true := rfl
private def h103 : HereWit := (DF 5)
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_1206 2 [T] h103 = true := rfl
private def h105 : HereWit := (DF 5)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_1206 2 [T,F] h105 = true := rfl
private def h107 : HereWit := (HS (SW 2240 0 1 0 0 [0,6,1,2,3,7,4,5]))
private theorem h107_ok : checkHereWit certSigmaS10Tbl st_1206 2 [T,F,F] h107 = true := rfl
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,F,F,F] t108 = true := rfl
private def h110 : HereWit := (DF 6)
private theorem h110_ok : checkHereWit certSigmaS10Tbl st_1206 2 [T,F,F,T] h110 = true := rfl
private def t111 : ShortTree := (SN (some (DF 6)) (PL 7 2) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 5 1) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF)))
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,F,F,T,F] t111 = true := rfl
private def t112 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HS (SW 2241 0 1 0 0 [0,6,1,2,3,7,4,5]))) PF (SN (some (DF 6)) (SL (DF 6)) (PL 7 2))) PF) PF)) PF) PF)
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,F,F,T,T] t112 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t112
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,F,F,T] t109 = true := checkShortTree_node_of h110_ok t111_ok t112_ok
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,F,F] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t113 : ShortTree := (PL 5 1)
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,F,T] t113 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t113
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,F] t104 = true := checkShortTree_node_of h105_ok t106_ok t113_ok
private def t114 : ShortTree := (PL 5 1)
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T,T] t114 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t114
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [T] t102 = true := checkShortTree_node_of h103_ok t104_ok t114_ok
private def t100 : ShortTree := SN none t101 t102
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_1206 2 T [] t100 = true := checkShortTree_node_of rfl t101_ok t102_ok
private theorem st_1206_ok : ∃ st mv, certSigmaS10Tbl.get 1206 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1206) (mv := MF 2 T (LS (SW 2239 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) t100) rfl (checkSigmaMove_freeze_of rfl rfl t100_ok)

private def sl12 : List SigmaMove := [
  (MF 1 T (LS (SW 2242 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0))),
  (MF 1 T (LS (SW 2243 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PL 2 1) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 2)) (PL 3 0) (PL 2 1))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 3)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0))) (PL 3 0)) (PL 3 0))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1207 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 2 T (LS (SW 2244 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (HS (SW 2245 0 1 0 0 [6,0,1,2,7,3,4,5]))) (PL 7 2) (SN (some (DF 6)) (PL 5 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 9)) PF (SN (some (DF 6)) (PL 9 1) (PL 7 2))) PF) PF))) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 7 2) (PL 6 0)) (PL 6 0))) (PL 5 1)) (PL 5 1)))),
  (MF 1 T (LS (SW 2246 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1209 sl13 = true := rfl

private def st_1211 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t115 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (HS (SW 2248 0 2 0 0 [0,3,1,2,5,4,6,8,7])))) PF) PF))) PF) (PR 3 0))) PF) (PR 2 2))) (PR 3 0))
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_1211 1 F [] t115 = true := rfl
private theorem st_1211_ok : ∃ st mv, certSigmaS10Tbl.get 1211 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1211) (mv := MF 1 F (LS (SW 2247 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) t115) rfl (checkSigmaMove_freeze_of rfl rfl t115_ok)

private def sl14 : List SigmaMove := [
  (MF 1 T (LS (SW 2249 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0))),
  (MF 2 T (LS (SW 2250 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (PL 9 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 7 2) (PL 6 0)) (PL 6 0))) (PL 5 1)) (PL 5 1)))),
  (MF 1 T (LS (SW 2251 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0))),
  (MF 1 T (LS (SW 2252 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1212 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LS (SW 2253 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1216 sl15 = true := rfl

private def st_1217 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t116 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2255 1 2 0 0 [0,1,2,3,4,6,5,7]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_1217 0 T [] t116 = true := rfl
private theorem st_1217_ok : ∃ st mv, certSigmaS10Tbl.get 1217 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1217) (mv := MF 0 T (LS (SW 2254 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t116) rfl (checkSigmaMove_freeze_of rfl rfl t116_ok)

private def st_1218 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 1)
private def h119 : HereWit := (HS (SW 1219 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F] h119 = true := rfl
private def h121 : HereWit := (HS (SW 1220 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h121_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,F] h121 = true := rfl
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,F] t122 = true := rfl
private def h124 : HereWit := (HS (SW 1221 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h124_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,F,T] h124 = true := rfl
private def h126 : HereWit := (HS (SW 1222 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,F,T,F] h126 = true := rfl
private def h128 : HereWit := (HS (SW 1223 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h128_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,F,T,F,F] h128 = true := rfl
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,F,F] t129 = true := rfl
private def h131 : HereWit := (HS (SW 1224 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,F,T,F,F,T] h131 = true := rfl
private def t132 : ShortTree := (SN (some (HS (SW 1225 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1226 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1227 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (HS (SW 1228 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF) PF)))
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,F,T,F] t132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1229 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1230 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF)) PF) PF)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,F,T,T] t133 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,F,T] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t127 : ShortTree := SN (some h128) t129 t130
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,F] t127 = true := checkShortTree_node_of h128_ok t129_ok t130_ok
private def h135 : HereWit := (HS (SW 1231 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,F,T,F,T] h135 = true := rfl
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,T,F] t136 = true := rfl
private def t137 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1232 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1233 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1234 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1235 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1236 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF))) PF) PF)
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,T,T] t137 = true := rfl
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F,T] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def t125 : ShortTree := SN (some h126) t127 t134
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,F] t125 = true := checkShortTree_node_of h126_ok t127_ok t134_ok
private def t138 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1237 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1238 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1239 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1240 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (HS (SW 1241 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T,T] t138 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t138
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F,T] t123 = true := checkShortTree_node_of h124_ok t125_ok t138_ok
private def t120 : ShortTree := SN (some h121) t122 t123
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,F] t120 = true := checkShortTree_node_of h121_ok t122_ok t123_ok
private def h140 : HereWit := (HS (SW 1242 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h140_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,T] h140 = true := rfl
private def t141 : ShortTree := (PL 0 1)
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,F] t141 = true := rfl
private def h143 : HereWit := (DF 0)
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,T,T] h143 = true := rfl
private def h145 : HereWit := (DF 0)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,T,T,F] h145 = true := rfl
private def h147 : HereWit := (HS (SW 1243 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,T,T,F,F] h147 = true := rfl
private def t148 : ShortTree := PF
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,F,F,F] t148 = true := rfl
private def h150 : HereWit := (HS (SW 1244 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_1218 1 [F,T,T,F,F,T] h150 = true := rfl
private def t151 : ShortTree := (SN (some (HS (SW 1245 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 0 1) (SN (some (HS (SW 1246 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1247 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (HS (SW 1248 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF) PF)))
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,F,F,T,F] t151 = true := rfl
private def t152 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1249 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1250 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF)) PF) PF)
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,F,F,T,T] t152 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,F,F,T] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,F,F] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t153 : ShortTree := PF
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,F,T] t153 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t153
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,F] t144 = true := checkShortTree_node_of h145_ok t146_ok t153_ok
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T,T] t154 = true := rfl
private def t142 : ShortTree := SN (some h143) t144 t154
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T,T] t142 = true := checkShortTree_node_of h143_ok t144_ok t154_ok
private def t139 : ShortTree := SN (some h140) t141 t142
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F,T] t139 = true := checkShortTree_node_of h140_ok t141_ok t142_ok
private def t118 : ShortTree := SN (some h119) t120 t139
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [F] t118 = true := checkShortTree_node_of h119_ok t120_ok t139_ok
private def h156 : HereWit := (DF 0)
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_1218 1 [T] h156 = true := rfl
private def h158 : HereWit := (DF 0)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_1218 1 [T,F] h158 = true := rfl
private def h160 : HereWit := (HS (SW 1251 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_1218 1 [T,F,F] h160 = true := rfl
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,F] t161 = true := rfl
private def h163 : HereWit := (HS (SW 1252 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_1218 1 [T,F,F,T] h163 = true := rfl
private def h165 : HereWit := (HS (SW 1253 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_1218 1 [T,F,F,T,F] h165 = true := rfl
private def h167 : HereWit := (HS (SW 1254 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_1218 1 [T,F,F,T,F,F] h167 = true := rfl
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,T,F,F,F] t168 = true := rfl
private def t169 : ShortTree := (SN (some (HS (SW 1255 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1256 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1257 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1258 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1259 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,T,F,F,T] t169 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,T,F,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t170 : ShortTree := (SN (some (HS (SW 1260 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1261 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1262 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 0 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,T,F,T] t170 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t170
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,T,F] t164 = true := checkShortTree_node_of h165_ok t166_ok t170_ok
private def t171 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1263 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1264 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1265 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1266 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,T,T] t171 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t171
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F,T] t162 = true := checkShortTree_node_of h163_ok t164_ok t171_ok
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,F] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t172 : ShortTree := (PL 0 1)
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F,T] t172 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t172
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t172_ok
private def t173 : ShortTree := (PL 0 1)
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T,T] t173 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t173
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [T] t155 = true := checkShortTree_node_of h156_ok t157_ok t173_ok
private def t117 : ShortTree := SN none t118 t155
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_1218 1 T [] t117 = true := checkShortTree_node_of rfl t118_ok t155_ok
private theorem st_1218_ok : ∃ st mv, certSigmaS10Tbl.get 1218 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1218) (mv := MF 1 T (LS (SW 2256 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t117) rfl (checkSigmaMove_freeze_of rfl rfl t117_ok)

private def st_1219 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t175 : ShortTree := (PL 1 1)
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [F] t175 = true := rfl
private def h177 : HereWit := (DF 0)
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_1219 0 [T] h177 = true := rfl
private def h179 : HereWit := (DF 0)
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_1219 0 [T,F] h179 = true := rfl
private def h181 : HereWit := (HS (SW 2258 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h181_ok : checkHereWit certSigmaS10Tbl st_1219 0 [T,F,F] h181 = true := rfl
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,F,F,F] t182 = true := rfl
private def h184 : HereWit := (DF 0)
private theorem h184_ok : checkHereWit certSigmaS10Tbl st_1219 0 [T,F,F,T] h184 = true := rfl
private def t185 : ShortTree := (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,F,F,T,F] t185 = true := rfl
private def t186 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2259 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,F,F,T,T] t186 = true := rfl
private def t183 : ShortTree := SN (some h184) t185 t186
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,F,F,T] t183 = true := checkShortTree_node_of h184_ok t185_ok t186_ok
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,F,F] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t187 : ShortTree := (PL 0 0)
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,F,T] t187 = true := rfl
private def t178 : ShortTree := SN (some h179) t180 t187
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,F] t178 = true := checkShortTree_node_of h179_ok t180_ok t187_ok
private def t188 : ShortTree := (PL 0 0)
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T,T] t188 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t188
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [T] t176 = true := checkShortTree_node_of h177_ok t178_ok t188_ok
private def t174 : ShortTree := SN none t175 t176
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_1219 0 T [] t174 = true := checkShortTree_node_of rfl t175_ok t176_ok
private theorem st_1219_ok : ∃ st mv, certSigmaS10Tbl.get 1219 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1219) (mv := MF 0 T (LS (SW 2257 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t174) rfl (checkSigmaMove_freeze_of rfl rfl t174_ok)

private def st_1220 : SState := (SS [(SF [0] [] [F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T] [T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T]] [] [T])] 0)
private def h191 : HereWit := (DF 0)
private theorem h191_ok : checkHereWit certSigmaS10Tbl st_1220 0 [F] h191 = true := rfl
private def h193 : HereWit := (DF 0)
private theorem h193_ok : checkHereWit certSigmaS10Tbl st_1220 0 [F,F] h193 = true := rfl
private def t194 : ShortTree := PF
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F,F,F] t194 = true := rfl
private def h196 : HereWit := (HS (SW 2261 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_1220 0 [T,F,F] h196 = true := rfl
private def t197 : ShortTree := (PR 0 0)
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F,T,F,F] t197 = true := rfl
private def t198 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 2262 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF)
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T,T,F,F] t198 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t198
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T,F,F] t195 = true := checkShortTree_node_of h196_ok t197_ok t198_ok
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t199 : ShortTree := (PR 0 0)
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T,F] t199 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t199
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F] t190 = true := checkShortTree_node_of h191_ok t192_ok t199_ok
private def h201 : HereWit := (DF 0)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_1220 0 [T] h201 = true := rfl
private def h203 : HereWit := (HS (SW 2263 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h203_ok : checkHereWit certSigmaS10Tbl st_1220 0 [F,T] h203 = true := rfl
private def h205 : HereWit := (HS (SW 2264 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h205_ok : checkHereWit certSigmaS10Tbl st_1220 0 [F,F,T] h205 = true := rfl
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F,F,F,T] t206 = true := rfl
private def h208 : HereWit := (DF 0)
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_1220 0 [T,F,F,T] h208 = true := rfl
private def t209 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F,T,F,F,T] t209 = true := rfl
private def t210 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2265 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)) PF)
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T,T,F,F,T] t210 = true := rfl
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T,F,F,T] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F,F,T] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t211 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF)) PF))) PF) PF)
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T,F,T] t211 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t211
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [F,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t211_ok
private def t212 : ShortTree := (PR 0 0)
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T,T] t212 = true := rfl
private def t200 : ShortTree := SN (some h201) t202 t212
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [T] t200 = true := checkShortTree_node_of h201_ok t202_ok t212_ok
private def t189 : ShortTree := SN none t190 t200
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1220 0 F [] t189 = true := checkShortTree_node_of rfl t190_ok t200_ok
private theorem st_1220_ok : ∃ st mv, certSigmaS10Tbl.get 1220 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1220) (mv := MF 0 F (LS (SW 2260 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t189) rfl (checkSigmaMove_freeze_of rfl rfl t189_ok)

private def st_1221 : SState := (SS [(SF [0] [] [F,F,T,T] [T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T] [T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T] [T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T]] [] [T])] 0)
private def h215 : HereWit := (DF 0)
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_1221 0 [F] h215 = true := rfl
private def h217 : HereWit := (HS (SW 2264 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_1221 0 [F,F] h217 = true := rfl
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1221 0 T [F,F,F] t218 = true := rfl
private def t219 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_1221 0 T [F,F,T] t219 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_1221 0 T [F,F] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t220 : ShortTree := (PL 0 0)
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1221 0 T [F,T] t220 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t220
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_1221 0 T [F] t214 = true := checkShortTree_node_of h215_ok t216_ok t220_ok
private def t221 : ShortTree := (PL 0 0)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_1221 0 T [T] t221 = true := rfl
private def t213 : ShortTree := SN none t214 t221
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1221 0 T [] t213 = true := checkShortTree_node_of rfl t214_ok t221_ok
private theorem st_1221_ok : ∃ st mv, certSigmaS10Tbl.get 1221 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1221) (mv := MF 0 T (LS (SW 2266 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t213) rfl (checkSigmaMove_freeze_of rfl rfl t213_ok)

private def st_1222 : SState := (SS [(SF [0] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T]] [] [T])] 0)
private def t223 : ShortTree := (PL 0 0)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [F] t223 = true := rfl
private def h225 : HereWit := (DF 0)
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_1222 0 [T] h225 = true := rfl
private def h227 : HereWit := (DF 0)
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_1222 0 [T,F] h227 = true := rfl
private def h229 : HereWit := (DF 0)
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_1222 0 [T,F,F] h229 = true := rfl
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,F,F,F] t230 = true := rfl
private def h232 : HereWit := (DF 0)
private theorem h232_ok : checkHereWit certSigmaS10Tbl st_1222 0 [T,F,F,T] h232 = true := rfl
private def t233 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,F,F,T,F] t233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2268 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,F,F,T,T] t234 = true := rfl
private def t231 : ShortTree := SN (some h232) t233 t234
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,F,F,T] t231 = true := checkShortTree_node_of h232_ok t233_ok t234_ok
private def t228 : ShortTree := SN (some h229) t230 t231
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,F,F] t228 = true := checkShortTree_node_of h229_ok t230_ok t231_ok
private def t235 : ShortTree := (PL 0 0)
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,F,T] t235 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t235
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,F] t226 = true := checkShortTree_node_of h227_ok t228_ok t235_ok
private def t236 : ShortTree := (PL 0 0)
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T,T] t236 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t236
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [T] t224 = true := checkShortTree_node_of h225_ok t226_ok t236_ok
private def t222 : ShortTree := SN none t223 t224
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_1222 0 T [] t222 = true := checkShortTree_node_of rfl t223_ok t224_ok
private theorem st_1222_ok : ∃ st mv, certSigmaS10Tbl.get 1222 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1222) (mv := MF 0 T (LS (SW 2267 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t222) rfl (checkSigmaMove_freeze_of rfl rfl t222_ok)

private def st_1223 : SState := (SS [(SF [0] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T]] [] [T])] 0)
private def t238 : ShortTree := (PR 0 0)
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [F] t238 = true := rfl
private def h240 : HereWit := (DF 0)
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_1223 0 [T] h240 = true := rfl
private def h242 : HereWit := (DF 0)
private theorem h242_ok : checkHereWit certSigmaS10Tbl st_1223 0 [F,T] h242 = true := rfl
private def h244 : HereWit := (DF 0)
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_1223 0 [F,F,T] h244 = true := rfl
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [F,F,F,T] t245 = true := rfl
private def h247 : HereWit := (DF 0)
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_1223 0 [T,F,F,T] h247 = true := rfl
private def t248 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [F,T,F,F,T] t248 = true := rfl
private def t249 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2270 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 2271 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF))) PF) PF)) PF)
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [T,T,F,F,T] t249 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [T,F,F,T] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [F,F,T] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def t250 : ShortTree := (PR 0 0)
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [T,F,T] t250 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t250
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [F,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t250_ok
private def t251 : ShortTree := (PR 0 0)
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [T,T] t251 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t251
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [T] t239 = true := checkShortTree_node_of h240_ok t241_ok t251_ok
private def t237 : ShortTree := SN none t238 t239
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_1223 0 F [] t237 = true := checkShortTree_node_of rfl t238_ok t239_ok
private theorem st_1223_ok : ∃ st mv, certSigmaS10Tbl.get 1223 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1223) (mv := MF 0 F (LS (SW 2269 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t237) rfl (checkSigmaMove_freeze_of rfl rfl t237_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LS (SW 2272 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1224 sl16 = true := rfl

private def st_1225 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t253 : ShortTree := (PL 0 0)
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [F] t253 = true := rfl
private def h255 : HereWit := (DF 0)
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_1225 0 [T] h255 = true := rfl
private def h257 : HereWit := (DF 0)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_1225 0 [T,F] h257 = true := rfl
private def h259 : HereWit := (DF 0)
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_1225 0 [T,F,F] h259 = true := rfl
private def t260 : ShortTree := PF
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,F,F,F] t260 = true := rfl
private def h262 : HereWit := (DF 0)
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_1225 0 [T,F,F,T] h262 = true := rfl
private def t263 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2274 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,F,F,T,F] t263 = true := rfl
private def t264 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,F,F,T,T] t264 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t264
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,F,F,T] t261 = true := checkShortTree_node_of h262_ok t263_ok t264_ok
private def t258 : ShortTree := SN (some h259) t260 t261
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,F,F] t258 = true := checkShortTree_node_of h259_ok t260_ok t261_ok
private def t265 : ShortTree := (PL 0 0)
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,F,T] t265 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t265
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t265_ok
private def t266 : ShortTree := (PL 0 0)
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T,T] t266 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t266
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [T] t254 = true := checkShortTree_node_of h255_ok t256_ok t266_ok
private def t252 : ShortTree := SN none t253 t254
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_1225 0 T [] t252 = true := checkShortTree_node_of rfl t253_ok t254_ok
private theorem st_1225_ok : ∃ st mv, certSigmaS10Tbl.get 1225 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1225) (mv := MF 0 T (LS (SW 2273 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t252) rfl (checkSigmaMove_freeze_of rfl rfl t252_ok)

private def st_1226 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [] [T])] 0)
private def t268 : ShortTree := (PR 0 0)
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [F] t268 = true := rfl
private def h270 : HereWit := (DF 0)
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_1226 0 [T] h270 = true := rfl
private def h272 : HereWit := (DF 0)
private theorem h272_ok : checkHereWit certSigmaS10Tbl st_1226 0 [F,T] h272 = true := rfl
private def h274 : HereWit := (DF 0)
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_1226 0 [F,F,T] h274 = true := rfl
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [F,F,F,T] t275 = true := rfl
private def h277 : HereWit := (DF 0)
private theorem h277_ok : checkHereWit certSigmaS10Tbl st_1226 0 [T,F,F,T] h277 = true := rfl
private def t278 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [F,T,F,F,T] t278 = true := rfl
private def t279 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2276 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [T,T,F,F,T] t279 = true := rfl
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [T,F,F,T] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t273 : ShortTree := SN (some h274) t275 t276
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [F,F,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t276_ok
private def t280 : ShortTree := (PR 0 0)
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [T,F,T] t280 = true := rfl
private def t271 : ShortTree := SN (some h272) t273 t280
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [F,T] t271 = true := checkShortTree_node_of h272_ok t273_ok t280_ok
private def t281 : ShortTree := (PR 0 0)
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [T,T] t281 = true := rfl
private def t269 : ShortTree := SN (some h270) t271 t281
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [T] t269 = true := checkShortTree_node_of h270_ok t271_ok t281_ok
private def t267 : ShortTree := SN none t268 t269
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1226 0 F [] t267 = true := checkShortTree_node_of rfl t268_ok t269_ok
private theorem st_1226_ok : ∃ st mv, certSigmaS10Tbl.get 1226 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1226) (mv := MF 0 F (LS (SW 2275 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t267) rfl (checkSigmaMove_freeze_of rfl rfl t267_ok)

private def st_1227 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def t283 : ShortTree := (PR 0 0)
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [F] t283 = true := rfl
private def h285 : HereWit := (DF 0)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_1227 0 [T] h285 = true := rfl
private def h287 : HereWit := (DF 0)
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_1227 0 [F,T] h287 = true := rfl
private def h289 : HereWit := (DF 0)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_1227 0 [F,F,T] h289 = true := rfl
private def t290 : ShortTree := PF
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [F,F,F,T] t290 = true := rfl
private def h292 : HereWit := (DF 0)
private theorem h292_ok : checkHereWit certSigmaS10Tbl st_1227 0 [T,F,F,T] h292 = true := rfl
private def t293 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [F,T,F,F,T] t293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2278 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [T,T,F,F,T] t294 = true := rfl
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [T,F,F,T] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [F,F,T] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t295 : ShortTree := (PR 0 0)
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [T,F,T] t295 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t295
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [F,T] t286 = true := checkShortTree_node_of h287_ok t288_ok t295_ok
private def t296 : ShortTree := (PR 0 0)
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [T,T] t296 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t296
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [T] t284 = true := checkShortTree_node_of h285_ok t286_ok t296_ok
private def t282 : ShortTree := SN none t283 t284
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1227 0 F [] t282 = true := checkShortTree_node_of rfl t283_ok t284_ok
private theorem st_1227_ok : ∃ st mv, certSigmaS10Tbl.get 1227 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1227) (mv := MF 0 F (LS (SW 2277 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t282) rfl (checkSigmaMove_freeze_of rfl rfl t282_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LS (SW 2279 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1228 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 0 T (LS (SW 2280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1229 sl18 = true := rfl

private def st_1230 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 0)
private def t297 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2282 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_1230 0 T [] t297 = true := rfl
private theorem st_1230_ok : ∃ st mv, certSigmaS10Tbl.get 1230 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1230) (mv := MF 0 T (LS (SW 2281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t297) rfl (checkSigmaMove_freeze_of rfl rfl t297_ok)

private def st_1231 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T]] [] [T])] 0)
private def h300 : HereWit := (DF 0)
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_1231 0 [F] h300 = true := rfl
private def h302 : HereWit := (DF 0)
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_1231 0 [F,F] h302 = true := rfl
private def t303 : ShortTree := PF
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [F,F,F] t303 = true := rfl
private def h305 : HereWit := (DF 0)
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_1231 0 [F,F,T] h305 = true := rfl
private def t306 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 2284 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF) PF))) PF) PF)))
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [F,F,T,F] t306 = true := rfl
private def t307 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2285 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2286 2 1 0 0 [5,1,7,6,2,0,4,3])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [F,F,T,T] t307 = true := rfl
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [F,F,T] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [F,F] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t308 : ShortTree := (PL 0 0)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [F,T] t308 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t308
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [F] t299 = true := checkShortTree_node_of h300_ok t301_ok t308_ok
private def t309 : ShortTree := (PL 0 0)
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [T] t309 = true := rfl
private def t298 : ShortTree := SN none t299 t309
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1231 0 T [] t298 = true := checkShortTree_node_of rfl t299_ok t309_ok
private theorem st_1231_ok : ∃ st mv, certSigmaS10Tbl.get 1231 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1231) (mv := MF 0 T (LS (SW 2283 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t298) rfl (checkSigmaMove_freeze_of rfl rfl t298_ok)

private def st_1232 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def t311 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2288 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF) PF)))
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [F] t311 = true := rfl
private def h313 : HereWit := (DF 0)
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_1232 0 [T] h313 = true := rfl
private def h315 : HereWit := (DF 0)
private theorem h315_ok : checkHereWit certSigmaS10Tbl st_1232 0 [T,F] h315 = true := rfl
private def h317 : HereWit := (HS (SW 2289 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_1232 0 [T,F,F] h317 = true := rfl
private def t318 : ShortTree := PF
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [T,F,F,F] t318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2290 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [T,F,F,T] t319 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [T,F,F] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t320 : ShortTree := (PL 0 0)
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [T,F,T] t320 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t320
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [T,F] t314 = true := checkShortTree_node_of h315_ok t316_ok t320_ok
private def t321 : ShortTree := (PL 0 0)
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [T,T] t321 = true := rfl
private def t312 : ShortTree := SN (some h313) t314 t321
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [T] t312 = true := checkShortTree_node_of h313_ok t314_ok t321_ok
private def t310 : ShortTree := SN none t311 t312
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_1232 0 T [] t310 = true := checkShortTree_node_of rfl t311_ok t312_ok
private theorem st_1232_ok : ∃ st mv, certSigmaS10Tbl.get 1232 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1232) (mv := MF 0 T (LS (SW 2287 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t310) rfl (checkSigmaMove_freeze_of rfl rfl t310_ok)

private def st_1233 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 0)
private def h324 : HereWit := (DF 0)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_1233 0 [F] h324 = true := rfl
private def h326 : HereWit := (HS (SW 2265 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h326_ok : checkHereWit certSigmaS10Tbl st_1233 0 [F,F] h326 = true := rfl
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [F,F,F] t327 = true := rfl
private def h329 : HereWit := (DF 0)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_1233 0 [F,F,T] h329 = true := rfl
private def t330 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2276 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0))
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [F,F,T,F] t330 = true := rfl
private def t331 : ShortTree := (PL 0 0)
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [F,F,T,T] t331 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [F,F,T] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t325 : ShortTree := SN (some h326) t327 t328
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [F,F] t325 = true := checkShortTree_node_of h326_ok t327_ok t328_ok
private def t332 : ShortTree := (PL 0 0)
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [F,T] t332 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t332
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [F] t323 = true := checkShortTree_node_of h324_ok t325_ok t332_ok
private def t333 : ShortTree := (PL 0 0)
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [T] t333 = true := rfl
private def t322 : ShortTree := SN none t323 t333
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1233 0 T [] t322 = true := checkShortTree_node_of rfl t323_ok t333_ok
private theorem st_1233_ok : ∃ st mv, certSigmaS10Tbl.get 1233 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1233) (mv := MF 0 T (LS (SW 2291 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t322) rfl (checkSigmaMove_freeze_of rfl rfl t322_ok)

private def st_1234 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T])] 0)
private def t334 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2293 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1234 0 T [] t334 = true := rfl
private theorem st_1234_ok : ∃ st mv, certSigmaS10Tbl.get 1234 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1234) (mv := MF 0 T (LS (SW 2292 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t334) rfl (checkSigmaMove_freeze_of rfl rfl t334_ok)

private def st_1235 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T])] 0)
private def t335 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2295 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1235 0 T [] t335 = true := rfl
private theorem st_1235_ok : ∃ st mv, certSigmaS10Tbl.get 1235 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1235) (mv := MF 0 T (LS (SW 2294 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t335) rfl (checkSigmaMove_freeze_of rfl rfl t335_ok)

private def st_1236 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 0)
private def h338 : HereWit := (DF 0)
private theorem h338_ok : checkHereWit certSigmaS10Tbl st_1236 0 [F] h338 = true := rfl
private def h340 : HereWit := (DF 0)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_1236 0 [F,F] h340 = true := rfl
private def t341 : ShortTree := PF
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [F,F,F] t341 = true := rfl
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_1236 0 [F,F,T] h343 = true := rfl
private def t344 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2284 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [F,F,T,F] t344 = true := rfl
private def t345 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2297 2 1 0 0 [5,1,7,6,2,0,4,3])))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [F,F,T,T] t345 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [F,F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [F,F] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t346 : ShortTree := (PL 0 0)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [F,T] t346 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t346
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [F] t337 = true := checkShortTree_node_of h338_ok t339_ok t346_ok
private def t347 : ShortTree := (PL 0 0)
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [T] t347 = true := rfl
private def t336 : ShortTree := SN none t337 t347
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_1236 0 T [] t336 = true := checkShortTree_node_of rfl t337_ok t347_ok
private theorem st_1236_ok : ∃ st mv, certSigmaS10Tbl.get 1236 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1236) (mv := MF 0 T (LS (SW 2296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t336) rfl (checkSigmaMove_freeze_of rfl rfl t336_ok)

private def st_1237 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [T])] 0)
private def h350 : HereWit := (DF 0)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_1237 0 [F] h350 = true := rfl
private def h352 : HereWit := (DF 0)
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_1237 0 [F,F] h352 = true := rfl
private def t353 : ShortTree := PF
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [F,F,F] t353 = true := rfl
private def h355 : HereWit := (DF 0)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_1237 0 [F,F,T] h355 = true := rfl
private def t356 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2285 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2295 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [F,F,T,F] t356 = true := rfl
private def t357 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [F,F,T,T] t357 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [F,F,T] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [F,F] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t358 : ShortTree := (PL 0 0)
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [F,T] t358 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t358
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [F] t349 = true := checkShortTree_node_of h350_ok t351_ok t358_ok
private def t359 : ShortTree := (PL 0 0)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [T] t359 = true := rfl
private def t348 : ShortTree := SN none t349 t359
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_1237 0 T [] t348 = true := checkShortTree_node_of rfl t349_ok t359_ok
private theorem st_1237_ok : ∃ st mv, certSigmaS10Tbl.get 1237 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1237) (mv := MF 0 T (LS (SW 2298 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t348) rfl (checkSigmaMove_freeze_of rfl rfl t348_ok)

private def st_1238 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 0)
private def h362 : HereWit := (DF 0)
private theorem h362_ok : checkHereWit certSigmaS10Tbl st_1238 0 [F] h362 = true := rfl
private def t363 : ShortTree := (PL 0 0)
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [F,F] t363 = true := rfl
private def h365 : HereWit := (HS (SW 2300 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_1238 0 [F,T] h365 = true := rfl
private def t366 : ShortTree := (PL 0 0)
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [F,T,F] t366 = true := rfl
private def h368 : HereWit := (DF 0)
private theorem h368_ok : checkHereWit certSigmaS10Tbl st_1238 0 [F,T,T] h368 = true := rfl
private def t369 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2301 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF)
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [F,T,T,F] t369 = true := rfl
private def t370 : ShortTree := PF
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [F,T,T,T] t370 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t370
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [F,T,T] t367 = true := checkShortTree_node_of h368_ok t369_ok t370_ok
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [F,T] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t361 : ShortTree := SN (some h362) t363 t364
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [F] t361 = true := checkShortTree_node_of h362_ok t363_ok t364_ok
private def t371 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [T] t371 = true := rfl
private def t360 : ShortTree := SN none t361 t371
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1238 0 T [] t360 = true := checkShortTree_node_of rfl t361_ok t371_ok
private theorem st_1238_ok : ∃ st mv, certSigmaS10Tbl.get 1238 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1238) (mv := MF 0 T (LS (SW 2299 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t360) rfl (checkSigmaMove_freeze_of rfl rfl t360_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LS (SW 2302 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1239 sl19 = true := rfl

private def st_1240 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t373 : ShortTree := (PL 0 0)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [F] t373 = true := rfl
private def h375 : HereWit := (DF 0)
private theorem h375_ok : checkHereWit certSigmaS10Tbl st_1240 0 [T] h375 = true := rfl
private def h377 : HereWit := (DF 0)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_1240 0 [T,F] h377 = true := rfl
private def h379 : HereWit := (DF 0)
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_1240 0 [T,F,F] h379 = true := rfl
private def t380 : ShortTree := PF
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,F,F,F] t380 = true := rfl
private def h382 : HereWit := (DF 0)
private theorem h382_ok : checkHereWit certSigmaS10Tbl st_1240 0 [T,F,F,T] h382 = true := rfl
private def t383 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2304 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,F,F,T,F] t383 = true := rfl
private def t384 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,F,F,T,T] t384 = true := rfl
private def t381 : ShortTree := SN (some h382) t383 t384
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,F,F,T] t381 = true := checkShortTree_node_of h382_ok t383_ok t384_ok
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,F,F] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t385 : ShortTree := (PL 0 0)
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,F,T] t385 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t385
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,F] t376 = true := checkShortTree_node_of h377_ok t378_ok t385_ok
private def t386 : ShortTree := (PL 0 0)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T,T] t386 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t386
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [T] t374 = true := checkShortTree_node_of h375_ok t376_ok t386_ok
private def t372 : ShortTree := SN none t373 t374
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_1240 0 T [] t372 = true := checkShortTree_node_of rfl t373_ok t374_ok
private theorem st_1240_ok : ∃ st mv, certSigmaS10Tbl.get 1240 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1240) (mv := MF 0 T (LS (SW 2303 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t372) rfl (checkSigmaMove_freeze_of rfl rfl t372_ok)

private def st_1241 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 0)
private def h389 : HereWit := (DF 0)
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_1241 0 [F] h389 = true := rfl
private def h391 : HereWit := (DF 0)
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_1241 0 [F,F] h391 = true := rfl
private def t392 : ShortTree := PF
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [F,F,F] t392 = true := rfl
private def h394 : HereWit := (DF 0)
private theorem h394_ok : checkHereWit certSigmaS10Tbl st_1241 0 [F,F,T] h394 = true := rfl
private def t395 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2286 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 2297 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF) PF))) PF) PF)))
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [F,F,T,F] t395 = true := rfl
private def t396 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [F,F,T,T] t396 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [F,F,T] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t390 : ShortTree := SN (some h391) t392 t393
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [F,F] t390 = true := checkShortTree_node_of h391_ok t392_ok t393_ok
private def t397 : ShortTree := (PL 0 0)
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [F,T] t397 = true := rfl
private def t388 : ShortTree := SN (some h389) t390 t397
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [F] t388 = true := checkShortTree_node_of h389_ok t390_ok t397_ok
private def t398 : ShortTree := (PL 0 0)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [T] t398 = true := rfl
private def t387 : ShortTree := SN none t388 t398
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_1241 0 T [] t387 = true := checkShortTree_node_of rfl t388_ok t398_ok
private theorem st_1241_ok : ∃ st mv, certSigmaS10Tbl.get 1241 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1241) (mv := MF 0 T (LS (SW 2305 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t387) rfl (checkSigmaMove_freeze_of rfl rfl t387_ok)

private def st_1242 : SState := (SS [(SF [0] [] [F,T,T] [T,F,T,T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T] [T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T] [T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T])] 0)
private def h401 : HereWit := (DF 0)
private theorem h401_ok : checkHereWit certSigmaS10Tbl st_1242 0 [F] h401 = true := rfl
private def h403 : HereWit := (HS (SW 2263 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_1242 0 [F,F] h403 = true := rfl
private def t404 : ShortTree := PF
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [F,F,F] t404 = true := rfl
private def h406 : HereWit := (DF 0)
private theorem h406_ok : checkHereWit certSigmaS10Tbl st_1242 0 [F,F,T] h406 = true := rfl
private def t407 : ShortTree := (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [F,F,T,F] t407 = true := rfl
private def t408 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2300 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [F,F,T,T] t408 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t408
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [F,F,T] t405 = true := checkShortTree_node_of h406_ok t407_ok t408_ok
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [F,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t409 : ShortTree := (PL 0 0)
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [F,T] t409 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t409
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [F] t400 = true := checkShortTree_node_of h401_ok t402_ok t409_ok
private def t410 : ShortTree := (PL 0 0)
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [T] t410 = true := rfl
private def t399 : ShortTree := SN none t400 t410
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_1242 0 T [] t399 = true := checkShortTree_node_of rfl t400_ok t410_ok
private theorem st_1242_ok : ∃ st mv, certSigmaS10Tbl.get 1242 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1242) (mv := MF 0 T (LS (SW 2306 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t399) rfl (checkSigmaMove_freeze_of rfl rfl t399_ok)

private def st_1243 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 0)
private def h413 : HereWit := (DF 0)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_1243 0 [F] h413 = true := rfl
private def h415 : HereWit := (DF 1)
private theorem h415_ok : checkHereWit certSigmaS10Tbl st_1243 0 [F,F] h415 = true := rfl
private def t416 : ShortTree := PF
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [F,F,F] t416 = true := rfl
private def h418 : HereWit := (DF 0)
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_1243 0 [T,F,F] h418 = true := rfl
private def t419 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2308 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 2309 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF))) PF) PF))) PF)
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [F,T,F,F] t419 = true := rfl
private def t420 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2310 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [T,T,F,F] t420 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t420
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [T,F,F] t417 = true := checkShortTree_node_of h418_ok t419_ok t420_ok
private def t414 : ShortTree := SN (some h415) t416 t417
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [F,F] t414 = true := checkShortTree_node_of h415_ok t416_ok t417_ok
private def t421 : ShortTree := (PR 0 0)
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [T,F] t421 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t421
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [F] t412 = true := checkShortTree_node_of h413_ok t414_ok t421_ok
private def t422 : ShortTree := (PR 0 0)
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [T] t422 = true := rfl
private def t411 : ShortTree := SN none t412 t422
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_1243 0 F [] t411 = true := checkShortTree_node_of rfl t412_ok t422_ok
private theorem st_1243_ok : ∃ st mv, certSigmaS10Tbl.get 1243 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1243) (mv := MF 0 F (LS (SW 2307 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t411) rfl (checkSigmaMove_freeze_of rfl rfl t411_ok)

private def st_1244 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T]] [] [T])] 0)
private def h425 : HereWit := (DF 0)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_1244 0 [F] h425 = true := rfl
private def h427 : HereWit := (DF 0)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_1244 0 [F,F] h427 = true := rfl
private def t428 : ShortTree := PF
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,F,F] t428 = true := rfl
private def h430 : HereWit := (DF 0)
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_1244 0 [F,F,T] h430 = true := rfl
private def h432 : HereWit := (DF 0)
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_1244 0 [F,F,T,F] h432 = true := rfl
private def t433 : ShortTree := (SN (some (HS (SW 2270 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2278 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,F,T,F,F] t433 = true := rfl
private def t434 : ShortTree := (PL 0 0)
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,F,T,F,T] t434 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t434
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,F,T,F] t431 = true := checkShortTree_node_of h432_ok t433_ok t434_ok
private def t435 : ShortTree := (PL 0 0)
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,F,T,T] t435 = true := rfl
private def t429 : ShortTree := SN (some h430) t431 t435
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,F,T] t429 = true := checkShortTree_node_of h430_ok t431_ok t435_ok
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,F] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t436 : ShortTree := (PL 0 0)
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F,T] t436 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t436
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [F] t424 = true := checkShortTree_node_of h425_ok t426_ok t436_ok
private def t437 : ShortTree := (PL 0 0)
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [T] t437 = true := rfl
private def t423 : ShortTree := SN none t424 t437
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_1244 0 T [] t423 = true := checkShortTree_node_of rfl t424_ok t437_ok
private theorem st_1244_ok : ∃ st mv, certSigmaS10Tbl.get 1244 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1244) (mv := MF 0 T (LS (SW 2311 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t423) rfl (checkSigmaMove_freeze_of rfl rfl t423_ok)

private def st_1245 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [] [T])] 0)
private def t438 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2313 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_1245 0 T [] t438 = true := rfl
private theorem st_1245_ok : ∃ st mv, certSigmaS10Tbl.get 1245 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1245) (mv := MF 0 T (LS (SW 2312 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t438) rfl (checkSigmaMove_freeze_of rfl rfl t438_ok)

private def st_1246 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [] [T])] 0)
private def t439 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2301 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1246 0 T [] t439 = true := rfl
private theorem st_1246_ok : ∃ st mv, certSigmaS10Tbl.get 1246 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1246) (mv := MF 0 T (LS (SW 2314 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t439) rfl (checkSigmaMove_freeze_of rfl rfl t439_ok)

private def st_1247 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def t440 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2316 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0))
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_1247 0 F [] t440 = true := rfl
private theorem st_1247_ok : ∃ st mv, certSigmaS10Tbl.get 1247 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1247) (mv := MF 0 F (LS (SW 2315 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t440) rfl (checkSigmaMove_freeze_of rfl rfl t440_ok)

private def st_1248 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 0)
private def t442 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2271 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 2282 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1248 0 F [F] t442 = true := rfl
private def t443 : ShortTree := (PR 0 0)
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_1248 0 F [T] t443 = true := rfl
private def t441 : ShortTree := SN none t442 t443
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_1248 0 F [] t441 = true := checkShortTree_node_of rfl t442_ok t443_ok
private theorem st_1248_ok : ∃ st mv, certSigmaS10Tbl.get 1248 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1248) (mv := MF 0 F (LS (SW 2317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_1249 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 0)
private def h446 : HereWit := (DF 0)
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_1249 0 [F] h446 = true := rfl
private def h448 : HereWit := (HS (SW 2262 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_1249 0 [F,F] h448 = true := rfl
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [F,F,F] t449 = true := rfl
private def h451 : HereWit := (DF 0)
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_1249 0 [T,F,F] h451 = true := rfl
private def t452 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [F,T,F,F] t452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2288 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [T,T,F,F] t453 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [T,F,F] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t447 : ShortTree := SN (some h448) t449 t450
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [F,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t450_ok
private def t454 : ShortTree := (PR 0 0)
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [T,F] t454 = true := rfl
private def t445 : ShortTree := SN (some h446) t447 t454
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [F] t445 = true := checkShortTree_node_of h446_ok t447_ok t454_ok
private def t455 : ShortTree := (PR 0 0)
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [T] t455 = true := rfl
private def t444 : ShortTree := SN none t445 t455
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_1249 0 F [] t444 = true := checkShortTree_node_of rfl t445_ok t455_ok
private theorem st_1249_ok : ∃ st mv, certSigmaS10Tbl.get 1249 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1249) (mv := MF 0 F (LS (SW 2318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t444) rfl (checkSigmaMove_freeze_of rfl rfl t444_ok)

private def st_1250 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 0)
private def h458 : HereWit := (DF 0)
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_1250 0 [F] h458 = true := rfl
private def h460 : HereWit := (DF 0)
private theorem h460_ok : checkHereWit certSigmaS10Tbl st_1250 0 [F,F] h460 = true := rfl
private def t461 : ShortTree := PF
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [F,F,F] t461 = true := rfl
private def h463 : HereWit := (DF 0)
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_1250 0 [T,F,F] h463 = true := rfl
private def t464 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [F,T,F,F] t464 = true := rfl
private def t465 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2309 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2320 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [T,T,F,F] t465 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t465
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [T,F,F] t462 = true := checkShortTree_node_of h463_ok t464_ok t465_ok
private def t459 : ShortTree := SN (some h460) t461 t462
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [F,F] t459 = true := checkShortTree_node_of h460_ok t461_ok t462_ok
private def t466 : ShortTree := (PR 0 0)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [T,F] t466 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t466
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [F] t457 = true := checkShortTree_node_of h458_ok t459_ok t466_ok
private def t467 : ShortTree := (PR 0 0)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [T] t467 = true := rfl
private def t456 : ShortTree := SN none t457 t467
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_1250 0 F [] t456 = true := checkShortTree_node_of rfl t457_ok t467_ok
private theorem st_1250_ok : ∃ st mv, certSigmaS10Tbl.get 1250 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1250) (mv := MF 0 F (LS (SW 2319 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t456) rfl (checkSigmaMove_freeze_of rfl rfl t456_ok)

private def st_1251 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T]] [] [T])] 0)
private def h470 : HereWit := (HS (SW 2258 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_1251 0 [F] h470 = true := rfl
private def h472 : HereWit := (HS (SW 2261 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h472_ok : checkHereWit certSigmaS10Tbl st_1251 0 [F,F] h472 = true := rfl
private def t473 : ShortTree := PF
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [F,F,F] t473 = true := rfl
private def h475 : HereWit := (DF 0)
private theorem h475_ok : checkHereWit certSigmaS10Tbl st_1251 0 [T,F,F] h475 = true := rfl
private def t476 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [F,T,F,F] t476 = true := rfl
private def t477 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2289 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [T,T,F,F] t477 = true := rfl
private def t474 : ShortTree := SN (some h475) t476 t477
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [T,F,F] t474 = true := checkShortTree_node_of h475_ok t476_ok t477_ok
private def t471 : ShortTree := SN (some h472) t473 t474
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [F,F] t471 = true := checkShortTree_node_of h472_ok t473_ok t474_ok
private def h479 : HereWit := (DF 0)
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_1251 0 [T,F] h479 = true := rfl
private def h481 : HereWit := (DF 0)
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_1251 0 [F,T,F] h481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF)))
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [F,F,T,F] t482 = true := rfl
private def t483 : ShortTree := PF
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [T,F,T,F] t483 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [F,T,F] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t484 : ShortTree := (PR 0 0)
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [T,T,F] t484 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t484
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [T,F] t478 = true := checkShortTree_node_of h479_ok t480_ok t484_ok
private def t469 : ShortTree := SN (some h470) t471 t478
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [F] t469 = true := checkShortTree_node_of h470_ok t471_ok t478_ok
private def t485 : ShortTree := (PR 0 0)
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [T] t485 = true := rfl
private def t468 : ShortTree := SN none t469 t485
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_1251 0 F [] t468 = true := checkShortTree_node_of rfl t469_ok t485_ok
private theorem st_1251_ok : ∃ st mv, certSigmaS10Tbl.get 1251 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1251) (mv := MF 0 F (LS (SW 2321 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t468) rfl (checkSigmaMove_freeze_of rfl rfl t468_ok)

private def st_1252 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T]] [] [T])] 0)
private def h488 : HereWit := (DF 0)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_1252 0 [F] h488 = true := rfl
private def h490 : HereWit := (DF 0)
private theorem h490_ok : checkHereWit certSigmaS10Tbl st_1252 0 [F,F] h490 = true := rfl
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1252 0 T [F,F,F] t491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_1252 0 T [F,F,T] t492 = true := rfl
private def t489 : ShortTree := SN (some h490) t491 t492
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_1252 0 T [F,F] t489 = true := checkShortTree_node_of h490_ok t491_ok t492_ok
private def t493 : ShortTree := (PL 0 0)
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_1252 0 T [F,T] t493 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t493
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_1252 0 T [F] t487 = true := checkShortTree_node_of h488_ok t489_ok t493_ok
private def t494 : ShortTree := (PL 0 0)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_1252 0 T [T] t494 = true := rfl
private def t486 : ShortTree := SN none t487 t494
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_1252 0 T [] t486 = true := checkShortTree_node_of rfl t487_ok t494_ok
private theorem st_1252_ok : ∃ st mv, certSigmaS10Tbl.get 1252 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1252) (mv := MF 0 T (LS (SW 2322 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t486) rfl (checkSigmaMove_freeze_of rfl rfl t486_ok)

private def st_1253 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t495 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 2324 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_1253 0 T [] t495 = true := rfl
private theorem st_1253_ok : ∃ st mv, certSigmaS10Tbl.get 1253 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1253) (mv := MF 0 T (LS (SW 2323 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t495) rfl (checkSigmaMove_freeze_of rfl rfl t495_ok)

private def st_1254 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [T])] 0)
private def h498 : HereWit := (DF 0)
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_1254 0 [F] h498 = true := rfl
private def h500 : HereWit := (DF 0)
private theorem h500_ok : checkHereWit certSigmaS10Tbl st_1254 0 [F,F] h500 = true := rfl
private def t501 : ShortTree := PF
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [F,F,F] t501 = true := rfl
private def h503 : HereWit := (DF 0)
private theorem h503_ok : checkHereWit certSigmaS10Tbl st_1254 0 [T,F,F] h503 = true := rfl
private def t504 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [F,T,F,F] t504 = true := rfl
private def t505 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2308 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (HS (SW 2316 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [T,T,F,F] t505 = true := rfl
private def t502 : ShortTree := SN (some h503) t504 t505
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [T,F,F] t502 = true := checkShortTree_node_of h503_ok t504_ok t505_ok
private def t499 : ShortTree := SN (some h500) t501 t502
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [F,F] t499 = true := checkShortTree_node_of h500_ok t501_ok t502_ok
private def t506 : ShortTree := (PR 0 0)
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [T,F] t506 = true := rfl
private def t497 : ShortTree := SN (some h498) t499 t506
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [F] t497 = true := checkShortTree_node_of h498_ok t499_ok t506_ok
private def t507 : ShortTree := (PR 0 0)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [T] t507 = true := rfl
private def t496 : ShortTree := SN none t497 t507
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_1254 0 F [] t496 = true := checkShortTree_node_of rfl t497_ok t507_ok
private theorem st_1254_ok : ∃ st mv, certSigmaS10Tbl.get 1254 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1254) (mv := MF 0 F (LS (SW 2325 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t496) rfl (checkSigmaMove_freeze_of rfl rfl t496_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LS (SW 2326 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1255 sl20 = true := rfl

private def st_1256 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t509 : ShortTree := (PL 0 0)
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [F] t509 = true := rfl
private def h511 : HereWit := (DF 0)
private theorem h511_ok : checkHereWit certSigmaS10Tbl st_1256 0 [T] h511 = true := rfl
private def h513 : HereWit := (DF 0)
private theorem h513_ok : checkHereWit certSigmaS10Tbl st_1256 0 [T,F] h513 = true := rfl
private def h515 : HereWit := (DF 0)
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_1256 0 [T,F,F] h515 = true := rfl
private def t516 : ShortTree := PF
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,F,F,F] t516 = true := rfl
private def h518 : HereWit := (DF 0)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_1256 0 [T,F,F,T] h518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2328 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,F,F,T,F] t519 = true := rfl
private def t520 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,F,F,T,T] t520 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,F,F,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t514 : ShortTree := SN (some h515) t516 t517
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,F,F] t514 = true := checkShortTree_node_of h515_ok t516_ok t517_ok
private def t521 : ShortTree := (PL 0 0)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,F,T] t521 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t521
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,F] t512 = true := checkShortTree_node_of h513_ok t514_ok t521_ok
private def t522 : ShortTree := (PL 0 0)
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T,T] t522 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t522
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [T] t510 = true := checkShortTree_node_of h511_ok t512_ok t522_ok
private def t508 : ShortTree := SN none t509 t510
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_1256 0 T [] t508 = true := checkShortTree_node_of rfl t509_ok t510_ok
private theorem st_1256_ok : ∃ st mv, certSigmaS10Tbl.get 1256 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1256) (mv := MF 0 T (LS (SW 2327 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t508) rfl (checkSigmaMove_freeze_of rfl rfl t508_ok)

private def st_1257 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 0)
private def h525 : HereWit := (DF 0)
private theorem h525_ok : checkHereWit certSigmaS10Tbl st_1257 0 [F] h525 = true := rfl
private def h527 : HereWit := (DF 0)
private theorem h527_ok : checkHereWit certSigmaS10Tbl st_1257 0 [F,F] h527 = true := rfl
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [F,F,F] t528 = true := rfl
private def h530 : HereWit := (DF 0)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_1257 0 [F,F,T] h530 = true := rfl
private def t531 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2290 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [F,F,T,F] t531 = true := rfl
private def t532 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [F,F,T,T] t532 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [F,F,T] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [F,F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t533 : ShortTree := (PL 0 0)
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [F,T] t533 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t533
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [F] t524 = true := checkShortTree_node_of h525_ok t526_ok t533_ok
private def t534 : ShortTree := (PL 0 0)
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [T] t534 = true := rfl
private def t523 : ShortTree := SN none t524 t534
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_1257 0 T [] t523 = true := checkShortTree_node_of rfl t524_ok t534_ok
private theorem st_1257_ok : ∃ st mv, certSigmaS10Tbl.get 1257 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1257) (mv := MF 0 T (LS (SW 2329 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def st_1258 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def h537 : HereWit := (DF 0)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_1258 0 [F] h537 = true := rfl
private def h539 : HereWit := (DF 0)
private theorem h539_ok : checkHereWit certSigmaS10Tbl st_1258 0 [F,F] h539 = true := rfl
private def t540 : ShortTree := PF
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [F,F,F] t540 = true := rfl
private def h542 : HereWit := (DF 0)
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_1258 0 [T,F,F] h542 = true := rfl
private def t543 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (HS (SW 2320 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) PF) PF))) PF)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [F,T,F,F] t543 = true := rfl
private def t544 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2310 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [T,T,F,F] t544 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [T,F,F] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def t538 : ShortTree := SN (some h539) t540 t541
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [F,F] t538 = true := checkShortTree_node_of h539_ok t540_ok t541_ok
private def t545 : ShortTree := (PR 0 0)
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [T,F] t545 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t545
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [F] t536 = true := checkShortTree_node_of h537_ok t538_ok t545_ok
private def t546 : ShortTree := (PR 0 0)
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [T] t546 = true := rfl
private def t535 : ShortTree := SN none t536 t546
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_1258 0 F [] t535 = true := checkShortTree_node_of rfl t536_ok t546_ok
private theorem st_1258_ok : ∃ st mv, certSigmaS10Tbl.get 1258 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1258) (mv := MF 0 F (LS (SW 2330 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t535) rfl (checkSigmaMove_freeze_of rfl rfl t535_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LS (SW 2331 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 1259 sl21 = true := rfl

private def st_1260 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T]] [] [T])] 0)
private def t547 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2304 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_1260 0 F [] t547 = true := rfl
private theorem st_1260_ok : ∃ st mv, certSigmaS10Tbl.get 1260 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1260) (mv := MF 0 F (LS (SW 2332 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t547) rfl (checkSigmaMove_freeze_of rfl rfl t547_ok)

private def st_1261 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def t548 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2328 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_1261 0 F [] t548 = true := rfl
private theorem st_1261_ok : ∃ st mv, certSigmaS10Tbl.get 1261 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1261) (mv := MF 0 F (LS (SW 2333 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t548) rfl (checkSigmaMove_freeze_of rfl rfl t548_ok)

private def st_1262 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 0)
private def t549 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2274 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_1262 0 F [] t549 = true := rfl
private theorem st_1262_ok : ∃ st mv, certSigmaS10Tbl.get 1262 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1262) (mv := MF 0 F (LS (SW 2334 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t549) rfl (checkSigmaMove_freeze_of rfl rfl t549_ok)

private def st_1263 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [] [T])] 0)
private def h552 : HereWit := (DF 0)
private theorem h552_ok : checkHereWit certSigmaS10Tbl st_1263 0 [F] h552 = true := rfl
private def t553 : ShortTree := (PR 0 0)
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [F,F] t553 = true := rfl
private def h555 : HereWit := (DF 0)
private theorem h555_ok : checkHereWit certSigmaS10Tbl st_1263 0 [T,F] h555 = true := rfl
private def h557 : HereWit := (DF 0)
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_1263 0 [F,T,F] h557 = true := rfl
private def h559 : HereWit := (HS (SW 2268 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h559_ok : checkHereWit certSigmaS10Tbl st_1263 0 [F,F,T,F] h559 = true := rfl
private def t560 : ShortTree := PF
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [F,F,F,T,F] t560 = true := rfl
private def t561 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2293 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [T,F,F,T,F] t561 = true := rfl
private def t558 : ShortTree := SN (some h559) t560 t561
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [F,F,T,F] t558 = true := checkShortTree_node_of h559_ok t560_ok t561_ok
private def t562 : ShortTree := PF
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [T,F,T,F] t562 = true := rfl
private def t556 : ShortTree := SN (some h557) t558 t562
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [F,T,F] t556 = true := checkShortTree_node_of h557_ok t558_ok t562_ok
private def t563 : ShortTree := (PR 0 0)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [T,T,F] t563 = true := rfl
private def t554 : ShortTree := SN (some h555) t556 t563
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [T,F] t554 = true := checkShortTree_node_of h555_ok t556_ok t563_ok
private def t551 : ShortTree := SN (some h552) t553 t554
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [F] t551 = true := checkShortTree_node_of h552_ok t553_ok t554_ok
private def t564 : ShortTree := (PR 0 0)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [T] t564 = true := rfl
private def t550 : ShortTree := SN none t551 t564
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1263 0 F [] t550 = true := checkShortTree_node_of rfl t551_ok t564_ok
private theorem st_1263_ok : ∃ st mv, certSigmaS10Tbl.get 1263 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1263) (mv := MF 0 F (LS (SW 2335 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t550) rfl (checkSigmaMove_freeze_of rfl rfl t550_ok)

private def st_1264 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 0)
private def h567 : HereWit := (HS (SW 2259 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h567_ok : checkHereWit certSigmaS10Tbl st_1264 0 [F] h567 = true := rfl
private def t568 : ShortTree := (PR 0 0)
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [F,F] t568 = true := rfl
private def h570 : HereWit := (DF 0)
private theorem h570_ok : checkHereWit certSigmaS10Tbl st_1264 0 [T,F] h570 = true := rfl
private def h572 : HereWit := (DF 0)
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_1264 0 [F,T,F] h572 = true := rfl
private def h574 : HereWit := (DF 0)
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_1264 0 [F,F,T,F] h574 = true := rfl
private def t575 : ShortTree := PF
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [F,F,F,T,F] t575 = true := rfl
private def t576 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 2313 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [T,F,F,T,F] t576 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t576
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [F,F,T,F] t573 = true := checkShortTree_node_of h574_ok t575_ok t576_ok
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [T,F,T,F] t577 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t577
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [F,T,F] t571 = true := checkShortTree_node_of h572_ok t573_ok t577_ok
private def t578 : ShortTree := (PR 0 0)
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [T,T,F] t578 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t578
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [T,F] t569 = true := checkShortTree_node_of h570_ok t571_ok t578_ok
private def t566 : ShortTree := SN (some h567) t568 t569
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [F] t566 = true := checkShortTree_node_of h567_ok t568_ok t569_ok
private def t579 : ShortTree := (PR 0 0)
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [T] t579 = true := rfl
private def t565 : ShortTree := SN none t566 t579
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_1264 0 F [] t565 = true := checkShortTree_node_of rfl t566_ok t579_ok
private theorem st_1264_ok : ∃ st mv, certSigmaS10Tbl.get 1264 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1264) (mv := MF 0 F (LS (SW 2336 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t565) rfl (checkSigmaMove_freeze_of rfl rfl t565_ok)

private def sl22 : List SigmaMove := [
  (MF 0 T (LS (SW 2337 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 1265 sl22 = true := rfl

private def st_1266 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t580 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2324 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_1266 0 F [] t580 = true := rfl
private theorem st_1266_ok : ∃ st mv, certSigmaS10Tbl.get 1266 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1266) (mv := MF 0 F (LS (SW 2338 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t580) rfl (checkSigmaMove_freeze_of rfl rfl t580_ok)

private def st_1267 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,T] [T,T]),(SF [1,1] [[T,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,T]] [T] [T])] 1)
private def lst_1267 : SState := ⟨st_1267.frags, setBit4 st_1267.lmask 1⟩
private def d581_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1267 A0 0 T 1 d581_tl = true := rfl
private def d582 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])
private theorem d582_ok : checkDesubTree certSigmaS10Tbl lst_1267 (A0.setS 0 0) d582 = true := rfl
private def d581_l0 : List DesubTree := d582 :: d581_tl
private theorem d581_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1267 A0 0 T 0 d581_l0 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d581 : DesubTree := BS 0 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS10Tbl lst_1267 A0 d581 = true := checkDesubTree_branchS_of rfl d581_l0_ok
private def h585 : HereWit := (DF 4)
private theorem h585_ok : checkHereWit certSigmaS10Tbl st_1267 1 [F] h585 = true := rfl
private def h587 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h587_ok : checkHereWit certSigmaS10Tbl st_1267 1 [F,F] h587 = true := rfl
private def t588 : ShortTree := PF
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,F] t588 = true := rfl
private def h590 : HereWit := (DF 4)
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_1267 1 [F,F,T] h590 = true := rfl
private def h592 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_1267 1 [F,F,T,F] h592 = true := rfl
private def h594 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_1267 1 [F,F,T,F,F] h594 = true := rfl
private def t595 : ShortTree := PF
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,T,F,F,F] t595 = true := rfl
private def t596 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,T,F,F,T] t596 = true := rfl
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,T,F,F] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t597 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,T,F,T] t597 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t597
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,T,F] t591 = true := checkShortTree_node_of h592_ok t593_ok t597_ok
private def t598 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,T,T] t598 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t598
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F,T] t589 = true := checkShortTree_node_of h590_ok t591_ok t598_ok
private def t586 : ShortTree := SN (some h587) t588 t589
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,F] t586 = true := checkShortTree_node_of h587_ok t588_ok t589_ok
private def t599 : ShortTree := (PL 4 0)
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F,T] t599 = true := rfl
private def t584 : ShortTree := SN (some h585) t586 t599
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [F] t584 = true := checkShortTree_node_of h585_ok t586_ok t599_ok
private def t600 : ShortTree := (PL 4 0)
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [T] t600 = true := rfl
private def t583 : ShortTree := SN none t584 t600
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_1267 1 T [] t583 = true := checkShortTree_node_of rfl t584_ok t600_ok
private theorem st_1267_ok : ∃ st mv, certSigmaS10Tbl.get 1267 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1267) (mv := MF 1 T (LD d581) t583) rfl (checkSigmaMove_freeze_of rfl d581_ok t583_ok)

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 1268 sl23 = true := rfl

private def st_1271 : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1,1] [[F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def lst_1271 : SState := ⟨st_1271.frags, setBit4 st_1271.lmask 1⟩
private def d601_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d601_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 7 d601_tl = true := rfl
private def d602 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d602_ok : checkDesubTree certSigmaS10Tbl lst_1271 (A0.setP 0 6) d602 = true := rfl
private def d601_l6 : List DesubTree := d602 :: d601_tl
private theorem d601_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 6 d601_l6 = true := checkDesubChildren_cons_of d602_ok d601_tl_ok
private def d603 : DesubTree := (DR 0)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl lst_1271 (A0.setP 0 5) d603 = true := rfl
private def d601_l5 : List DesubTree := d603 :: d601_l6
private theorem d601_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 5 d601_l5 = true := checkDesubChildren_cons_of d603_ok d601_l6_ok
private def d604 : DesubTree := (DR 0)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl lst_1271 (A0.setP 0 4) d604 = true := rfl
private def d601_l4 : List DesubTree := d604 :: d601_l5
private theorem d601_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 4 d601_l4 = true := checkDesubChildren_cons_of d604_ok d601_l5_ok
private def d605 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)])
private theorem d605_ok : checkDesubTree certSigmaS10Tbl lst_1271 (A0.setP 0 3) d605 = true := rfl
private def d601_l3 : List DesubTree := d605 :: d601_l4
private theorem d601_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 3 d601_l3 = true := checkDesubChildren_cons_of d605_ok d601_l4_ok
private def d606 : DesubTree := (DR 0)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl lst_1271 (A0.setP 0 2) d606 = true := rfl
private def d601_l2 : List DesubTree := d606 :: d601_l3
private theorem d601_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 2 d601_l2 = true := checkDesubChildren_cons_of d606_ok d601_l3_ok
private def d607 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d607_ok : checkDesubTree certSigmaS10Tbl lst_1271 (A0.setP 0 1) d607 = true := rfl
private def d601_l1 : List DesubTree := d607 :: d601_l2
private theorem d601_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 1 d601_l1 = true := checkDesubChildren_cons_of d607_ok d601_l2_ok
private def d608_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1271 (A0.setP 0 0) 0 T 4 d608_tl = true := rfl
private def d609 : DesubTree := (BP 1 [(DG 2 1),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d609_ok : checkDesubTree certSigmaS10Tbl lst_1271 ((A0.setP 0 0).setS 0 3) d609 = true := rfl
private def d608_l3 : List DesubTree := d609 :: d608_tl
private theorem d608_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1271 (A0.setP 0 0) 0 T 3 d608_l3 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d610 : DesubTree := (DG 1 0)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl lst_1271 ((A0.setP 0 0).setS 0 2) d610 = true := rfl
private def d608_l2 : List DesubTree := d610 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1271 (A0.setP 0 0) 0 T 2 d608_l2 = true := checkDesubChildren_cons_of d610_ok d608_l3_ok
private def d611 : DesubTree := (DL 0)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl lst_1271 ((A0.setP 0 0).setS 0 1) d611 = true := rfl
private def d608_l1 : List DesubTree := d611 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1271 (A0.setP 0 0) 0 T 1 d608_l1 = true := checkDesubChildren_cons_of d611_ok d608_l2_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl lst_1271 ((A0.setP 0 0).setS 0 0) d612 = true := rfl
private def d608_l0 : List DesubTree := d612 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1271 (A0.setP 0 0) 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d612_ok d608_l1_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS10Tbl lst_1271 (A0.setP 0 0) d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private def d601_l0 : List DesubTree := d608 :: d601_l1
private theorem d601_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1271 A0 0 F 0 d601_l0 = true := checkDesubChildren_cons_of d608_ok d601_l1_ok
private def d601 : DesubTree := BP 0 d601_l0
private theorem d601_ok : checkDesubTree certSigmaS10Tbl lst_1271 A0 d601 = true := checkDesubTree_branchP_of rfl d601_l0_ok
private def h615 : HereWit := (DF 4)
private theorem h615_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F] h615 = true := rfl
private def t616 : ShortTree := (PR 4 0)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F] t616 = true := rfl
private def h618_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F] [T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d619_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d619_tl_ok : checkDesubChildren certSigmaS10Tbl h618_st A0 0 F 2 d619_tl = true := rfl
private def d620 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d620_ok : checkDesubTree certSigmaS10Tbl h618_st (A0.setP 0 1) d620 = true := rfl
private def d619_l1 : List DesubTree := d620 :: d619_tl
private theorem d619_l1_ok : checkDesubChildren certSigmaS10Tbl h618_st A0 0 F 1 d619_l1 = true := checkDesubChildren_cons_of d620_ok d619_tl_ok
private def d621 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d621_ok : checkDesubTree certSigmaS10Tbl h618_st (A0.setP 0 0) d621 = true := rfl
private def d619_l0 : List DesubTree := d621 :: d619_l1
private theorem d619_l0_ok : checkDesubChildren certSigmaS10Tbl h618_st A0 0 F 0 d619_l0 = true := checkDesubChildren_cons_of d621_ok d619_l1_ok
private def d619 : DesubTree := BP 0 d619_l0
private theorem d619_ok : checkDesubTree certSigmaS10Tbl h618_st A0 d619 = true := checkDesubTree_branchP_of rfl d619_l0_ok
private def h618 : HereWit := HD d619
private theorem h618_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F] h618 = true := checkHereWit_deadDesub_of (st' := h618_st) rfl d619_ok
private def h623 : HereWit := (DF 5)
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,F] h623 = true := rfl
private def h625 : HereWit := (DF 4)
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,F] h625 = true := rfl
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,F] t626 = true := rfl
private def h628 : HereWit := (DF 4)
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T,F] h628 = true := rfl
private def t629 : ShortTree := (PR 4 0)
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,F,T,F] t629 = true := rfl
private def h631_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d632_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d632_tl_ok : checkDesubChildren certSigmaS10Tbl h631_st A0 0 F 2 d632_tl = true := rfl
private def d633 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d633_ok : checkDesubTree certSigmaS10Tbl h631_st (A0.setP 0 1) d633 = true := rfl
private def d632_l1 : List DesubTree := d633 :: d632_tl
private theorem d632_l1_ok : checkDesubChildren certSigmaS10Tbl h631_st A0 0 F 1 d632_l1 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d634 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d634_ok : checkDesubTree certSigmaS10Tbl h631_st (A0.setP 0 0) d634 = true := rfl
private def d632_l0 : List DesubTree := d634 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS10Tbl h631_st A0 0 F 0 d632_l0 = true := checkDesubChildren_cons_of d634_ok d632_l1_ok
private def d632 : DesubTree := BP 0 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS10Tbl h631_st A0 d632 = true := checkDesubTree_branchP_of rfl d632_l0_ok
private def h631 : HereWit := HD d632
private theorem h631_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F,F,T,F] h631 = true := checkHereWit_deadDesub_of (st' := h631_st) rfl d632_ok
private def h636 : HereWit := (DF 5)
private theorem h636_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T,F,F,T,F] h636 = true := rfl
private def h638 : HereWit := (DF 4)
private theorem h638_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,T,F,F,T,F] h638 = true := rfl
private def t639 : ShortTree := PF
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,T,F,F,T,F] t639 = true := rfl
private def h641 : HereWit := (DF 5)
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T,T,F,F,T,F] h641 = true := rfl
private def t642 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 4))) PF)
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,F,T,T,F,F,T,F] t642 = true := rfl
private def h644 : HereWit := (DF 5)
private theorem h644_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F,F,T,T,F,F,T,F] h644 = true := rfl
private def h646 : HereWit := (DF 4)
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T,F,F,T,T,F,F,T,F] h646 = true := rfl
private def t647 : ShortTree := PF
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T,F,F,T,T,F,F,T,F] t647 = true := rfl
private def h649_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d650_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d650_tl_ok : checkDesubChildren certSigmaS10Tbl h649_st A0 0 F 2 d650_tl = true := rfl
private def d651 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d651_ok : checkDesubTree certSigmaS10Tbl h649_st (A0.setP 0 1) d651 = true := rfl
private def d650_l1 : List DesubTree := d651 :: d650_tl
private theorem d650_l1_ok : checkDesubChildren certSigmaS10Tbl h649_st A0 0 F 1 d650_l1 = true := checkDesubChildren_cons_of d651_ok d650_tl_ok
private def d652 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d652_ok : checkDesubTree certSigmaS10Tbl h649_st (A0.setP 0 0) d652 = true := rfl
private def d650_l0 : List DesubTree := d652 :: d650_l1
private theorem d650_l0_ok : checkDesubChildren certSigmaS10Tbl h649_st A0 0 F 0 d650_l0 = true := checkDesubChildren_cons_of d652_ok d650_l1_ok
private def d650 : DesubTree := BP 0 d650_l0
private theorem d650_ok : checkDesubTree certSigmaS10Tbl h649_st A0 d650 = true := checkDesubTree_branchP_of rfl d650_l0_ok
private def h649 : HereWit := HD d650
private theorem h649_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,T,T,F,F,T,T,F,F,T,F] h649 = true := checkHereWit_deadDesub_of (st' := h649_st) rfl d650_ok
private def t648 : ShortTree := SL h649
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T,F,F,T,T,F,F,T,F] t648 = true := checkShortTree_leaf_of rfl h649_ok
private def t645 : ShortTree := SN (some h646) t647 t648
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T,F,F,T,T,F,F,T,F] t645 = true := checkShortTree_node_of h646_ok t647_ok t648_ok
private def t653 : ShortTree := PF
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T,F,F,T,T,F,F,T,F] t653 = true := rfl
private def t643 : ShortTree := SN (some h644) t645 t653
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,F,T,T,F,F,T,F] t643 = true := checkShortTree_node_of h644_ok t645_ok t653_ok
private def t640 : ShortTree := SN (some h641) t642 t643
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,T,F,F,T,F] t640 = true := checkShortTree_node_of h641_ok t642_ok t643_ok
private def t637 : ShortTree := SN (some h638) t639 t640
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T,F,F,T,F] t637 = true := checkShortTree_node_of h638_ok t639_ok t640_ok
private def t654 : ShortTree := (PR 4 0)
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T,F,F,T,F] t654 = true := rfl
private def t635 : ShortTree := SN (some h636) t637 t654
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T,F,F,T,F] t635 = true := checkShortTree_node_of h636_ok t637_ok t654_ok
private def t655 : ShortTree := PF
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T,F,F,T,F] t655 = true := rfl
private def t630 : ShortTree := SN (some h631) t635 t655
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,F,T,F] t630 = true := checkShortTree_node_of h631_ok t635_ok t655_ok
private def t627 : ShortTree := SN (some h628) t629 t630
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,F] t627 = true := checkShortTree_node_of h628_ok t629_ok t630_ok
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t656 : ShortTree := PF
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,F] t656 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t656
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F] t622 = true := checkShortTree_node_of h623_ok t624_ok t656_ok
private def h658_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,T,F] [T,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d659_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d659_tl_ok : checkDesubChildren certSigmaS10Tbl h658_st A0 0 F 2 d659_tl = true := rfl
private def d660 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d660_ok : checkDesubTree certSigmaS10Tbl h658_st (A0.setP 0 1) d660 = true := rfl
private def d659_l1 : List DesubTree := d660 :: d659_tl
private theorem d659_l1_ok : checkDesubChildren certSigmaS10Tbl h658_st A0 0 F 1 d659_l1 = true := checkDesubChildren_cons_of d660_ok d659_tl_ok
private def d661 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d661_ok : checkDesubTree certSigmaS10Tbl h658_st (A0.setP 0 0) d661 = true := rfl
private def d659_l0 : List DesubTree := d661 :: d659_l1
private theorem d659_l0_ok : checkDesubChildren certSigmaS10Tbl h658_st A0 0 F 0 d659_l0 = true := checkDesubChildren_cons_of d661_ok d659_l1_ok
private def d659 : DesubTree := BP 0 d659_l0
private theorem d659_ok : checkDesubTree certSigmaS10Tbl h658_st A0 d659 = true := checkDesubTree_branchP_of rfl d659_l0_ok
private def h658 : HereWit := HD d659
private theorem h658_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F] h658 = true := checkHereWit_deadDesub_of (st' := h658_st) rfl d659_ok
private def h663 : HereWit := (DF 5)
private theorem h663_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T,F] h663 = true := rfl
private def h665 : HereWit := (DF 4)
private theorem h665_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,T,F] h665 = true := rfl
private def t666 : ShortTree := PF
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,T,F] t666 = true := rfl
private def h668_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,F,F,T,T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d669_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d669_tl_ok : checkDesubChildren certSigmaS10Tbl h668_st A0 0 F 2 d669_tl = true := rfl
private def d670 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d670_ok : checkDesubTree certSigmaS10Tbl h668_st (A0.setP 0 1) d670 = true := rfl
private def d669_l1 : List DesubTree := d670 :: d669_tl
private theorem d669_l1_ok : checkDesubChildren certSigmaS10Tbl h668_st A0 0 F 1 d669_l1 = true := checkDesubChildren_cons_of d670_ok d669_tl_ok
private def d671 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d671_ok : checkDesubTree certSigmaS10Tbl h668_st (A0.setP 0 0) d671 = true := rfl
private def d669_l0 : List DesubTree := d671 :: d669_l1
private theorem d669_l0_ok : checkDesubChildren certSigmaS10Tbl h668_st A0 0 F 0 d669_l0 = true := checkDesubChildren_cons_of d671_ok d669_l1_ok
private def d669 : DesubTree := BP 0 d669_l0
private theorem d669_ok : checkDesubTree certSigmaS10Tbl h668_st A0 d669 = true := checkDesubTree_branchP_of rfl d669_l0_ok
private def h668 : HereWit := HD d669
private theorem h668_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T,T,F] h668 = true := checkHereWit_deadDesub_of (st' := h668_st) rfl d669_ok
private def t672 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 4)) PF) PF))) PF)
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,F,T,T,F] t672 = true := rfl
private def h674 : HereWit := (DF 5)
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F,F,T,T,F] h674 = true := rfl
private def h676 : HereWit := (DF 4)
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T,F,F,T,T,F] h676 = true := rfl
private def t677 : ShortTree := PF
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T,F,F,T,T,F] t677 = true := rfl
private def h679 : HereWit := (DF 5)
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,T,T,F,F,T,T,F] h679 = true := rfl
private def h681 : HereWit := (DF 5)
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,F,T,T,F,F,T,T,F] h681 = true := rfl
private def h683 : HereWit := (DF 4)
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,F,T,T,F,F,T,T,F] h683 = true := rfl
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,F,T,T,F,F,T,T,F] t684 = true := rfl
private def h686_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d687_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d687_tl_ok : checkDesubChildren certSigmaS10Tbl h686_st A0 0 F 2 d687_tl = true := rfl
private def d688 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d688_ok : checkDesubTree certSigmaS10Tbl h686_st (A0.setP 0 1) d688 = true := rfl
private def d687_l1 : List DesubTree := d688 :: d687_tl
private theorem d687_l1_ok : checkDesubChildren certSigmaS10Tbl h686_st A0 0 F 1 d687_l1 = true := checkDesubChildren_cons_of d688_ok d687_tl_ok
private def d689 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d689_ok : checkDesubTree certSigmaS10Tbl h686_st (A0.setP 0 0) d689 = true := rfl
private def d687_l0 : List DesubTree := d689 :: d687_l1
private theorem d687_l0_ok : checkDesubChildren certSigmaS10Tbl h686_st A0 0 F 0 d687_l0 = true := checkDesubChildren_cons_of d689_ok d687_l1_ok
private def d687 : DesubTree := BP 0 d687_l0
private theorem d687_ok : checkDesubTree certSigmaS10Tbl h686_st A0 d687 = true := checkDesubTree_branchP_of rfl d687_l0_ok
private def h686 : HereWit := HD d687
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T,F,T,T,F,F,T,T,F] h686 = true := checkHereWit_deadDesub_of (st' := h686_st) rfl d687_ok
private def t685 : ShortTree := SL h686
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,F,T,T,F,F,T,T,F] t685 = true := checkShortTree_leaf_of rfl h686_ok
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,F,T,T,F,F,T,T,F] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,F,T,T,F,F,T,T,F] t690 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t690
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,T,T,F,F,T,T,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t690_ok
private def t691 : ShortTree := PF
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,T,T,F,F,T,T,F] t691 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t691
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T,F,F,T,T,F] t678 = true := checkShortTree_node_of h679_ok t680_ok t691_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T,F,F,T,T,F] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T,F,F,T,T,F] t692 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t692
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,F,T,T,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t692_ok
private def t667 : ShortTree := SN (some h668) t672 t673
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,T,F] t667 = true := checkShortTree_node_of h668_ok t672_ok t673_ok
private def t664 : ShortTree := SN (some h665) t666 t667
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T,F] t664 = true := checkShortTree_node_of h665_ok t666_ok t667_ok
private def h694_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d695_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d695_tl_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 2 d695_tl = true := rfl
private def d696 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d696_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 1) d696 = true := rfl
private def d695_l1 : List DesubTree := d696 :: d695_tl
private theorem d695_l1_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 1 d695_l1 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d697 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d697_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 0) d697 = true := rfl
private def d695_l0 : List DesubTree := d697 :: d695_l1
private theorem d695_l0_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 0 d695_l0 = true := checkDesubChildren_cons_of d697_ok d695_l1_ok
private def d695 : DesubTree := BP 0 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS10Tbl h694_st A0 d695 = true := checkDesubTree_branchP_of rfl d695_l0_ok
private def h694 : HereWit := HD d695
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,T,T,F] h694 = true := checkHereWit_deadDesub_of (st' := h694_st) rfl d695_ok
private def t698 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 5)))) PF) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF))) PF)
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,T,T,F] t698 = true := rfl
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,T,T,F] t699 = true := rfl
private def t693 : ShortTree := SN (some h694) t698 t699
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T,F] t693 = true := checkShortTree_node_of h694_ok t698_ok t699_ok
private def t662 : ShortTree := SN (some h663) t664 t693
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T,F] t662 = true := checkShortTree_node_of h663_ok t664_ok t693_ok
private def t700 : ShortTree := PF
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T,F] t700 = true := rfl
private def t657 : ShortTree := SN (some h658) t662 t700
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F] t657 = true := checkShortTree_node_of h658_ok t662_ok t700_ok
private def t617 : ShortTree := SN (some h618) t622 t657
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F] t617 = true := checkShortTree_node_of h618_ok t622_ok t657_ok
private def t614 : ShortTree := SN (some h615) t616 t617
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F] t614 = true := checkShortTree_node_of h615_ok t616_ok t617_ok
private def h702 : HereWit := (HS (SW 682 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T] h702 = true := rfl
private def h704_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,T] [F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d705_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d705_tl_ok : checkDesubChildren certSigmaS10Tbl h704_st A0 0 F 2 d705_tl = true := rfl
private def d706 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d706_ok : checkDesubTree certSigmaS10Tbl h704_st (A0.setP 0 1) d706 = true := rfl
private def d705_l1 : List DesubTree := d706 :: d705_tl
private theorem d705_l1_ok : checkDesubChildren certSigmaS10Tbl h704_st A0 0 F 1 d705_l1 = true := checkDesubChildren_cons_of d706_ok d705_tl_ok
private def d707 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d707_ok : checkDesubTree certSigmaS10Tbl h704_st (A0.setP 0 0) d707 = true := rfl
private def d705_l0 : List DesubTree := d707 :: d705_l1
private theorem d705_l0_ok : checkDesubChildren certSigmaS10Tbl h704_st A0 0 F 0 d705_l0 = true := checkDesubChildren_cons_of d707_ok d705_l1_ok
private def d705 : DesubTree := BP 0 d705_l0
private theorem d705_ok : checkDesubTree certSigmaS10Tbl h704_st A0 d705 = true := checkDesubTree_branchP_of rfl d705_l0_ok
private def h704 : HereWit := HD d705
private theorem h704_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T] h704 = true := checkHereWit_deadDesub_of (st' := h704_st) rfl d705_ok
private def h709 : HereWit := (DF 4)
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T] h709 = true := rfl
private def t710 : ShortTree := PF
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T] t710 = true := rfl
private def h712 : HereWit := (DF 5)
private theorem h712_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T] h712 = true := rfl
private def h714 : HereWit := (DF 5)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,F,F,T] h714 = true := rfl
private def h716 : HereWit := (DF 4)
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,F,F,T] h716 = true := rfl
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,F,F,T] t717 = true := rfl
private def h719 : HereWit := (DF 4)
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T,F,F,T] h719 = true := rfl
private def t720 : ShortTree := PF
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,F,T,F,F,T] t720 = true := rfl
private def h722 : HereWit := (DF 5)
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F,F,T,F,F,T] h722 = true := rfl
private def h724 : HereWit := (DF 5)
private theorem h724_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T,F,F,T,F,F,T] h724 = true := rfl
private def h726 : HereWit := (DF 4)
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,T,F,F,T,F,F,T] h726 = true := rfl
private def t727 : ShortTree := PF
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,T,F,F,T,F,F,T] t727 = true := rfl
private def h729 : HereWit := (DF 5)
private theorem h729_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T,T,F,F,T,F,F,T] h729 = true := rfl
private def t730 : ShortTree := (SL (DF 5))
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,F,T,T,F,F,T,F,F,T] t730 = true := rfl
private def h732_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d733_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d733_tl_ok : checkDesubChildren certSigmaS10Tbl h732_st A0 0 F 2 d733_tl = true := rfl
private def d734 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d734_ok : checkDesubTree certSigmaS10Tbl h732_st (A0.setP 0 1) d734 = true := rfl
private def d733_l1 : List DesubTree := d734 :: d733_tl
private theorem d733_l1_ok : checkDesubChildren certSigmaS10Tbl h732_st A0 0 F 1 d733_l1 = true := checkDesubChildren_cons_of d734_ok d733_tl_ok
private def d735 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d735_ok : checkDesubTree certSigmaS10Tbl h732_st (A0.setP 0 0) d735 = true := rfl
private def d733_l0 : List DesubTree := d735 :: d733_l1
private theorem d733_l0_ok : checkDesubChildren certSigmaS10Tbl h732_st A0 0 F 0 d733_l0 = true := checkDesubChildren_cons_of d735_ok d733_l1_ok
private def d733 : DesubTree := BP 0 d733_l0
private theorem d733_ok : checkDesubTree certSigmaS10Tbl h732_st A0 d733 = true := checkDesubTree_branchP_of rfl d733_l0_ok
private def h732 : HereWit := HD d733
private theorem h732_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F,F,T,T,F,F,T,F,F,T] h732 = true := checkHereWit_deadDesub_of (st' := h732_st) rfl d733_ok
private def t731 : ShortTree := SL h732
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,F,T,T,F,F,T,F,F,T] t731 = true := checkShortTree_leaf_of rfl h732_ok
private def t728 : ShortTree := SN (some h729) t730 t731
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,T,F,F,T,F,F,T] t728 = true := checkShortTree_node_of h729_ok t730_ok t731_ok
private def t725 : ShortTree := SN (some h726) t727 t728
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T,F,F,T,F,F,T] t725 = true := checkShortTree_node_of h726_ok t727_ok t728_ok
private def t736 : ShortTree := PF
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T,F,F,T,F,F,T] t736 = true := rfl
private def t723 : ShortTree := SN (some h724) t725 t736
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T,F,F,T,F,F,T] t723 = true := checkShortTree_node_of h724_ok t725_ok t736_ok
private def t737 : ShortTree := PF
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T,F,F,T,F,F,T] t737 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t737
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,F,T,F,F,T] t721 = true := checkShortTree_node_of h722_ok t723_ok t737_ok
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,F,F,T] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,F,F,T] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t738 : ShortTree := PF
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,F,F,T] t738 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t738
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,F,T] t713 = true := checkShortTree_node_of h714_ok t715_ok t738_ok
private def h740_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d741_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d741_tl_ok : checkDesubChildren certSigmaS10Tbl h740_st A0 0 F 2 d741_tl = true := rfl
private def d742 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d742_ok : checkDesubTree certSigmaS10Tbl h740_st (A0.setP 0 1) d742 = true := rfl
private def d741_l1 : List DesubTree := d742 :: d741_tl
private theorem d741_l1_ok : checkDesubChildren certSigmaS10Tbl h740_st A0 0 F 1 d741_l1 = true := checkDesubChildren_cons_of d742_ok d741_tl_ok
private def d743 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d743_ok : checkDesubTree certSigmaS10Tbl h740_st (A0.setP 0 0) d743 = true := rfl
private def d741_l0 : List DesubTree := d743 :: d741_l1
private theorem d741_l0_ok : checkDesubChildren certSigmaS10Tbl h740_st A0 0 F 0 d741_l0 = true := checkDesubChildren_cons_of d743_ok d741_l1_ok
private def d741 : DesubTree := BP 0 d741_l0
private theorem d741_ok : checkDesubTree certSigmaS10Tbl h740_st A0 d741 = true := checkDesubTree_branchP_of rfl d741_l0_ok
private def h740 : HereWit := HD d741
private theorem h740_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F,F,T] h740 = true := checkHereWit_deadDesub_of (st' := h740_st) rfl d741_ok
private def h745_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d746_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS10Tbl h745_st A0 0 F 2 d746_tl = true := rfl
private def d747 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d747_ok : checkDesubTree certSigmaS10Tbl h745_st (A0.setP 0 1) d747 = true := rfl
private def d746_l1 : List DesubTree := d747 :: d746_tl
private theorem d746_l1_ok : checkDesubChildren certSigmaS10Tbl h745_st A0 0 F 1 d746_l1 = true := checkDesubChildren_cons_of d747_ok d746_tl_ok
private def d748 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d748_ok : checkDesubTree certSigmaS10Tbl h745_st (A0.setP 0 0) d748 = true := rfl
private def d746_l0 : List DesubTree := d748 :: d746_l1
private theorem d746_l0_ok : checkDesubChildren certSigmaS10Tbl h745_st A0 0 F 0 d746_l0 = true := checkDesubChildren_cons_of d748_ok d746_l1_ok
private def d746 : DesubTree := BP 0 d746_l0
private theorem d746_ok : checkDesubTree certSigmaS10Tbl h745_st A0 d746 = true := checkDesubTree_branchP_of rfl d746_l0_ok
private def h745 : HereWit := HD d746
private theorem h745_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T,F,F,T] h745 = true := checkHereWit_deadDesub_of (st' := h745_st) rfl d746_ok
private def h750 : HereWit := (DF 4)
private theorem h750_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,T,F,F,T] h750 = true := rfl
private def t751 : ShortTree := PF
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,T,F,F,T] t751 = true := rfl
private def h753 : HereWit := (DF 5)
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,F,T,T,F,F,T] h753 = true := rfl
private def t754 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 5)))) PF)
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,F,T,T,F,F,T] t754 = true := rfl
private def h756 : HereWit := (DF 5)
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T,F,F,T,T,F,F,T] h756 = true := rfl
private def h758 : HereWit := (DF 4)
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T,F,F,T,T,F,F,T] h758 = true := rfl
private def t759 : ShortTree := PF
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T,F,F,T,T,F,F,T] t759 = true := rfl
private def h761 : HereWit := (DF 5)
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,T,T,F,F,T,T,F,F,T] h761 = true := rfl
private def h763_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d764_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d764_tl_ok : checkDesubChildren certSigmaS10Tbl h763_st A0 0 F 2 d764_tl = true := rfl
private def d765 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d765_ok : checkDesubTree certSigmaS10Tbl h763_st (A0.setP 0 1) d765 = true := rfl
private def d764_l1 : List DesubTree := d765 :: d764_tl
private theorem d764_l1_ok : checkDesubChildren certSigmaS10Tbl h763_st A0 0 F 1 d764_l1 = true := checkDesubChildren_cons_of d765_ok d764_tl_ok
private def d766 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d766_ok : checkDesubTree certSigmaS10Tbl h763_st (A0.setP 0 0) d766 = true := rfl
private def d764_l0 : List DesubTree := d766 :: d764_l1
private theorem d764_l0_ok : checkDesubChildren certSigmaS10Tbl h763_st A0 0 F 0 d764_l0 = true := checkDesubChildren_cons_of d766_ok d764_l1_ok
private def d764 : DesubTree := BP 0 d764_l0
private theorem d764_ok : checkDesubTree certSigmaS10Tbl h763_st A0 d764 = true := checkDesubTree_branchP_of rfl d764_l0_ok
private def h763 : HereWit := HD d764
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,F,T,T,F,F,T,T,F,F,T] h763 = true := checkHereWit_deadDesub_of (st' := h763_st) rfl d764_ok
private def t762 : ShortTree := SL h763
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,T,T,F,F,T,T,F,F,T] t762 = true := checkShortTree_leaf_of rfl h763_ok
private def t767 : ShortTree := PF
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,T,T,F,F,T,T,F,F,T] t767 = true := rfl
private def t760 : ShortTree := SN (some h761) t762 t767
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T,F,F,T,T,F,F,T] t760 = true := checkShortTree_node_of h761_ok t762_ok t767_ok
private def t757 : ShortTree := SN (some h758) t759 t760
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T,F,F,T,T,F,F,T] t757 = true := checkShortTree_node_of h758_ok t759_ok t760_ok
private def t768 : ShortTree := PF
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T,F,F,T,T,F,F,T] t768 = true := rfl
private def t755 : ShortTree := SN (some h756) t757 t768
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,F,T,T,F,F,T] t755 = true := checkShortTree_node_of h756_ok t757_ok t768_ok
private def t752 : ShortTree := SN (some h753) t754 t755
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,T,F,F,T] t752 = true := checkShortTree_node_of h753_ok t754_ok t755_ok
private def t749 : ShortTree := SN (some h750) t751 t752
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T,F,F,T] t749 = true := checkShortTree_node_of h750_ok t751_ok t752_ok
private def t769 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T,F,F,T] t769 = true := rfl
private def t744 : ShortTree := SN (some h745) t749 t769
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T,F,F,T] t744 = true := checkShortTree_node_of h745_ok t749_ok t769_ok
private def t770 : ShortTree := PF
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T,F,F,T] t770 = true := rfl
private def t739 : ShortTree := SN (some h740) t744 t770
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,F,T] t739 = true := checkShortTree_node_of h740_ok t744_ok t770_ok
private def t711 : ShortTree := SN (some h712) t713 t739
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T] t711 = true := checkShortTree_node_of h712_ok t713_ok t739_ok
private def t708 : ShortTree := SN (some h709) t710 t711
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T] t708 = true := checkShortTree_node_of h709_ok t710_ok t711_ok
private def t771 : ShortTree := (PR 4 0)
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T] t771 = true := rfl
private def t703 : ShortTree := SN (some h704) t708 t771
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T] t703 = true := checkShortTree_node_of h704_ok t708_ok t771_ok
private def h773 : HereWit := (DF 5)
private theorem h773_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,T] h773 = true := rfl
private def h775_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,T,T] [F,T,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,T]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d776_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d776_tl_ok : checkDesubChildren certSigmaS10Tbl h775_st A0 0 F 2 d776_tl = true := rfl
private def d777 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d777_ok : checkDesubTree certSigmaS10Tbl h775_st (A0.setP 0 1) d777 = true := rfl
private def d776_l1 : List DesubTree := d777 :: d776_tl
private theorem d776_l1_ok : checkDesubChildren certSigmaS10Tbl h775_st A0 0 F 1 d776_l1 = true := checkDesubChildren_cons_of d777_ok d776_tl_ok
private def d778 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d778_ok : checkDesubTree certSigmaS10Tbl h775_st (A0.setP 0 0) d778 = true := rfl
private def d776_l0 : List DesubTree := d778 :: d776_l1
private theorem d776_l0_ok : checkDesubChildren certSigmaS10Tbl h775_st A0 0 F 0 d776_l0 = true := checkDesubChildren_cons_of d778_ok d776_l1_ok
private def d776 : DesubTree := BP 0 d776_l0
private theorem d776_ok : checkDesubTree certSigmaS10Tbl h775_st A0 d776 = true := checkDesubTree_branchP_of rfl d776_l0_ok
private def h775 : HereWit := HD d776
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,T] h775 = true := checkHereWit_deadDesub_of (st' := h775_st) rfl d776_ok
private def h780 : HereWit := (DF 4)
private theorem h780_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,F,T,T] h780 = true := rfl
private def t781 : ShortTree := PF
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,F,T,T] t781 = true := rfl
private def t782 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) (SL (DF 5)))) PF) PF)) PF))
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,F,T,T] t782 = true := rfl
private def t779 : ShortTree := SN (some h780) t781 t782
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,T] t779 = true := checkShortTree_node_of h780_ok t781_ok t782_ok
private def h784 : HereWit := (DF 5)
private theorem h784_ok : checkHereWit certSigmaS10Tbl st_1271 1 [T,F,T,T] h784 = true := rfl
private def h786_st : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T,F,T,T]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [2] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [2,0,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def d787_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS10Tbl h786_st A0 0 F 2 d787_tl = true := rfl
private def d788 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d788_ok : checkDesubTree certSigmaS10Tbl h786_st (A0.setP 0 1) d788 = true := rfl
private def d787_l1 : List DesubTree := d788 :: d787_tl
private theorem d787_l1_ok : checkDesubChildren certSigmaS10Tbl h786_st A0 0 F 1 d787_l1 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d789 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d789_ok : checkDesubTree certSigmaS10Tbl h786_st (A0.setP 0 0) d789 = true := rfl
private def d787_l0 : List DesubTree := d789 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS10Tbl h786_st A0 0 F 0 d787_l0 = true := checkDesubChildren_cons_of d789_ok d787_l1_ok
private def d787 : DesubTree := BP 0 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS10Tbl h786_st A0 d787 = true := checkDesubTree_branchP_of rfl d787_l0_ok
private def h786 : HereWit := HD d787
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_1271 1 [F,T,F,T,T] h786 = true := checkHereWit_deadDesub_of (st' := h786_st) rfl d787_ok
private def t790 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) PF) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 4)) PF) PF)) PF)))
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,F,T,F,T,T] t790 = true := rfl
private def t791 : ShortTree := PF
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,F,T,T] t791 = true := rfl
private def t785 : ShortTree := SN (some h786) t790 t791
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,F,T,T] t785 = true := checkShortTree_node_of h786_ok t790_ok t791_ok
private def t792 : ShortTree := PF
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,F,T,T] t792 = true := rfl
private def t783 : ShortTree := SN (some h784) t785 t792
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,F,T,T] t783 = true := checkShortTree_node_of h784_ok t785_ok t792_ok
private def t774 : ShortTree := SN (some h775) t779 t783
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [F,T,T] t774 = true := checkShortTree_node_of h775_ok t779_ok t783_ok
private def t793 : ShortTree := PF
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T,T] t793 = true := rfl
private def t772 : ShortTree := SN (some h773) t774 t793
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T,T] t772 = true := checkShortTree_node_of h773_ok t774_ok t793_ok
private def t701 : ShortTree := SN (some h702) t703 t772
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [T] t701 = true := checkShortTree_node_of h702_ok t703_ok t772_ok
private def t613 : ShortTree := SN none t614 t701
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_1271 1 F [] t613 = true := checkShortTree_node_of rfl t614_ok t701_ok
private theorem st_1271_ok : ∃ st mv, certSigmaS10Tbl.get 1271 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1271) (mv := MF 1 F (LD d601) t613) rfl (checkSigmaMove_freeze_of rfl d601_ok t613_ok)

private def st_1272 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T,F] [T,F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T,F]] [] [])] 0)
private def lst_1272 : SState := ⟨st_1272.frags, setBit4 st_1272.lmask 1⟩
private def d794_tl : List DesubTree := [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4)]
private theorem d794_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1272 A0 1 T 2 d794_tl = true := rfl
private def d795 : DesubTree := (DL 4)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl lst_1272 (A0.setS 1 1) d795 = true := rfl
private def d794_l1 : List DesubTree := d795 :: d794_tl
private theorem d794_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1272 A0 1 T 1 d794_l1 = true := checkDesubChildren_cons_of d795_ok d794_tl_ok
private def d796 : DesubTree := (DL 4)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl lst_1272 (A0.setS 1 0) d796 = true := rfl
private def d794_l0 : List DesubTree := d796 :: d794_l1
private theorem d794_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1272 A0 1 T 0 d794_l0 = true := checkDesubChildren_cons_of d796_ok d794_l1_ok
private def d794 : DesubTree := BS 1 d794_l0
private theorem d794_ok : checkDesubTree certSigmaS10Tbl lst_1272 A0 d794 = true := checkDesubTree_branchS_of rfl d794_l0_ok
private def t798 : ShortTree := (SN (some (DF 6)) (PR 6 1) (PR 4 0))
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [F] t798 = true := rfl
private def h800 : HereWit := (DF 7)
private theorem h800_ok : checkHereWit certSigmaS10Tbl st_1272 1 [T] h800 = true := rfl
private def h802 : HereWit := (HS (SW 523 0 0 0 0 [0,4,1,2,3]))
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_1272 1 [F,T] h802 = true := rfl
private def h804 : HereWit := (DF 4)
private theorem h804_ok : checkHereWit certSigmaS10Tbl st_1272 1 [F,F,T] h804 = true := rfl
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [F,F,F,T] t805 = true := rfl
private def h807 : HereWit := (DF 4)
private theorem h807_ok : checkHereWit certSigmaS10Tbl st_1272 1 [T,F,F,T] h807 = true := rfl
private def t808 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [F,T,F,F,T] t808 = true := rfl
private def t809 : ShortTree := (SN (some (DF 7)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 4)) PF) (PR 6 1))) PF) PF)) PF)
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [T,T,F,F,T] t809 = true := rfl
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [T,F,F,T] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t803 : ShortTree := SN (some h804) t805 t806
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [F,F,T] t803 = true := checkShortTree_node_of h804_ok t805_ok t806_ok
private def t810 : ShortTree := (PR 6 1)
private theorem t810_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [T,F,T] t810 = true := rfl
private def t801 : ShortTree := SN (some h802) t803 t810
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [F,T] t801 = true := checkShortTree_node_of h802_ok t803_ok t810_ok
private def t811 : ShortTree := (PR 4 0)
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [T,T] t811 = true := rfl
private def t799 : ShortTree := SN (some h800) t801 t811
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [T] t799 = true := checkShortTree_node_of h800_ok t801_ok t811_ok
private def t797 : ShortTree := SN none t798 t799
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_1272 1 F [] t797 = true := checkShortTree_node_of rfl t798_ok t799_ok
private theorem st_1272_ok : ∃ st mv, certSigmaS10Tbl.get 1272 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1272) (mv := MF 1 F (LD d794) t797) rfl (checkSigmaMove_freeze_of rfl d794_ok t797_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) PF) (PR 1 0))) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 1273 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 1275 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 1277 sl26 = true := rfl

private def st_1279 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[F,T]] [] [])] 0)
private def t813 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 7)) (SN (some (DF 4)) (PL 4 0) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [F] t813 = true := rfl
private def h815 : HereWit := (DF 4)
private theorem h815_ok : checkHereWit certSigmaS10Tbl st_1279 1 [T] h815 = true := rfl
private def h817 : HereWit := (HS (SW 538 0 0 0 0 [0,1,4,2,3]))
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_1279 1 [T,F] h817 = true := rfl
private def h819 : HereWit := (DF 4)
private theorem h819_ok : checkHereWit certSigmaS10Tbl st_1279 1 [T,F,F] h819 = true := rfl
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,F,F,F] t820 = true := rfl
private def h822 : HereWit := (DF 6)
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_1279 1 [T,F,F,T] h822 = true := rfl
private def t823 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 7)) PF))) PF) PF)))
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,F,F,T,F] t823 = true := rfl
private def t824 : ShortTree := (SN (some (DF 4)) (SN (some (DF 7)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 4)) (PL 6 1))) PF) PF)) PF) PF)
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,F,F,T,T] t824 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t824
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,F,F,T] t821 = true := checkShortTree_node_of h822_ok t823_ok t824_ok
private def t818 : ShortTree := SN (some h819) t820 t821
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,F,F] t818 = true := checkShortTree_node_of h819_ok t820_ok t821_ok
private def t825 : ShortTree := (PL 4 0)
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,F,T] t825 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t825
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,F] t816 = true := checkShortTree_node_of h817_ok t818_ok t825_ok
private def t826 : ShortTree := (PL 4 0)
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T,T] t826 = true := rfl
private def t814 : ShortTree := SN (some h815) t816 t826
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [T] t814 = true := checkShortTree_node_of h815_ok t816_ok t826_ok
private def t812 : ShortTree := SN none t813 t814
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_1279 1 T [] t812 = true := checkShortTree_node_of rfl t813_ok t814_ok
private theorem st_1279_ok : ∃ st mv, certSigmaS10Tbl.get 1279 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1279) (mv := MF 1 T (LD (BP 1 [(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4)])) t812) rfl (checkSigmaMove_freeze_of rfl rfl t812_ok)

private def sl27 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 1280 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 1281 sl28 = true := rfl

private def st_1282 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] [])] 0)
private def t827 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_1282 0 T [] t827 = true := rfl
private theorem st_1282_ok : ∃ st mv, certSigmaS10Tbl.get 1282 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1282) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) t827) rfl (checkSigmaMove_freeze_of rfl rfl t827_ok)

private def sl29 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 1283 sl29 = true := rfl

private def st_1286 : SState := (SS [(SF [0] [] [F,F] [F,F]),(SF [0,0] [[F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F] [F,F]),(SF [1,1] [[F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F]] [] [])] 1)
private def lst_1286 : SState := ⟨st_1286.frags, setBit4 st_1286.lmask 1⟩
private def d828_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]
private theorem d828_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1286 A0 0 F 1 d828_tl = true := rfl
private def d829 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d829_ok : checkDesubTree certSigmaS10Tbl lst_1286 (A0.setP 0 0) d829 = true := rfl
private def d828_l0 : List DesubTree := d829 :: d828_tl
private theorem d828_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1286 A0 0 F 0 d828_l0 = true := checkDesubChildren_cons_of d829_ok d828_tl_ok
private def d828 : DesubTree := BP 0 d828_l0
private theorem d828_ok : checkDesubTree certSigmaS10Tbl lst_1286 A0 d828 = true := checkDesubTree_branchP_of rfl d828_l0_ok
private def t831 : ShortTree := (PR 4 0)
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F] t831 = true := rfl
private def h833 : HereWit := (HS (SW 684 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h833_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T] h833 = true := rfl
private def h835 : HereWit := (DF 4)
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,T] h835 = true := rfl
private def h837 : HereWit := (DF 4)
private theorem h837_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,F,T] h837 = true := rfl
private def t838 : ShortTree := PF
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,F,T] t838 = true := rfl
private def h840 : HereWit := (DF 4)
private theorem h840_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,F,F,T] h840 = true := rfl
private def t841 : ShortTree := (PR 4 0)
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,F,F,T] t841 = true := rfl
private def h843 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h843_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,T,F,F,T] h843 = true := rfl
private def h845 : HereWit := (DF 4)
private theorem h845_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,T,T,F,F,T] h845 = true := rfl
private def h847 : HereWit := (DF 4)
private theorem h847_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,F,T,T,F,F,T] h847 = true := rfl
private def t848 : ShortTree := PF
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,F,T,T,F,F,T] t848 = true := rfl
private def h850 : HereWit := (DF 5)
private theorem h850_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,F,F,T,T,F,F,T] h850 = true := rfl
private def t851 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 5)))) PF)
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,F,F,T,T,F,F,T] t851 = true := rfl
private def t852 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 4)) PF)) PF)
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,F,F,T,T,F,F,T] t852 = true := rfl
private def t849 : ShortTree := SN (some h850) t851 t852
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,F,T,T,F,F,T] t849 = true := checkShortTree_node_of h850_ok t851_ok t852_ok
private def t846 : ShortTree := SN (some h847) t848 t849
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,T,T,F,F,T] t846 = true := checkShortTree_node_of h847_ok t848_ok t849_ok
private def t853 : ShortTree := (PR 4 0)
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,T,T,F,F,T] t853 = true := rfl
private def t844 : ShortTree := SN (some h845) t846 t853
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,T,F,F,T] t844 = true := checkShortTree_node_of h845_ok t846_ok t853_ok
private def t854 : ShortTree := PF
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,T,F,F,T] t854 = true := rfl
private def t842 : ShortTree := SN (some h843) t844 t854
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,F,F,T] t842 = true := checkShortTree_node_of h843_ok t844_ok t854_ok
private def t839 : ShortTree := SN (some h840) t841 t842
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,F,T] t839 = true := checkShortTree_node_of h840_ok t841_ok t842_ok
private def t836 : ShortTree := SN (some h837) t838 t839
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,T] t836 = true := checkShortTree_node_of h837_ok t838_ok t839_ok
private def t855 : ShortTree := (PR 4 0)
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,T] t855 = true := rfl
private def t834 : ShortTree := SN (some h835) t836 t855
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T] t834 = true := checkShortTree_node_of h835_ok t836_ok t855_ok
private def h857 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h857_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,T] h857 = true := rfl
private def h859 : HereWit := (DF 4)
private theorem h859_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,T,T] h859 = true := rfl
private def h861 : HereWit := (DF 4)
private theorem h861_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,F,T,T] h861 = true := rfl
private def t862 : ShortTree := PF
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,F,T,T] t862 = true := rfl
private def h864 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h864_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,F,F,T,T] h864 = true := rfl
private def t865 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,F,F,T,T] t865 = true := rfl
private def h867 : HereWit := (DF 4)
private theorem h867_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,T,F,F,T,T] h867 = true := rfl
private def h869 : HereWit := (DF 4)
private theorem h869_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,T,T,F,F,T,T] h869 = true := rfl
private def t870 : ShortTree := PF
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,T,T,F,F,T,T] t870 = true := rfl
private def h872 : HereWit := (DF 5)
private theorem h872_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,F,T,T,F,F,T,T] h872 = true := rfl
private def h874 : HereWit := (DF 4)
private theorem h874_ok : checkHereWit certSigmaS10Tbl st_1286 1 [F,T,F,T,T,F,F,T,T] h874 = true := rfl
private def t875 : ShortTree := (SN (some (DF 4)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 4)) (SL (DF 4))))
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,T,F,T,T,F,F,T,T] t875 = true := rfl
private def t876 : ShortTree := PF
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,T,F,T,T,F,F,T,T] t876 = true := rfl
private def t873 : ShortTree := SN (some h874) t875 t876
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,F,T,T,F,F,T,T] t873 = true := checkShortTree_node_of h874_ok t875_ok t876_ok
private def t877 : ShortTree := PF
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,F,T,T,F,F,T,T] t877 = true := rfl
private def t871 : ShortTree := SN (some h872) t873 t877
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,T,T,F,F,T,T] t871 = true := checkShortTree_node_of h872_ok t873_ok t877_ok
private def t868 : ShortTree := SN (some h869) t870 t871
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,T,F,F,T,T] t868 = true := checkShortTree_node_of h869_ok t870_ok t871_ok
private def t878 : ShortTree := PF
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,T,F,F,T,T] t878 = true := rfl
private def t866 : ShortTree := SN (some h867) t868 t878
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,F,F,T,T] t866 = true := checkShortTree_node_of h867_ok t868_ok t878_ok
private def t863 : ShortTree := SN (some h864) t865 t866
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,F,T,T] t863 = true := checkShortTree_node_of h864_ok t865_ok t866_ok
private def t860 : ShortTree := SN (some h861) t862 t863
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,F,T,T] t860 = true := checkShortTree_node_of h861_ok t862_ok t863_ok
private def h880 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h880_ok : checkHereWit certSigmaS10Tbl st_1286 1 [T,F,T,T] h880 = true := rfl
private def t881 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF))) PF)
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,F,T,T] t881 = true := rfl
private def t882 : ShortTree := PF
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,F,T,T] t882 = true := rfl
private def t879 : ShortTree := SN (some h880) t881 t882
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,F,T,T] t879 = true := checkShortTree_node_of h880_ok t881_ok t882_ok
private def t858 : ShortTree := SN (some h859) t860 t879
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [F,T,T] t858 = true := checkShortTree_node_of h859_ok t860_ok t879_ok
private def t883 : ShortTree := PF
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T,T] t883 = true := rfl
private def t856 : ShortTree := SN (some h857) t858 t883
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T,T] t856 = true := checkShortTree_node_of h857_ok t858_ok t883_ok
private def t832 : ShortTree := SN (some h833) t834 t856
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [T] t832 = true := checkShortTree_node_of h833_ok t834_ok t856_ok
private def t830 : ShortTree := SN none t831 t832
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_1286 1 F [] t830 = true := checkShortTree_node_of rfl t831_ok t832_ok
private theorem st_1286_ok : ∃ st mv, certSigmaS10Tbl.get 1286 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1286) (mv := MF 1 F (LD d828) t830) rfl (checkSigmaMove_freeze_of rfl d828_ok t830_ok)

private def sl30 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 1287 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 1290 sl31 = true := rfl

theorem sigmaS10P13_ok :
    ∀ i, 1166 ≤ i → i < 1293 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1233
  · 
    by_cases h1 : i < 1204
    · 
      by_cases h2 : i < 1183
      · 
        by_cases h3 : i < 1173
        · 
          by_cases h4 : i < 1170
          · 
            by_cases h5 : i < 1167
            · exact (by omega : 1166 = i) ▸ st_1166_ok
            · 
              by_cases h6 : i < 1168
              · exact (by omega : 1167 = i) ▸ st_1167_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1170; omega)
          · 
            by_cases h7 : i < 1171
            · exact (by omega : 1170 = i) ▸ st_1170_ok
            · 
              by_cases h8 : i < 1172
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1172; omega)
              · exact (by omega : 1172 = i) ▸ st_1172_ok
        · 
          by_cases h9 : i < 1179
          · 
            by_cases h10 : i < 1175
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1175; omega)
            · 
              by_cases h11 : i < 1178
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1178; omega)
              · exact (by omega : 1178 = i) ▸ st_1178_ok
          · 
            by_cases h12 : i < 1180
            · exact (by omega : 1179 = i) ▸ st_1179_ok
            · 
              by_cases h13 : i < 1181
              · exact (by omega : 1180 = i) ▸ st_1180_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1183; omega)
      · 
        by_cases h14 : i < 1193
        · 
          by_cases h15 : i < 1190
          · 
            by_cases h16 : i < 1185
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1185; omega)
            · 
              by_cases h17 : i < 1186
              · exact (by omega : 1185 = i) ▸ st_1185_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1190; omega)
          · 
            by_cases h18 : i < 1191
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1191; omega)
            · 
              by_cases h19 : i < 1192
              · exact (by omega : 1191 = i) ▸ st_1191_ok
              · exact (by omega : 1192 = i) ▸ st_1192_ok
        · 
          by_cases h20 : i < 1198
          · 
            by_cases h21 : i < 1194
            · exact (by omega : 1193 = i) ▸ st_1193_ok
            · 
              by_cases h22 : i < 1196
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1196; omega)
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1198; omega)
          · 
            by_cases h23 : i < 1199
            · exact (by omega : 1198 = i) ▸ st_1198_ok
            · 
              by_cases h24 : i < 1203
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1203; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1204; omega)
    · 
      by_cases h25 : i < 1221
      · 
        by_cases h26 : i < 1212
        · 
          by_cases h27 : i < 1207
          · 
            by_cases h28 : i < 1205
            · exact (by omega : 1204 = i) ▸ st_1204_ok
            · 
              by_cases h29 : i < 1206
              · exact (by omega : 1205 = i) ▸ st_1205_ok
              · exact (by omega : 1206 = i) ▸ st_1206_ok
          · 
            by_cases h30 : i < 1209
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1209; omega)
            · 
              by_cases h31 : i < 1211
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1211; omega)
              · exact (by omega : 1211 = i) ▸ st_1211_ok
        · 
          by_cases h32 : i < 1218
          · 
            by_cases h33 : i < 1216
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1216; omega)
            · 
              by_cases h34 : i < 1217
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1217; omega)
              · exact (by omega : 1217 = i) ▸ st_1217_ok
          · 
            by_cases h35 : i < 1219
            · exact (by omega : 1218 = i) ▸ st_1218_ok
            · 
              by_cases h36 : i < 1220
              · exact (by omega : 1219 = i) ▸ st_1219_ok
              · exact (by omega : 1220 = i) ▸ st_1220_ok
      · 
        by_cases h37 : i < 1227
        · 
          by_cases h38 : i < 1224
          · 
            by_cases h39 : i < 1222
            · exact (by omega : 1221 = i) ▸ st_1221_ok
            · 
              by_cases h40 : i < 1223
              · exact (by omega : 1222 = i) ▸ st_1222_ok
              · exact (by omega : 1223 = i) ▸ st_1223_ok
          · 
            by_cases h41 : i < 1225
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1225; omega)
            · 
              by_cases h42 : i < 1226
              · exact (by omega : 1225 = i) ▸ st_1225_ok
              · exact (by omega : 1226 = i) ▸ st_1226_ok
        · 
          by_cases h43 : i < 1230
          · 
            by_cases h44 : i < 1228
            · exact (by omega : 1227 = i) ▸ st_1227_ok
            · 
              by_cases h45 : i < 1229
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1229; omega)
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1230; omega)
          · 
            by_cases h46 : i < 1231
            · exact (by omega : 1230 = i) ▸ st_1230_ok
            · 
              by_cases h47 : i < 1232
              · exact (by omega : 1231 = i) ▸ st_1231_ok
              · exact (by omega : 1232 = i) ▸ st_1232_ok
  · 
    by_cases h48 : i < 1257
    · 
      by_cases h49 : i < 1245
      · 
        by_cases h50 : i < 1239
        · 
          by_cases h51 : i < 1236
          · 
            by_cases h52 : i < 1234
            · exact (by omega : 1233 = i) ▸ st_1233_ok
            · 
              by_cases h53 : i < 1235
              · exact (by omega : 1234 = i) ▸ st_1234_ok
              · exact (by omega : 1235 = i) ▸ st_1235_ok
          · 
            by_cases h54 : i < 1237
            · exact (by omega : 1236 = i) ▸ st_1236_ok
            · 
              by_cases h55 : i < 1238
              · exact (by omega : 1237 = i) ▸ st_1237_ok
              · exact (by omega : 1238 = i) ▸ st_1238_ok
        · 
          by_cases h56 : i < 1242
          · 
            by_cases h57 : i < 1240
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1240; omega)
            · 
              by_cases h58 : i < 1241
              · exact (by omega : 1240 = i) ▸ st_1240_ok
              · exact (by omega : 1241 = i) ▸ st_1241_ok
          · 
            by_cases h59 : i < 1243
            · exact (by omega : 1242 = i) ▸ st_1242_ok
            · 
              by_cases h60 : i < 1244
              · exact (by omega : 1243 = i) ▸ st_1243_ok
              · exact (by omega : 1244 = i) ▸ st_1244_ok
      · 
        by_cases h61 : i < 1251
        · 
          by_cases h62 : i < 1248
          · 
            by_cases h63 : i < 1246
            · exact (by omega : 1245 = i) ▸ st_1245_ok
            · 
              by_cases h64 : i < 1247
              · exact (by omega : 1246 = i) ▸ st_1246_ok
              · exact (by omega : 1247 = i) ▸ st_1247_ok
          · 
            by_cases h65 : i < 1249
            · exact (by omega : 1248 = i) ▸ st_1248_ok
            · 
              by_cases h66 : i < 1250
              · exact (by omega : 1249 = i) ▸ st_1249_ok
              · exact (by omega : 1250 = i) ▸ st_1250_ok
        · 
          by_cases h67 : i < 1254
          · 
            by_cases h68 : i < 1252
            · exact (by omega : 1251 = i) ▸ st_1251_ok
            · 
              by_cases h69 : i < 1253
              · exact (by omega : 1252 = i) ▸ st_1252_ok
              · exact (by omega : 1253 = i) ▸ st_1253_ok
          · 
            by_cases h70 : i < 1255
            · exact (by omega : 1254 = i) ▸ st_1254_ok
            · 
              by_cases h71 : i < 1256
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1256; omega)
              · exact (by omega : 1256 = i) ▸ st_1256_ok
    · 
      by_cases h72 : i < 1271
      · 
        by_cases h73 : i < 1263
        · 
          by_cases h74 : i < 1260
          · 
            by_cases h75 : i < 1258
            · exact (by omega : 1257 = i) ▸ st_1257_ok
            · 
              by_cases h76 : i < 1259
              · exact (by omega : 1258 = i) ▸ st_1258_ok
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1260; omega)
          · 
            by_cases h77 : i < 1261
            · exact (by omega : 1260 = i) ▸ st_1260_ok
            · 
              by_cases h78 : i < 1262
              · exact (by omega : 1261 = i) ▸ st_1261_ok
              · exact (by omega : 1262 = i) ▸ st_1262_ok
        · 
          by_cases h79 : i < 1266
          · 
            by_cases h80 : i < 1264
            · exact (by omega : 1263 = i) ▸ st_1263_ok
            · 
              by_cases h81 : i < 1265
              · exact (by omega : 1264 = i) ▸ st_1264_ok
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1266; omega)
          · 
            by_cases h82 : i < 1267
            · exact (by omega : 1266 = i) ▸ st_1266_ok
            · 
              by_cases h83 : i < 1268
              · exact (by omega : 1267 = i) ▸ st_1267_ok
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1271; omega)
      · 
        by_cases h84 : i < 1280
        · 
          by_cases h85 : i < 1275
          · 
            by_cases h86 : i < 1272
            · exact (by omega : 1271 = i) ▸ st_1271_ok
            · 
              by_cases h87 : i < 1273
              · exact (by omega : 1272 = i) ▸ st_1272_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1275; omega)
          · 
            by_cases h88 : i < 1277
            · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1277; omega)
            · 
              by_cases h89 : i < 1279
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1279; omega)
              · exact (by omega : 1279 = i) ▸ st_1279_ok
        · 
          by_cases h90 : i < 1283
          · 
            by_cases h91 : i < 1281
            · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1281; omega)
            · 
              by_cases h92 : i < 1282
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1282; omega)
              · exact (by omega : 1282 = i) ▸ st_1282_ok
          · 
            by_cases h93 : i < 1287
            · 
              by_cases h94 : i < 1286
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1286; omega)
              · exact (by omega : 1286 = i) ▸ st_1286_ok
            · 
              by_cases h95 : i < 1290
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1290; omega)
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1293; omega)

end SigmaS10P13

end XYXAvoid
