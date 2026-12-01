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
# Pure-Kernel `W_sigma` Verification Part 10 for `S10` (states 679..819)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P10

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

private def st_679 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def h2 : HereWit := (HS (SW 1219 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_679 0 [F] h2 = true := rfl
private def h4 : HereWit := (HS (SW 1220 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,F] t5 = true := rfl
private def h7 : HereWit := (HS (SW 1221 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,F,T] h7 = true := rfl
private def h9 : HereWit := (HS (SW 1222 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h9_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,F,T,F] h9 = true := rfl
private def h11 : HereWit := (HS (SW 1223 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,F,T,F,F] h11 = true := rfl
private def t12 : ShortTree := PF
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,F,F] t12 = true := rfl
private def h14 : HereWit := (HS (SW 1224 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h14_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,F,T,F,F,T] h14 = true := rfl
private def t15 : ShortTree := (SN (some (HS (SW 1225 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1226 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1227 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (HS (SW 1228 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF) PF)))
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,F,T,F] t15 = true := rfl
private def t16 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1229 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1230 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF)) PF) PF)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,F,T,T] t16 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t16
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,F,T] t13 = true := checkShortTree_node_of h14_ok t15_ok t16_ok
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,F] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def h18 : HereWit := (HS (SW 1231 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,F,T,F,T] h18 = true := rfl
private def t19 : ShortTree := PF
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,T,F] t19 = true := rfl
private def t20 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1232 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1233 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1234 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1235 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1236 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF))) PF) PF)
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,T,T] t20 = true := rfl
private def t17 : ShortTree := SN (some h18) t19 t20
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F,T] t17 = true := checkShortTree_node_of h18_ok t19_ok t20_ok
private def t8 : ShortTree := SN (some h9) t10 t17
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,F] t8 = true := checkShortTree_node_of h9_ok t10_ok t17_ok
private def t21 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1237 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1238 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1239 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1240 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (HS (SW 1241 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T,T] t21 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t21
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t21_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h23 : HereWit := (HS (SW 1242 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h23_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,T] h23 = true := rfl
private def t24 : ShortTree := (PL 0 2)
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,F] t24 = true := rfl
private def h26 : HereWit := (DF 0)
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,T,T] h26 = true := rfl
private def h28 : HereWit := (DF 0)
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,T,T,F] h28 = true := rfl
private def h30 : HereWit := (HS (SW 1243 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,T,T,F,F] h30 = true := rfl
private def t31 : ShortTree := PF
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,F,F,F] t31 = true := rfl
private def h33 : HereWit := (HS (SW 1244 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h33_ok : checkHereWit certSigmaS10Tbl st_679 0 [F,T,T,F,F,T] h33 = true := rfl
private def t34 : ShortTree := (SN (some (HS (SW 1245 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PL 0 2) (SN (some (HS (SW 1246 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1247 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (HS (SW 1248 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF) PF)))
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,F,F,T,F] t34 = true := rfl
private def t35 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1249 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1250 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF)) PF) PF)
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,F,F,T,T] t35 = true := rfl
private def t32 : ShortTree := SN (some h33) t34 t35
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,F,F,T] t32 = true := checkShortTree_node_of h33_ok t34_ok t35_ok
private def t29 : ShortTree := SN (some h30) t31 t32
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,F,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t32_ok
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,F,T] t36 = true := rfl
private def t27 : ShortTree := SN (some h28) t29 t36
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t36_ok
private def t37 : ShortTree := PF
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T,T] t37 = true := rfl
private def t25 : ShortTree := SN (some h26) t27 t37
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T,T] t25 = true := checkShortTree_node_of h26_ok t27_ok t37_ok
private def t22 : ShortTree := SN (some h23) t24 t25
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F,T] t22 = true := checkShortTree_node_of h23_ok t24_ok t25_ok
private def t1 : ShortTree := SN (some h2) t3 t22
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_679 0 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t22_ok
private def h39 : HereWit := (DF 0)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_679 0 [T] h39 = true := rfl
private def h41 : HereWit := (DF 0)
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_679 0 [T,F] h41 = true := rfl
private def h43 : HereWit := (HS (SW 1251 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h43_ok : checkHereWit certSigmaS10Tbl st_679 0 [T,F,F] h43 = true := rfl
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,F] t44 = true := rfl
private def h46 : HereWit := (HS (SW 1252 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h46_ok : checkHereWit certSigmaS10Tbl st_679 0 [T,F,F,T] h46 = true := rfl
private def h48 : HereWit := (HS (SW 1253 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_679 0 [T,F,F,T,F] h48 = true := rfl
private def h50 : HereWit := (HS (SW 1254 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_679 0 [T,F,F,T,F,F] h50 = true := rfl
private def t51 : ShortTree := PF
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,T,F,F,F] t51 = true := rfl
private def t52 : ShortTree := (SN (some (HS (SW 1255 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1256 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1257 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1258 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1259 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,T,F,F,T] t52 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,T,F,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def t53 : ShortTree := (SN (some (HS (SW 1260 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1262 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PL 0 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,T,F,T] t53 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t53
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,T,F] t47 = true := checkShortTree_node_of h48_ok t49_ok t53_ok
private def t54 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1263 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1264 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1265 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1266 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,T,T] t54 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t54
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t54_ok
private def t42 : ShortTree := SN (some h43) t44 t45
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t45_ok
private def t55 : ShortTree := (PL 0 2)
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F,T] t55 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t55
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t55_ok
private def t56 : ShortTree := (PL 0 2)
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T,T] t56 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t56
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_679 0 T [T] t38 = true := checkShortTree_node_of h39_ok t40_ok t56_ok
private def t0 : ShortTree := SN none t1 t38
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_679 0 T [] t0 = true := checkShortTree_node_of rfl t1_ok t38_ok
private theorem st_679_ok : ∃ st mv, certSigmaS10Tbl.get 679 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_679) (mv := MF 0 T (LS (SW 1218 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_680 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,T] [T,T]),(SF [1,1] [[T,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,T]] [T] [T])] 0)
private def h59 : HereWit := (DF 0)
private theorem h59_ok : checkHereWit certSigmaS10Tbl st_680 0 [F] h59 = true := rfl
private def h61 : HereWit := (HS (SW 1268 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_680 0 [F,F] h61 = true := rfl
private def t62 : ShortTree := PF
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,F,F] t62 = true := rfl
private def h64 : HereWit := (DF 0)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_680 0 [F,F,T] h64 = true := rfl
private def h66 : HereWit := (HS (SW 1269 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h66_ok : checkHereWit certSigmaS10Tbl st_680 0 [F,F,T,F] h66 = true := rfl
private def t67 : ShortTree := (SN (some (HS (SW 1270 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,F,T,F,F] t67 = true := rfl
private def t68 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,F,T,F,T] t68 = true := rfl
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,F,T,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t69 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,F,T,T] t69 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t69
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,F,T] t63 = true := checkShortTree_node_of h64_ok t65_ok t69_ok
private def t60 : ShortTree := SN (some h61) t62 t63
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,F] t60 = true := checkShortTree_node_of h61_ok t62_ok t63_ok
private def t70 : ShortTree := (PL 0 0)
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F,T] t70 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t70
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_680 0 T [F] t58 = true := checkShortTree_node_of h59_ok t60_ok t70_ok
private def t71 : ShortTree := (PL 0 0)
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_680 0 T [T] t71 = true := rfl
private def t57 : ShortTree := SN none t58 t71
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_680 0 T [] t57 = true := checkShortTree_node_of rfl t58_ok t71_ok
private theorem st_680_ok : ∃ st mv, certSigmaS10Tbl.get 680 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_680) (mv := MF 0 T (LS (SW 1267 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t57) rfl (checkSigmaMove_freeze_of rfl rfl t57_ok)

private def st_681 : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1,1] [[F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F]] [] [])] 0)
private def h74 : HereWit := (DF 0)
private theorem h74_ok : checkHereWit certSigmaS10Tbl st_681 0 [F] h74 = true := rfl
private def t75 : ShortTree := (PR 0 0)
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,F] t75 = true := rfl
private def h77 : HereWit := (HS (SW 1272 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_681 0 [T,F] h77 = true := rfl
private def t78 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1273 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 1274 1 2 0 0 [2,0,3,4,1,6,7,5])))) PF))) (PR 0 0)) PF))) PF)
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,T,F] t78 = true := rfl
private def h80 : HereWit := (HS (SW 1275 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_681 0 [T,T,F] h80 = true := rfl
private def h82 : HereWit := (DF 1)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_681 0 [F,T,T,F] h82 = true := rfl
private def t83 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 1276 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 1277 1 2 0 0 [2,0,3,4,1,6,7,5])))) PF) PF)) PF)))
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,F,T,T,F] t83 = true := rfl
private def t84 : ShortTree := (SN (some (HS (SW 1278 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) PF)) PF))) PF) PF)
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,F,T,T,F] t84 = true := rfl
private def t81 : ShortTree := SN (some h82) t83 t84
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,T,T,F] t81 = true := checkShortTree_node_of h82_ok t83_ok t84_ok
private def t85 : ShortTree := PF
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,T,T,F] t85 = true := rfl
private def t79 : ShortTree := SN (some h80) t81 t85
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,T,F] t79 = true := checkShortTree_node_of h80_ok t81_ok t85_ok
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,F] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def h87 : HereWit := (HS (SW 735 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_681 0 [T] h87 = true := rfl
private def h89 : HereWit := (HS (SW 1279 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_681 0 [F,T] h89 = true := rfl
private def h91 : HereWit := (DF 0)
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_681 0 [F,F,T] h91 = true := rfl
private def t92 : ShortTree := PF
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,F,F,T] t92 = true := rfl
private def h94 : HereWit := (DF 1)
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_681 0 [T,F,F,T] h94 = true := rfl
private def t95 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) (SL (HS (SW 1280 1 2 0 0 [2,0,3,4,1,6,7,5]))))) PF) PF))) PF)
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,T,F,F,T] t95 = true := rfl
private def h97 : HereWit := (HS (SW 1281 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h97_ok : checkHereWit certSigmaS10Tbl st_681 0 [T,T,F,F,T] h97 = true := rfl
private def h99 : HereWit := (HS (SW 1282 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h99_ok : checkHereWit certSigmaS10Tbl st_681 0 [F,T,T,F,F,T] h99 = true := rfl
private def t100 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (HS (SW 1283 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF)) PF)))
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,F,T,T,F,F,T] t100 = true := rfl
private def t101 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,F,T,T,F,F,T] t101 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,T,T,F,F,T] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,T,T,F,F,T] t102 = true := rfl
private def t96 : ShortTree := SN (some h97) t98 t102
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,T,F,F,T] t96 = true := checkShortTree_node_of h97_ok t98_ok t102_ok
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,F,F,T] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t90 : ShortTree := SN (some h91) t92 t93
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,F,T] t90 = true := checkShortTree_node_of h91_ok t92_ok t93_ok
private def t103 : ShortTree := (PR 0 0)
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,F,T] t103 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t103
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,T] t88 = true := checkShortTree_node_of h89_ok t90_ok t103_ok
private def h105 : HereWit := (DF 1)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_681 0 [T,T] h105 = true := rfl
private def h107 : HereWit := (HS (SW 1284 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h107_ok : checkHereWit certSigmaS10Tbl st_681 0 [F,T,T] h107 = true := rfl
private def h109 : HereWit := (DF 0)
private theorem h109_ok : checkHereWit certSigmaS10Tbl st_681 0 [F,F,T,T] h109 = true := rfl
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,F,F,T,T] t110 = true := rfl
private def t111 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) (SL (DF 1)))) PF) PF)) PF))
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,F,F,T,T] t111 = true := rfl
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,F,T,T] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def t112 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 1285 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,F,T,T] t112 = true := rfl
private def t106 : ShortTree := SN (some h107) t108 t112
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_681 0 F [F,T,T] t106 = true := checkShortTree_node_of h107_ok t108_ok t112_ok
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,T,T] t113 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t113
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t113_ok
private def t86 : ShortTree := SN (some h87) t88 t104
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_681 0 F [T] t86 = true := checkShortTree_node_of h87_ok t88_ok t104_ok
private def t72 : ShortTree := SN none t73 t86
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_681 0 F [] t72 = true := checkShortTree_node_of rfl t73_ok t86_ok
private theorem st_681_ok : ∃ st mv, certSigmaS10Tbl.get 681 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_681) (mv := MF 0 F (LS (SW 1271 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t72) rfl (checkSigmaMove_freeze_of rfl rfl t72_ok)

private def st_682 : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def lst_682 : SState := ⟨st_682.frags, setBit4 st_682.lmask 1⟩
private def d114_tl : List DesubTree := [(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS10Tbl lst_682 A0 1 T 2 d114_tl = true := rfl
private def d115 : DesubTree := (BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)])
private theorem d115_ok : checkDesubTree certSigmaS10Tbl lst_682 (A0.setS 1 1) d115 = true := rfl
private def d114_l1 : List DesubTree := d115 :: d114_tl
private theorem d114_l1_ok : checkDesubChildren certSigmaS10Tbl lst_682 A0 1 T 1 d114_l1 = true := checkDesubChildren_cons_of d115_ok d114_tl_ok
private def d116 : DesubTree := (BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)])
private theorem d116_ok : checkDesubTree certSigmaS10Tbl lst_682 (A0.setS 1 0) d116 = true := rfl
private def d114_l0 : List DesubTree := d116 :: d114_l1
private theorem d114_l0_ok : checkDesubChildren certSigmaS10Tbl lst_682 A0 1 T 0 d114_l0 = true := checkDesubChildren_cons_of d116_ok d114_l1_ok
private def d114 : DesubTree := BS 1 d114_l0
private theorem d114_ok : checkDesubTree certSigmaS10Tbl lst_682 A0 d114 = true := checkDesubTree_branchS_of rfl d114_l0_ok
private def t118 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 7)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 6)) (PL 4 0) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_682 1 T [F] t118 = true := rfl
private def h120 : HereWit := (DF 4)
private theorem h120_ok : checkHereWit certSigmaS10Tbl st_682 1 [T] h120 = true := rfl
private def h122 : HereWit := (DF 4)
private theorem h122_ok : checkHereWit certSigmaS10Tbl st_682 1 [T,F] h122 = true := rfl
private def h124 : HereWit := (DF 6)
private theorem h124_ok : checkHereWit certSigmaS10Tbl st_682 1 [T,F,F] h124 = true := rfl
private def t125 : ShortTree := PF
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,F,F,F] t125 = true := rfl
private def h127 : HereWit := (DF 6)
private theorem h127_ok : checkHereWit certSigmaS10Tbl st_682 1 [T,F,F,T] h127 = true := rfl
private def t128 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,F,F,T,F] t128 = true := rfl
private def t129 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SL (DF 6)) (PL 6 1))) PF) PF)) PF) PF)
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,F,F,T,T] t129 = true := rfl
private def t126 : ShortTree := SN (some h127) t128 t129
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,F,F,T] t126 = true := checkShortTree_node_of h127_ok t128_ok t129_ok
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,F,F] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t130 : ShortTree := (PL 4 0)
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,F,T] t130 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t130
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,F] t121 = true := checkShortTree_node_of h122_ok t123_ok t130_ok
private def t131 : ShortTree := (PL 4 0)
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T,T] t131 = true := rfl
private def t119 : ShortTree := SN (some h120) t121 t131
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_682 1 T [T] t119 = true := checkShortTree_node_of h120_ok t121_ok t131_ok
private def t117 : ShortTree := SN none t118 t119
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_682 1 T [] t117 = true := checkShortTree_node_of rfl t118_ok t119_ok
private theorem st_682_ok : ∃ st mv, certSigmaS10Tbl.get 682 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_682) (mv := MF 1 T (LD d114) t117) rfl (checkSigmaMove_freeze_of rfl d114_ok t117_ok)

private def st_683 : SState := (SS [(SF [0] [] [F,F] [F,F]),(SF [0,0] [[F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F] [F,F]),(SF [1,1] [[F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F]] [] [])] 0)
private def t133 : ShortTree := (PR 0 0)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_683 0 F [F] t133 = true := rfl
private def h135 : HereWit := (HS (SW 736 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_683 0 [T] h135 = true := rfl
private def h137 : HereWit := (DF 0)
private theorem h137_ok : checkHereWit certSigmaS10Tbl st_683 0 [F,T] h137 = true := rfl
private def t138 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1287 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1288 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF)))
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_683 0 F [F,F,T] t138 = true := rfl
private def t139 : ShortTree := (PR 0 0)
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_683 0 F [T,F,T] t139 = true := rfl
private def t136 : ShortTree := SN (some h137) t138 t139
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_683 0 F [F,T] t136 = true := checkShortTree_node_of h137_ok t138_ok t139_ok
private def h141 : HereWit := (HS (SW 1289 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_683 0 [T,T] h141 = true := rfl
private def h143 : HereWit := (DF 0)
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_683 0 [F,T,T] h143 = true := rfl
private def h145 : HereWit := (DF 0)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_683 0 [F,F,T,T] h145 = true := rfl
private def t146 : ShortTree := PF
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_683 0 F [F,F,F,T,T] t146 = true := rfl
private def h148 : HereWit := (HS (SW 1290 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h148_ok : checkHereWit certSigmaS10Tbl st_683 0 [T,F,F,T,T] h148 = true := rfl
private def t149 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_683 0 F [F,T,F,F,T,T] t149 = true := rfl
private def t150 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1291 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_683 0 F [T,T,F,F,T,T] t150 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t150
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_683 0 F [T,F,F,T,T] t147 = true := checkShortTree_node_of h148_ok t149_ok t150_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_683 0 F [F,F,T,T] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t151 : ShortTree := (SN (some (HS (SW 1292 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_683 0 F [T,F,T,T] t151 = true := rfl
private def t142 : ShortTree := SN (some h143) t144 t151
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_683 0 F [F,T,T] t142 = true := checkShortTree_node_of h143_ok t144_ok t151_ok
private def t152 : ShortTree := PF
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_683 0 F [T,T,T] t152 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t152
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_683 0 F [T,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t152_ok
private def t134 : ShortTree := SN (some h135) t136 t140
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_683 0 F [T] t134 = true := checkShortTree_node_of h135_ok t136_ok t140_ok
private def t132 : ShortTree := SN none t133 t134
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_683 0 F [] t132 = true := checkShortTree_node_of rfl t133_ok t134_ok
private theorem st_683_ok : ∃ st mv, certSigmaS10Tbl.get 683 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_683) (mv := MF 0 F (LS (SW 1286 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t132) rfl (checkSigmaMove_freeze_of rfl rfl t132_ok)

private def st_684 : SState := (SS [(SF [0] [] [F,F] [F,F]),(SF [0,0] [[F,F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t153 : ShortTree := (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_684 0 F [] t153 = true := rfl
private theorem st_684_ok : ∃ st mv, certSigmaS10Tbl.get 684 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_684) (mv := MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)])) t153) rfl (checkSigmaMove_freeze_of rfl rfl t153_ok)

private def st_685 : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,1] [[T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T]] [] [])] 0)
private def h156 : HereWit := (HS (SW 731 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_685 0 [F] h156 = true := rfl
private def h158 : HereWit := (HS (SW 733 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_685 0 [F,F] h158 = true := rfl
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,F,F] t159 = true := rfl
private def h161 : HereWit := (HS (SW 1294 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_685 0 [F,F,T] h161 = true := rfl
private def h163 : HereWit := (DF 1)
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_685 0 [F,F,T,F] h163 = true := rfl
private def t164 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 1295 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF) PF)))
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,F,T,F,F] t164 = true := rfl
private def t165 : ShortTree := (SN (some (HS (SW 1296 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1297 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF) PF))) PF) PF))
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,F,T,F,T] t165 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t165
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,F,T,F] t162 = true := checkShortTree_node_of h163_ok t164_ok t165_ok
private def t166 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1298 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (DF 1))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,F,T,T] t166 = true := rfl
private def t160 : ShortTree := SN (some h161) t162 t166
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,F,T] t160 = true := checkShortTree_node_of h161_ok t162_ok t166_ok
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def h168 : HereWit := (DF 1)
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_685 0 [F,T] h168 = true := rfl
private def t169 : ShortTree := (PL 0 0)
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,T,F] t169 = true := rfl
private def h171 : HereWit := (DF 0)
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_685 0 [F,T,T] h171 = true := rfl
private def h173 : HereWit := (DF 0)
private theorem h173_ok : checkHereWit certSigmaS10Tbl st_685 0 [F,T,T,F] h173 = true := rfl
private def t174 : ShortTree := (SN (some (HS (SW 1299 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1300 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF) PF)) PF) PF)))
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,T,T,F,F] t174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,T,T,F,T] t175 = true := rfl
private def t172 : ShortTree := SN (some h173) t174 t175
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,T,T,F] t172 = true := checkShortTree_node_of h173_ok t174_ok t175_ok
private def t176 : ShortTree := PF
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,T,T,T] t176 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t176
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,T,T] t170 = true := checkShortTree_node_of h171_ok t172_ok t176_ok
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F,T] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t155 : ShortTree := SN (some h156) t157 t167
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_685 0 T [F] t155 = true := checkShortTree_node_of h156_ok t157_ok t167_ok
private def h178 : HereWit := (DF 0)
private theorem h178_ok : checkHereWit certSigmaS10Tbl st_685 0 [T] h178 = true := rfl
private def h180 : HereWit := (DF 0)
private theorem h180_ok : checkHereWit certSigmaS10Tbl st_685 0 [T,F] h180 = true := rfl
private def h182 : HereWit := (HS (SW 1301 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h182_ok : checkHereWit certSigmaS10Tbl st_685 0 [T,F,F] h182 = true := rfl
private def t183 : ShortTree := PF
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,F,F] t183 = true := rfl
private def h185 : HereWit := (DF 1)
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_685 0 [T,F,F,T] h185 = true := rfl
private def h187 : HereWit := (HS (SW 1302 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h187_ok : checkHereWit certSigmaS10Tbl st_685 0 [T,F,F,T,F] h187 = true := rfl
private def t188 : ShortTree := (SN (some (HS (SW 1303 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)))
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,F,T,F,F] t188 = true := rfl
private def t189 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,F,T,F,T] t189 = true := rfl
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,F,T,F] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def t190 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 1)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,F,T,T] t190 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t190
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,F,T] t184 = true := checkShortTree_node_of h185_ok t186_ok t190_ok
private def t181 : ShortTree := SN (some h182) t183 t184
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,F] t181 = true := checkShortTree_node_of h182_ok t183_ok t184_ok
private def t191 : ShortTree := (PL 0 0)
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F,T] t191 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t191
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t191_ok
private def t192 : ShortTree := (PL 0 0)
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T,T] t192 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t192
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_685 0 T [T] t177 = true := checkShortTree_node_of h178_ok t179_ok t192_ok
private def t154 : ShortTree := SN none t155 t177
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_685 0 T [] t154 = true := checkShortTree_node_of rfl t155_ok t177_ok
private theorem st_685_ok : ∃ st mv, certSigmaS10Tbl.get 685 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_685) (mv := MF 0 T (LS (SW 1293 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t154) rfl (checkSigmaMove_freeze_of rfl rfl t154_ok)

private def st_686 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F]] [F] [])] 0)
private def t194 : ShortTree := (PR 1 1)
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_686 0 F [F] t194 = true := rfl
private def h196 : HereWit := (HS (SW 1305 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_686 0 [T] h196 = true := rfl
private def h198 : HereWit := (DF 0)
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_686 0 [F,T] h198 = true := rfl
private def t199 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1306 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1307 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SL (DF 0)) PF)) PF))) (PR 1 1)) PF)))
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_686 0 F [F,F,T] t199 = true := rfl
private def t200 : ShortTree := (PR 0 0)
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_686 0 F [T,F,T] t200 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_686 0 F [F,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def h202 : HereWit := (HS (SW 1308 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h202_ok : checkHereWit certSigmaS10Tbl st_686 0 [T,T] h202 = true := rfl
private def h204 : HereWit := (DF 0)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_686 0 [F,T,T] h204 = true := rfl
private def h206 : HereWit := (DF 0)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_686 0 [F,F,T,T] h206 = true := rfl
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_686 0 F [F,F,F,T,T] t207 = true := rfl
private def t208 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF))
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_686 0 F [T,F,F,T,T] t208 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_686 0 F [F,F,T,T] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def t209 : ShortTree := (SN (some (HS (SW 1309 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_686 0 F [T,F,T,T] t209 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t209
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_686 0 F [F,T,T] t203 = true := checkShortTree_node_of h204_ok t205_ok t209_ok
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_686 0 F [T,T,T] t210 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t210
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_686 0 F [T,T] t201 = true := checkShortTree_node_of h202_ok t203_ok t210_ok
private def t195 : ShortTree := SN (some h196) t197 t201
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_686 0 F [T] t195 = true := checkShortTree_node_of h196_ok t197_ok t201_ok
private def t193 : ShortTree := SN none t194 t195
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_686 0 F [] t193 = true := checkShortTree_node_of rfl t194_ok t195_ok
private theorem st_686_ok : ∃ st mv, certSigmaS10Tbl.get 686 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_686) (mv := MF 0 F (LS (SW 1304 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t193) rfl (checkSigmaMove_freeze_of rfl rfl t193_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LS (SW 1310 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1311 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1312 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (PR 3 1) (PR 1 1)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 687 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 F (LS (SW 1313 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1314 2 1 0 0 [5,1,7,6,0,4,3,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1315 2 1 0 0 [5,1,7,6,0,4,3,2]))) (SN (some (DF 0)) (PR 3 1) (PR 1 1)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 688 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 F (LS (SW 1316 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1317 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1318 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 689 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 F (LS (SW 1319 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1320 2 1 0 0 [4,7,5,6,0,3,2,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1321 2 1 0 0 [4,7,5,6,0,3,2,1]))) (SN (some (DF 0)) (PR 7 2) (PR 1 1)) PF))) (PR 0 0)) (PR 7 2))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 690 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 F (LS (SW 1322 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1323 2 1 0 0 [4,7,5,6,0,3,2,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1324 2 1 0 0 [4,7,5,6,0,3,2,1]))) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 691 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 1 F (LS (SW 1325 1 0 2 0 [5,4,6,0,2,1,3,7,8,9])) (SN none (PR 5 1) (SN (some (HS (SW 1326 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (PR 5 1) (SN (some (HS (SW 1327 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 2)) (PR 2 2) (PR 5 1)) PF))) (PR 5 1)) (PR 2 2))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 692 sl5 = true := rfl

private def st_693 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 0)
private def t212 : ShortTree := (SN (some (HS (SW 1329 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1330 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1)))
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_693 0 F [F] t212 = true := rfl
private def h214 : HereWit := (DF 1)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_693 0 [T] h214 = true := rfl
private def h216 : HereWit := (DF 0)
private theorem h216_ok : checkHereWit certSigmaS10Tbl st_693 0 [F,T] h216 = true := rfl
private def h218 : HereWit := (DF 1)
private theorem h218_ok : checkHereWit certSigmaS10Tbl st_693 0 [F,F,T] h218 = true := rfl
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_693 0 F [F,F,F,T] t219 = true := rfl
private def h221 : HereWit := (HS (SW 1331 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h221_ok : checkHereWit certSigmaS10Tbl st_693 0 [T,F,F,T] h221 = true := rfl
private def t222 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (HS (SW 1332 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PR 2 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_693 0 F [F,T,F,F,T] t222 = true := rfl
private def t223 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_693 0 F [T,T,F,F,T] t223 = true := rfl
private def t220 : ShortTree := SN (some h221) t222 t223
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_693 0 F [T,F,F,T] t220 = true := checkShortTree_node_of h221_ok t222_ok t223_ok
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_693 0 F [F,F,T] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t224 : ShortTree := (PR 0 0)
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_693 0 F [T,F,T] t224 = true := rfl
private def t215 : ShortTree := SN (some h216) t217 t224
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_693 0 F [F,T] t215 = true := checkShortTree_node_of h216_ok t217_ok t224_ok
private def t225 : ShortTree := (PR 1 1)
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_693 0 F [T,T] t225 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t225
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_693 0 F [T] t213 = true := checkShortTree_node_of h214_ok t215_ok t225_ok
private def t211 : ShortTree := SN none t212 t213
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_693 0 F [] t211 = true := checkShortTree_node_of rfl t212_ok t213_ok
private theorem st_693_ok : ∃ st mv, certSigmaS10Tbl.get 693 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_693) (mv := MF 0 F (LS (SW 1328 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t211) rfl (checkSigmaMove_freeze_of rfl rfl t211_ok)

private def st_694 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def t226 : ShortTree := (SN none (PL 0 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 2 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_694 0 T [] t226 = true := rfl
private theorem st_694_ok : ∃ st mv, certSigmaS10Tbl.get 694 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_694) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) t226) rfl (checkSigmaMove_freeze_of rfl rfl t226_ok)

private def st_695 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t227 : ShortTree := (SN none (PL 0 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 2 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_695 0 T [] t227 = true := rfl
private theorem st_695_ok : ∃ st mv, certSigmaS10Tbl.get 695 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_695) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) t227) rfl (checkSigmaMove_freeze_of rfl rfl t227_ok)

private def st_696 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def lst_696 : SState := ⟨st_696.frags, setBit4 st_696.lmask 1⟩
private def d228_tl : List DesubTree := [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4)]
private theorem d228_tl_ok : checkDesubChildren certSigmaS10Tbl lst_696 A0 1 T 2 d228_tl = true := rfl
private def d229 : DesubTree := (DL 4)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl lst_696 (A0.setS 1 1) d229 = true := rfl
private def d228_l1 : List DesubTree := d229 :: d228_tl
private theorem d228_l1_ok : checkDesubChildren certSigmaS10Tbl lst_696 A0 1 T 1 d228_l1 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d230 : DesubTree := (DL 4)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl lst_696 (A0.setS 1 0) d230 = true := rfl
private def d228_l0 : List DesubTree := d230 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS10Tbl lst_696 A0 1 T 0 d228_l0 = true := checkDesubChildren_cons_of d230_ok d228_l1_ok
private def d228 : DesubTree := BS 1 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS10Tbl lst_696 A0 d228 = true := checkDesubTree_branchS_of rfl d228_l0_ok
private def t231 : ShortTree := (SN none (PL 6 1) (SN (some (DF 7)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 6)) (PL 4 0) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_696 1 T [] t231 = true := rfl
private theorem st_696_ok : ∃ st mv, certSigmaS10Tbl.get 696 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_696) (mv := MF 1 T (LD d228) t231) rfl (checkSigmaMove_freeze_of rfl d228_ok t231_ok)

private def st_697 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t232 : ShortTree := (SN none (SN (some (DF 4)) (PR 6 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (DF 3)) (SN (some (DF 4)) (PR 3 2) (PR 6 1)) PF))) PF) (PR 3 2))) (PR 7 1))
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_697 1 F [] t232 = true := rfl
private theorem st_697_ok : ∃ st mv, certSigmaS10Tbl.get 697 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_697) (mv := MF 1 F (LD (BS 1 [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) t232) rfl (checkSigmaMove_freeze_of rfl rfl t232_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LS (SW 1333 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1334 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 698 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 699 sl7 = true := rfl

private def st_700 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 0)
private def t234 : ShortTree := (SN (some (DF 2)) (PR 2 1) (PR 1 1))
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_700 0 F [F] t234 = true := rfl
private def h236 : HereWit := (DF 1)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_700 0 [T] h236 = true := rfl
private def h238 : HereWit := (HS (SW 1336 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_700 0 [F,T] h238 = true := rfl
private def h240 : HereWit := (DF 0)
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_700 0 [F,F,T] h240 = true := rfl
private def t241 : ShortTree := PF
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_700 0 F [F,F,F,T] t241 = true := rfl
private def h243 : HereWit := (DF 0)
private theorem h243_ok : checkHereWit certSigmaS10Tbl st_700 0 [T,F,F,T] h243 = true := rfl
private def t244 : ShortTree := (SN (some (HS (SW 1337 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 1)))) PF) PF))) PF)
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_700 0 F [F,T,F,F,T] t244 = true := rfl
private def t245 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_700 0 F [T,T,F,F,T] t245 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t245
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_700 0 F [T,F,F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t245_ok
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_700 0 F [F,F,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t246 : ShortTree := (PR 2 1)
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_700 0 F [T,F,T] t246 = true := rfl
private def t237 : ShortTree := SN (some h238) t239 t246
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_700 0 F [F,T] t237 = true := checkShortTree_node_of h238_ok t239_ok t246_ok
private def t247 : ShortTree := (PR 0 0)
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_700 0 F [T,T] t247 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t247
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_700 0 F [T] t235 = true := checkShortTree_node_of h236_ok t237_ok t247_ok
private def t233 : ShortTree := SN none t234 t235
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_700 0 F [] t233 = true := checkShortTree_node_of rfl t234_ok t235_ok
private theorem st_700_ok : ∃ st mv, certSigmaS10Tbl.get 700 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_700) (mv := MF 0 F (LS (SW 1335 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t233) rfl (checkSigmaMove_freeze_of rfl rfl t233_ok)

private def sl8 : List SigmaMove := [
  (MF 2 F (LS (SW 1338 2 0 1 0 [9,7,8,0,3,1,2,4,6,5])) (SN none (SN (some (HS (SW 1339 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (PR 3 2) (SN (some (DF 9)) (SN (some (DF 3)) (SN (some (HS (SW 1340 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) PF (SN (some (DF 9)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 9 1) (PR 3 2)) PF))) PF) (PR 9 1))) (PR 9 1)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 701 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 2 F (LS (SW 1341 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (HS (SW 1342 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 7 0) (PR 3 2)) PF))) PF) (PR 7 0))) (PR 9 1)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 702 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 1 F (LS (SW 1343 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HS (SW 1344 0 2 0 0 [0,1,2,3,4,5,6,7]))) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) PF))) PF) (PR 4 0))) (PR 5 1)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 703 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 2 F (LS (SW 1345 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 6)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (HS (SW 1346 0 1 0 0 [0,6,1,2,7,3,4,5]))) PF (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (PR 6 0) (PR 5 2)) PF))) PF) (PR 6 0))) (PR 9 1)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 704 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 2 F (LS (SW 1347 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 6)) (PR 7 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HS (SW 1348 0 1 0 0 [0,6,1,2,7,3,5,4]))) PF (SN (some (DF 6)) (PR 7 1) (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (PR 7 1)) PF))) PF) (PR 5 2))) (PR 9 1)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 705 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 F (LS (SW 1349 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1350 1 2 0 0 [0,3,2,4,1,5,6,7]))) PF (SN (some (DF 0)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 2 1)) PF))) PF) (PR 0 0))) (PR 1 1)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 706 sl13 = true := rfl

private def st_707 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,1] [[T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 0)
private def h250 : HereWit := (DF 0)
private theorem h250_ok : checkHereWit certSigmaS10Tbl st_707 0 [F] h250 = true := rfl
private def h252 : HereWit := (HS (SW 1352 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_707 0 [F,F] h252 = true := rfl
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,F,F] t253 = true := rfl
private def h255 : HereWit := (DF 1)
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_707 0 [F,F,T] h255 = true := rfl
private def h257 : HereWit := (HS (SW 1353 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_707 0 [F,F,T,F] h257 = true := rfl
private def t258 : ShortTree := (SN (some (HS (SW 1354 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF) PF)))
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,F,T,F,F] t258 = true := rfl
private def t259 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF))
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,F,T,F,T] t259 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t259
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,F,T,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t259_ok
private def t260 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (DF 1))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,F,T,T] t260 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t260
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,F,T] t254 = true := checkShortTree_node_of h255_ok t256_ok t260_ok
private def t251 : ShortTree := SN (some h252) t253 t254
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,F] t251 = true := checkShortTree_node_of h252_ok t253_ok t254_ok
private def t261 : ShortTree := (PL 0 0)
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F,T] t261 = true := rfl
private def t249 : ShortTree := SN (some h250) t251 t261
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_707 0 T [F] t249 = true := checkShortTree_node_of h250_ok t251_ok t261_ok
private def t262 : ShortTree := (PL 0 0)
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_707 0 T [T] t262 = true := rfl
private def t248 : ShortTree := SN none t249 t262
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_707 0 T [] t248 = true := checkShortTree_node_of rfl t249_ok t262_ok
private theorem st_707_ok : ∃ st mv, certSigmaS10Tbl.get 707 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_707) (mv := MF 0 T (LS (SW 1351 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t248) rfl (checkSigmaMove_freeze_of rfl rfl t248_ok)

private def st_708 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 0)
private def t264 : ShortTree := (PR 0 0)
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_708 0 F [F] t264 = true := rfl
private def h266 : HereWit := (HS (SW 1356 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h266_ok : checkHereWit certSigmaS10Tbl st_708 0 [T] h266 = true := rfl
private def h268 : HereWit := (DF 1)
private theorem h268_ok : checkHereWit certSigmaS10Tbl st_708 0 [F,T] h268 = true := rfl
private def t269 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1357 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1358 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF)))
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_708 0 F [F,F,T] t269 = true := rfl
private def t270 : ShortTree := (PR 0 0)
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_708 0 F [T,F,T] t270 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_708 0 F [F,T] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def h272 : HereWit := (HS (SW 1359 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h272_ok : checkHereWit certSigmaS10Tbl st_708 0 [T,T] h272 = true := rfl
private def h274 : HereWit := (DF 1)
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_708 0 [F,T,T] h274 = true := rfl
private def h276 : HereWit := (DF 0)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_708 0 [F,F,T,T] h276 = true := rfl
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_708 0 F [F,F,F,T,T] t277 = true := rfl
private def h279 : HereWit := (HS (SW 1360 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h279_ok : checkHereWit certSigmaS10Tbl st_708 0 [T,F,F,T,T] h279 = true := rfl
private def t280 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_708 0 F [F,T,F,F,T,T] t280 = true := rfl
private def t281 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1361 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SL (DF 1)) (SL (DF 1)))) PF) PF)) PF)
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_708 0 F [T,T,F,F,T,T] t281 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_708 0 F [T,F,F,T,T] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_708 0 F [F,F,T,T] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t282 : ShortTree := (SN (some (HS (SW 1362 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_708 0 F [T,F,T,T] t282 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t282
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_708 0 F [F,T,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t282_ok
private def t283 : ShortTree := PF
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_708 0 F [T,T,T] t283 = true := rfl
private def t271 : ShortTree := SN (some h272) t273 t283
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_708 0 F [T,T] t271 = true := checkShortTree_node_of h272_ok t273_ok t283_ok
private def t265 : ShortTree := SN (some h266) t267 t271
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_708 0 F [T] t265 = true := checkShortTree_node_of h266_ok t267_ok t271_ok
private def t263 : ShortTree := SN none t264 t265
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_708 0 F [] t263 = true := checkShortTree_node_of rfl t264_ok t265_ok
private theorem st_708_ok : ∃ st mv, certSigmaS10Tbl.get 708 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_708) (mv := MF 0 F (LS (SW 1355 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t263) rfl (checkSigmaMove_freeze_of rfl rfl t263_ok)

private def st_709 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 0)
private def t285 : ShortTree := (PL 1 1)
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_709 0 T [F] t285 = true := rfl
private def h287 : HereWit := (HS (SW 1364 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_709 0 [T] h287 = true := rfl
private def h289 : HereWit := (DF 0)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_709 0 [T,F] h289 = true := rfl
private def h291 : HereWit := (DF 0)
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_709 0 [T,F,F] h291 = true := rfl
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,F,F,F] t292 = true := rfl
private def h294 : HereWit := (DF 0)
private theorem h294_ok : checkHereWit certSigmaS10Tbl st_709 0 [T,F,F,T] h294 = true := rfl
private def t295 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (HS (SW 1365 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,F,F,T,F] t295 = true := rfl
private def t296 : ShortTree := (SN (some (HS (SW 1366 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,F,F,T,T] t296 = true := rfl
private def t293 : ShortTree := SN (some h294) t295 t296
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,F,F,T] t293 = true := checkShortTree_node_of h294_ok t295_ok t296_ok
private def t290 : ShortTree := SN (some h291) t292 t293
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,F,F] t290 = true := checkShortTree_node_of h291_ok t292_ok t293_ok
private def t297 : ShortTree := (PL 3 2)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,F,T] t297 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t297
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,F] t288 = true := checkShortTree_node_of h289_ok t290_ok t297_ok
private def t298 : ShortTree := (PL 3 2)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T,T] t298 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t298
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_709 0 T [T] t286 = true := checkShortTree_node_of h287_ok t288_ok t298_ok
private def t284 : ShortTree := SN none t285 t286
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_709 0 T [] t284 = true := checkShortTree_node_of rfl t285_ok t286_ok
private theorem st_709_ok : ∃ st mv, certSigmaS10Tbl.get 709 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_709) (mv := MF 0 T (LS (SW 1363 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t284) rfl (checkSigmaMove_freeze_of rfl rfl t284_ok)

private def st_710 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 0)
private def t300 : ShortTree := (PL 1 1)
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_710 0 T [F] t300 = true := rfl
private def h302 : HereWit := (HS (SW 1368 2 1 0 0 [5,1,7,6,0,4,3,2]))
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_710 0 [T] h302 = true := rfl
private def h304 : HereWit := (DF 0)
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_710 0 [T,F] h304 = true := rfl
private def h306 : HereWit := (DF 0)
private theorem h306_ok : checkHereWit certSigmaS10Tbl st_710 0 [T,F,F] h306 = true := rfl
private def t307 : ShortTree := PF
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,F,F,F] t307 = true := rfl
private def h309 : HereWit := (DF 0)
private theorem h309_ok : checkHereWit certSigmaS10Tbl st_710 0 [T,F,F,T] h309 = true := rfl
private def t310 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (HS (SW 1369 2 1 0 0 [5,1,7,6,0,4,3,2]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,F,F,T,F] t310 = true := rfl
private def t311 : ShortTree := (SN (some (HS (SW 1370 2 1 0 0 [5,1,7,6,0,4,3,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,F,F,T,T] t311 = true := rfl
private def t308 : ShortTree := SN (some h309) t310 t311
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,F,F,T] t308 = true := checkShortTree_node_of h309_ok t310_ok t311_ok
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,F,F] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t312 : ShortTree := (PL 3 2)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,F,T] t312 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t312
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,F] t303 = true := checkShortTree_node_of h304_ok t305_ok t312_ok
private def t313 : ShortTree := (PL 3 2)
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T,T] t313 = true := rfl
private def t301 : ShortTree := SN (some h302) t303 t313
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_710 0 T [T] t301 = true := checkShortTree_node_of h302_ok t303_ok t313_ok
private def t299 : ShortTree := SN none t300 t301
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_710 0 T [] t299 = true := checkShortTree_node_of rfl t300_ok t301_ok
private theorem st_710_ok : ∃ st mv, certSigmaS10Tbl.get 710 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_710) (mv := MF 0 T (LS (SW 1367 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t299) rfl (checkSigmaMove_freeze_of rfl rfl t299_ok)

private def sl14 : List SigmaMove := [
  (MF 1 T (LS (SW 1371 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (SN none (SN (some (HS (SW 1372 0 2 0 0 [0,1,2,3,4,5,7,6]))) (PL 2 1) (SN (some (HS (SW 1373 0 2 0 0 [0,1,2,3,4,5,7,6]))) (PL 6 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1374 0 2 0 0 [0,1,2,3,4,5,7,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 5)) (PL 5 1) (PL 6 2))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 711 sl14 = true := rfl

private def st_712 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 0)
private def t315 : ShortTree := (PL 1 1)
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_712 0 T [F] t315 = true := rfl
private def h317 : HereWit := (HS (SW 1376 2 1 0 0 [4,7,5,6,0,3,2,1]))
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_712 0 [T] h317 = true := rfl
private def h319 : HereWit := (DF 0)
private theorem h319_ok : checkHereWit certSigmaS10Tbl st_712 0 [T,F] h319 = true := rfl
private def h321 : HereWit := (DF 0)
private theorem h321_ok : checkHereWit certSigmaS10Tbl st_712 0 [T,F,F] h321 = true := rfl
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,F,F,F] t322 = true := rfl
private def h324 : HereWit := (DF 0)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_712 0 [T,F,F,T] h324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 7 1) (SN (some (HS (SW 1377 2 1 0 0 [4,7,5,6,0,3,2,1]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,F,F,T,F] t325 = true := rfl
private def t326 : ShortTree := (SN (some (HS (SW 1378 2 1 0 0 [4,7,5,6,0,3,2,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,F,F,T,T] t326 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,F,F,T] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t320 : ShortTree := SN (some h321) t322 t323
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,F,F] t320 = true := checkShortTree_node_of h321_ok t322_ok t323_ok
private def t327 : ShortTree := (PL 7 1)
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,F,T] t327 = true := rfl
private def t318 : ShortTree := SN (some h319) t320 t327
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,F] t318 = true := checkShortTree_node_of h319_ok t320_ok t327_ok
private def t328 : ShortTree := (PL 7 1)
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T,T] t328 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t328
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_712 0 T [T] t316 = true := checkShortTree_node_of h317_ok t318_ok t328_ok
private def t314 : ShortTree := SN none t315 t316
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_712 0 T [] t314 = true := checkShortTree_node_of rfl t315_ok t316_ok
private theorem st_712_ok : ∃ st mv, certSigmaS10Tbl.get 712 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_712) (mv := MF 0 T (LS (SW 1375 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t314) rfl (checkSigmaMove_freeze_of rfl rfl t314_ok)

private def sl15 : List SigmaMove := [
  (MF 1 T (LS (SW 1379 1 0 2 0 [4,3,5,0,2,1,6,8,7,9])) (SN none (SN (some (HS (SW 1380 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (PL 2 1) (SN (some (HS (SW 1381 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (PL 5 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1382 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (PL 4 1) (PL 5 2))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 713 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LS (SW 1383 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (HS (SW 1384 2 1 0 0 [5,1,7,6,0,4,3,2]))) (PL 0 0) (SN (some (HS (SW 1385 2 1 0 0 [5,1,7,6,0,4,3,2]))) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1386 2 1 0 0 [5,1,7,6,0,4,3,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 1 1) (PL 3 2))))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 714 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 T (LS (SW 1387 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (HS (SW 1388 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PL 0 0) (SN (some (HS (SW 1389 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PL 2 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1390 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 1 1) (PL 2 2))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 715 sl17 = true := rfl

private def st_716 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,T]] [] [F])] 0)
private def t329 : ShortTree := (SN none (PR 6 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 6)) (PR 6 1) (SN (some (DF 4)) (SN (some (DF 6)) (PR 4 0) (PR 6 1)) PF))) (PR 3 2)) (PR 4 0)))
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_716 1 F [] t329 = true := rfl
private theorem st_716_ok : ∃ st mv, certSigmaS10Tbl.get 716 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_716) (mv := MF 1 F (LD (BP 1 [(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4)])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def sl18 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 717 sl18 = true := rfl

private def st_718 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,T]] [] [F])] 0)
private def lst_718 : SState := ⟨st_718.frags, setBit4 st_718.lmask 0⟩
private def d330_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d330_tl_ok : checkDesubChildren certSigmaS10Tbl lst_718 A0 0 F 3 d330_tl = true := rfl
private def d331 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d331_ok : checkDesubTree certSigmaS10Tbl lst_718 (A0.setP 0 2) d331 = true := rfl
private def d330_l2 : List DesubTree := d331 :: d330_tl
private theorem d330_l2_ok : checkDesubChildren certSigmaS10Tbl lst_718 A0 0 F 2 d330_l2 = true := checkDesubChildren_cons_of d331_ok d330_tl_ok
private def d332 : DesubTree := (DR 0)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl lst_718 (A0.setP 0 1) d332 = true := rfl
private def d330_l1 : List DesubTree := d332 :: d330_l2
private theorem d330_l1_ok : checkDesubChildren certSigmaS10Tbl lst_718 A0 0 F 1 d330_l1 = true := checkDesubChildren_cons_of d332_ok d330_l2_ok
private def d333 : DesubTree := (DR 0)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl lst_718 (A0.setP 0 0) d333 = true := rfl
private def d330_l0 : List DesubTree := d333 :: d330_l1
private theorem d330_l0_ok : checkDesubChildren certSigmaS10Tbl lst_718 A0 0 F 0 d330_l0 = true := checkDesubChildren_cons_of d333_ok d330_l1_ok
private def d330 : DesubTree := BP 0 d330_l0
private theorem d330_ok : checkDesubTree certSigmaS10Tbl lst_718 A0 d330 = true := checkDesubTree_branchP_of rfl d330_l0_ok
private def t334 : ShortTree := (SN none (SN (some (DF 2)) (PL 0 0) (PL 2 1)) (PL 2 1))
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_718 0 T [] t334 = true := rfl
private theorem st_718_ok : ∃ st mv, certSigmaS10Tbl.get 718 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_718) (mv := MF 0 T (LD d330) t334) rfl (checkSigmaMove_freeze_of rfl d330_ok t334_ok)

private def st_719 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T]] [] [T])] 0)
private def lst_719 : SState := ⟨st_719.frags, setBit4 st_719.lmask 0⟩
private def d335_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d335_tl_ok : checkDesubChildren certSigmaS10Tbl lst_719 A0 0 F 3 d335_tl = true := rfl
private def d336 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d336_ok : checkDesubTree certSigmaS10Tbl lst_719 (A0.setP 0 2) d336 = true := rfl
private def d335_l2 : List DesubTree := d336 :: d335_tl
private theorem d335_l2_ok : checkDesubChildren certSigmaS10Tbl lst_719 A0 0 F 2 d335_l2 = true := checkDesubChildren_cons_of d336_ok d335_tl_ok
private def d337 : DesubTree := (DR 0)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl lst_719 (A0.setP 0 1) d337 = true := rfl
private def d335_l1 : List DesubTree := d337 :: d335_l2
private theorem d335_l1_ok : checkDesubChildren certSigmaS10Tbl lst_719 A0 0 F 1 d335_l1 = true := checkDesubChildren_cons_of d337_ok d335_l2_ok
private def d338 : DesubTree := (DR 0)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl lst_719 (A0.setP 0 0) d338 = true := rfl
private def d335_l0 : List DesubTree := d338 :: d335_l1
private theorem d335_l0_ok : checkDesubChildren certSigmaS10Tbl lst_719 A0 0 F 0 d335_l0 = true := checkDesubChildren_cons_of d338_ok d335_l1_ok
private def d335 : DesubTree := BP 0 d335_l0
private theorem d335_ok : checkDesubTree certSigmaS10Tbl lst_719 A0 d335 = true := checkDesubTree_branchP_of rfl d335_l0_ok
private def t339 : ShortTree := (SN none (SN (some (DF 2)) (PL 0 0) (PL 2 1)) (PL 2 1))
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_719 0 T [] t339 = true := rfl
private theorem st_719_ok : ∃ st mv, certSigmaS10Tbl.get 719 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_719) (mv := MF 0 T (LD d335) t339) rfl (checkSigmaMove_freeze_of rfl d335_ok t339_ok)

private def st_720 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 0)
private def t341 : ShortTree := (PL 0 0)
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_720 0 T [F] t341 = true := rfl
private def h343 : HereWit := (DF 2)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_720 0 [T] h343 = true := rfl
private def h345 : HereWit := (DF 0)
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_720 0 [T,F] h345 = true := rfl
private def h347 : HereWit := (DF 0)
private theorem h347_ok : checkHereWit certSigmaS10Tbl st_720 0 [T,F,F] h347 = true := rfl
private def t348 : ShortTree := PF
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,F,F,F] t348 = true := rfl
private def h350 : HereWit := (HS (SW 1392 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_720 0 [T,F,F,T] h350 = true := rfl
private def t351 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1393 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PL 2 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,F,F,T,F] t351 = true := rfl
private def t352 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,F,F,T,T] t352 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,F,F,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,F,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t353 : ShortTree := (PL 2 2)
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,F,T] t353 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t353
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,F] t344 = true := checkShortTree_node_of h345_ok t346_ok t353_ok
private def t354 : ShortTree := (PL 2 2)
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T,T] t354 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t354
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_720 0 T [T] t342 = true := checkShortTree_node_of h343_ok t344_ok t354_ok
private def t340 : ShortTree := SN none t341 t342
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_720 0 T [] t340 = true := checkShortTree_node_of rfl t341_ok t342_ok
private theorem st_720_ok : ∃ st mv, certSigmaS10Tbl.get 720 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_720) (mv := MF 0 T (LS (SW 1391 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t340) rfl (checkSigmaMove_freeze_of rfl rfl t340_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 721 sl19 = true := rfl

private def st_722 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 0)
private def t356 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1395 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_722 0 T [F] t356 = true := rfl
private def h358 : HereWit := (DF 0)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_722 0 [T] h358 = true := rfl
private def h360 : HereWit := (HS (SW 1396 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h360_ok : checkHereWit certSigmaS10Tbl st_722 0 [T,F] h360 = true := rfl
private def h362 : HereWit := (DF 0)
private theorem h362_ok : checkHereWit certSigmaS10Tbl st_722 0 [T,F,F] h362 = true := rfl
private def t363 : ShortTree := PF
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,F,F,F] t363 = true := rfl
private def h365 : HereWit := (HS (SW 1397 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_722 0 [T,F,F,T] h365 = true := rfl
private def t366 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)))
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,F,F,T,F] t366 = true := rfl
private def t367 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 2 2))) PF) PF)) PF) PF)
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,F,F,T,T] t367 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,F,F,T] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t361 : ShortTree := SN (some h362) t363 t364
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,F,F] t361 = true := checkShortTree_node_of h362_ok t363_ok t364_ok
private def t368 : ShortTree := (PL 0 0)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,F,T] t368 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t368
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t368_ok
private def t369 : ShortTree := (PL 0 0)
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T,T] t369 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t369
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_722 0 T [T] t357 = true := checkShortTree_node_of h358_ok t359_ok t369_ok
private def t355 : ShortTree := SN none t356 t357
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_722 0 T [] t355 = true := checkShortTree_node_of rfl t356_ok t357_ok
private theorem st_722_ok : ∃ st mv, certSigmaS10Tbl.get 722 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_722) (mv := MF 0 T (LS (SW 1394 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t355) rfl (checkSigmaMove_freeze_of rfl rfl t355_ok)

private def sl20 : List SigmaMove := [
  (MF 2 T (LS (SW 1398 2 0 1 0 [9,7,8,0,3,1,2,4,6,5])) (SN none (SN (some (DF 9)) (PL 3 1) (PL 9 1)) (PL 9 1))),
  (MF 2 T (LS (SW 1399 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (DF 9)) (PL 3 1) (PL 9 1)) (PL 9 1))),
  (MF 1 T (LS (SW 1400 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (SN none (SN (some (DF 5)) (PL 2 1) (PL 5 1)) (PL 5 1))),
  (MF 2 T (LS (SW 1401 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 9)) (PL 5 1) (PL 9 1)) (PL 9 1))),
  (MF 1 T (LS (SW 1402 1 0 2 0 [4,3,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 1)) (PL 4 1)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 723 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 T (LS (SW 1403 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 1)) (PL 2 2) (PL 1 1)) (PL 1 1)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 728 sl21 = true := rfl

private def st_729 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,1] [[T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 0)
private def h372 : HereWit := (DF 1)
private theorem h372_ok : checkHereWit certSigmaS10Tbl st_729 0 [F] h372 = true := rfl
private def h374 : HereWit := (HS (SW 1405 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_729 0 [F,F] h374 = true := rfl
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,F,F] t375 = true := rfl
private def h377 : HereWit := (DF 0)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_729 0 [F,F,T] h377 = true := rfl
private def h379 : HereWit := (HS (SW 1406 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_729 0 [F,F,T,F] h379 = true := rfl
private def t380 : ShortTree := (SN (some (HS (SW 1407 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,F,T,F,F] t380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,F,T,F,T] t381 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,F,T,F] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t382 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,F,T,T] t382 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t382
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t382_ok
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t383 : ShortTree := (PL 1 1)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F,T] t383 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t383
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_729 0 T [F] t371 = true := checkShortTree_node_of h372_ok t373_ok t383_ok
private def t384 : ShortTree := (PL 1 1)
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_729 0 T [T] t384 = true := rfl
private def t370 : ShortTree := SN none t371 t384
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_729 0 T [] t370 = true := checkShortTree_node_of rfl t371_ok t384_ok
private theorem st_729_ok : ∃ st mv, certSigmaS10Tbl.get 729 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_729) (mv := MF 0 T (LS (SW 1404 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t370) rfl (checkSigmaMove_freeze_of rfl rfl t370_ok)

private def st_730 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,T] [T,T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2] [] [T,T] [T,T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,T]] [T] [T])] 0)
private def h387 : HereWit := (DF 0)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_730 0 [F] h387 = true := rfl
private def h389 : HereWit := (HS (SW 1409 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_730 0 [F,F] h389 = true := rfl
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,F,F] t390 = true := rfl
private def h392 : HereWit := (DF 0)
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_730 0 [F,F,T] h392 = true := rfl
private def h394 : HereWit := (HS (SW 1410 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h394_ok : checkHereWit certSigmaS10Tbl st_730 0 [F,F,T,F] h394 = true := rfl
private def t395 : ShortTree := (SN (some (HS (SW 1411 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,F,T,F,F] t395 = true := rfl
private def t396 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,F,T,F,T] t396 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,F,T,F] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t397 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,F,T,T] t397 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t397
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,F,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t397_ok
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,F] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t398 : ShortTree := (PL 0 0)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F,T] t398 = true := rfl
private def t386 : ShortTree := SN (some h387) t388 t398
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_730 0 T [F] t386 = true := checkShortTree_node_of h387_ok t388_ok t398_ok
private def t399 : ShortTree := (PL 0 0)
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_730 0 T [T] t399 = true := rfl
private def t385 : ShortTree := SN none t386 t399
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_730 0 T [] t385 = true := checkShortTree_node_of rfl t386_ok t399_ok
private theorem st_730_ok : ∃ st mv, certSigmaS10Tbl.get 730 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_730) (mv := MF 0 T (LS (SW 1408 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t385) rfl (checkSigmaMove_freeze_of rfl rfl t385_ok)

private def st_731 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t401 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 2)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_731 0 T [F] t401 = true := rfl
private def h403 : HereWit := (DF 1)
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_731 0 [T] h403 = true := rfl
private def h405 : HereWit := (DF 1)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_731 0 [T,F] h405 = true := rfl
private def h407 : HereWit := (DF 0)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_731 0 [T,F,F] h407 = true := rfl
private def t408 : ShortTree := PF
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,F,F,F] t408 = true := rfl
private def h410 : HereWit := (DF 2)
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_731 0 [T,F,F,T] h410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 1 0) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,F,F,T,F] t411 = true := rfl
private def t412 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,F,F,T,T] t412 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,F,F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,F,F] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t413 : ShortTree := (PL 1 0)
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,F,T] t413 = true := rfl
private def t404 : ShortTree := SN (some h405) t406 t413
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t413_ok
private def t414 : ShortTree := (PL 1 0)
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T,T] t414 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t414
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_731 0 T [T] t402 = true := checkShortTree_node_of h403_ok t404_ok t414_ok
private def t400 : ShortTree := SN none t401 t402
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_731 0 T [] t400 = true := checkShortTree_node_of rfl t401_ok t402_ok
private theorem st_731_ok : ∃ st mv, certSigmaS10Tbl.get 731 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_731) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) t400) rfl (checkSigmaMove_freeze_of rfl rfl t400_ok)

private def st_732 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T] [T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [T] [T]),(SF [1,1] [[F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t416 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_732 0 T [F] t416 = true := rfl
private def h418 : HereWit := (DF 1)
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_732 0 [T] h418 = true := rfl
private def h420 : HereWit := (DF 1)
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_732 0 [T,F] h420 = true := rfl
private def h422 : HereWit := (DF 0)
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_732 0 [T,F,F] h422 = true := rfl
private def t423 : ShortTree := PF
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,F,F,F] t423 = true := rfl
private def h425 : HereWit := (DF 2)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_732 0 [T,F,F,T] h425 = true := rfl
private def t426 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 1 0) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,F,F,T,F] t426 = true := rfl
private def t427 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,F,F,T,T] t427 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,F,F,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,F,F] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t428 : ShortTree := (PL 1 0)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,F,T] t428 = true := rfl
private def t419 : ShortTree := SN (some h420) t421 t428
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,F] t419 = true := checkShortTree_node_of h420_ok t421_ok t428_ok
private def t429 : ShortTree := (PL 1 0)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T,T] t429 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t429
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_732 0 T [T] t417 = true := checkShortTree_node_of h418_ok t419_ok t429_ok
private def t415 : ShortTree := SN none t416 t417
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_732 0 T [] t415 = true := checkShortTree_node_of rfl t416_ok t417_ok
private theorem st_732_ok : ∃ st mv, certSigmaS10Tbl.get 732 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_732) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) t415) rfl (checkSigmaMove_freeze_of rfl rfl t415_ok)

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 733 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 734 sl23 = true := rfl

private def st_735 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T] [T]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def lst_735 : SState := ⟨st_735.frags, setBit4 st_735.lmask 1⟩
private def d430_tl : List DesubTree := [(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d430_tl_ok : checkDesubChildren certSigmaS10Tbl lst_735 A0 1 T 2 d430_tl = true := rfl
private def d431 : DesubTree := (BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)])
private theorem d431_ok : checkDesubTree certSigmaS10Tbl lst_735 (A0.setS 1 1) d431 = true := rfl
private def d430_l1 : List DesubTree := d431 :: d430_tl
private theorem d430_l1_ok : checkDesubChildren certSigmaS10Tbl lst_735 A0 1 T 1 d430_l1 = true := checkDesubChildren_cons_of d431_ok d430_tl_ok
private def d432 : DesubTree := (BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)])
private theorem d432_ok : checkDesubTree certSigmaS10Tbl lst_735 (A0.setS 1 0) d432 = true := rfl
private def d430_l0 : List DesubTree := d432 :: d430_l1
private theorem d430_l0_ok : checkDesubChildren certSigmaS10Tbl lst_735 A0 1 T 0 d430_l0 = true := checkDesubChildren_cons_of d432_ok d430_l1_ok
private def d430 : DesubTree := BS 1 d430_l0
private theorem d430_ok : checkDesubTree certSigmaS10Tbl lst_735 A0 d430 = true := checkDesubTree_branchS_of rfl d430_l0_ok
private def t434 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 7)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 6)) (PL 4 0) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_735 1 T [F] t434 = true := rfl
private def h436 : HereWit := (DF 4)
private theorem h436_ok : checkHereWit certSigmaS10Tbl st_735 1 [T] h436 = true := rfl
private def h438 : HereWit := (DF 4)
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_735 1 [T,F] h438 = true := rfl
private def h440 : HereWit := (DF 6)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_735 1 [T,F,F] h440 = true := rfl
private def t441 : ShortTree := PF
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,F,F,F] t441 = true := rfl
private def h443 : HereWit := (DF 6)
private theorem h443_ok : checkHereWit certSigmaS10Tbl st_735 1 [T,F,F,T] h443 = true := rfl
private def t444 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,F,F,T,F] t444 = true := rfl
private def t445 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SL (DF 6)) (PL 6 1))) PF) PF)) PF) PF)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,F,F,T,T] t445 = true := rfl
private def t442 : ShortTree := SN (some h443) t444 t445
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,F,F,T] t442 = true := checkShortTree_node_of h443_ok t444_ok t445_ok
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,F,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t446 : ShortTree := (PL 4 0)
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,F,T] t446 = true := rfl
private def t437 : ShortTree := SN (some h438) t439 t446
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,F] t437 = true := checkShortTree_node_of h438_ok t439_ok t446_ok
private def t447 : ShortTree := (PL 4 0)
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T,T] t447 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t447
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_735 1 T [T] t435 = true := checkShortTree_node_of h436_ok t437_ok t447_ok
private def t433 : ShortTree := SN none t434 t435
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_735 1 T [] t433 = true := checkShortTree_node_of rfl t434_ok t435_ok
private theorem st_735_ok : ∃ st mv, certSigmaS10Tbl.get 735 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_735) (mv := MF 1 T (LD d430) t433) rfl (checkSigmaMove_freeze_of rfl d430_ok t433_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 736 sl24 = true := rfl

private def st_737 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F] [F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F]] [F] [])] 0)
private def t449 : ShortTree := (PR 1 1)
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_737 0 F [F] t449 = true := rfl
private def h451 : HereWit := (HS (SW 1413 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_737 0 [T] h451 = true := rfl
private def h453 : HereWit := (DF 0)
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_737 0 [F,T] h453 = true := rfl
private def t454 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1414 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1415 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 0)) PF)) PF))) (PR 1 1)) PF)))
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_737 0 F [F,F,T] t454 = true := rfl
private def t455 : ShortTree := (PR 0 0)
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_737 0 F [T,F,T] t455 = true := rfl
private def t452 : ShortTree := SN (some h453) t454 t455
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_737 0 F [F,T] t452 = true := checkShortTree_node_of h453_ok t454_ok t455_ok
private def h457 : HereWit := (HS (SW 1416 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h457_ok : checkHereWit certSigmaS10Tbl st_737 0 [T,T] h457 = true := rfl
private def h459 : HereWit := (DF 0)
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_737 0 [F,T,T] h459 = true := rfl
private def h461 : HereWit := (DF 0)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_737 0 [F,F,T,T] h461 = true := rfl
private def t462 : ShortTree := PF
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_737 0 F [F,F,F,T,T] t462 = true := rfl
private def t463 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF))
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_737 0 F [T,F,F,T,T] t463 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_737 0 F [F,F,T,T] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t464 : ShortTree := (SN (some (HS (SW 1417 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_737 0 F [T,F,T,T] t464 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t464
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_737 0 F [F,T,T] t458 = true := checkShortTree_node_of h459_ok t460_ok t464_ok
private def t465 : ShortTree := PF
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_737 0 F [T,T,T] t465 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t465
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_737 0 F [T,T] t456 = true := checkShortTree_node_of h457_ok t458_ok t465_ok
private def t450 : ShortTree := SN (some h451) t452 t456
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_737 0 F [T] t450 = true := checkShortTree_node_of h451_ok t452_ok t456_ok
private def t448 : ShortTree := SN none t449 t450
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_737 0 F [] t448 = true := checkShortTree_node_of rfl t449_ok t450_ok
private theorem st_737_ok : ∃ st mv, certSigmaS10Tbl.get 737 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_737) (mv := MF 0 F (LS (SW 1412 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t448) rfl (checkSigmaMove_freeze_of rfl rfl t448_ok)

private def sl25 : List SigmaMove := [
  (MF 0 F (LS (SW 1418 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1419 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1420 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SN (some (DF 0)) (PR 3 1) (PR 1 1)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 738 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 F (LS (SW 1421 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1422 1 2 0 0 [2,0,3,4,5,1,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1423 1 2 0 0 [2,0,3,4,5,1,6,7]))) (SN (some (DF 0)) (PR 3 1) (PR 1 1)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 739 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 F (LS (SW 1424 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1425 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1426 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 740 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 F (LS (SW 1427 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1428 1 2 0 0 [1,0,2,3,4,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1429 1 2 0 0 [1,0,2,3,4,6,7,5]))) (SN (some (DF 0)) (PR 7 2) (PR 1 1)) PF))) (PR 0 0)) (PR 7 2))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 741 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 F (LS (SW 1430 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 1 1) (SN (some (HS (SW 1431 1 2 0 0 [1,0,2,3,4,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1432 1 2 0 0 [1,0,2,3,4,6,7,5]))) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 742 sl29 = true := rfl

private def st_743 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 0)
private def t467 : ShortTree := (SN (some (HS (SW 1434 0 2 0 0 [0,3,1,2,5,4,6,7]))) (PR 1 2) (SN (some (DF 6)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (HS (SW 1435 0 2 0 0 [0,3,1,2,5,4,6,7]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 6 1) (PR 1 2)) PF))) PF) (PR 6 1)))
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_743 1 F [F] t467 = true := rfl
private def h469 : HereWit := (DF 5)
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_743 1 [T] h469 = true := rfl
private def h471 : HereWit := (DF 1)
private theorem h471_ok : checkHereWit certSigmaS10Tbl st_743 1 [F,T] h471 = true := rfl
private def h473 : HereWit := (DF 5)
private theorem h473_ok : checkHereWit certSigmaS10Tbl st_743 1 [F,F,T] h473 = true := rfl
private def t474 : ShortTree := PF
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_743 1 F [F,F,F,T] t474 = true := rfl
private def h476 : HereWit := (HS (SW 1436 0 2 0 0 [0,3,1,2,5,4,6,7]))
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_743 1 [T,F,F,T] h476 = true := rfl
private def t477 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 5)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 5)) PF (SN (some (HS (SW 1437 0 2 0 0 [0,3,1,2,5,4,6,7]))) (PR 6 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_743 1 F [F,T,F,F,T] t477 = true := rfl
private def t478 : ShortTree := (SN (some (DF 1)) (SN (some (DF 5)) (PR 5 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 5)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 3)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_743 1 F [T,T,F,F,T] t478 = true := rfl
private def t475 : ShortTree := SN (some h476) t477 t478
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_743 1 F [T,F,F,T] t475 = true := checkShortTree_node_of h476_ok t477_ok t478_ok
private def t472 : ShortTree := SN (some h473) t474 t475
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_743 1 F [F,F,T] t472 = true := checkShortTree_node_of h473_ok t474_ok t475_ok
private def t479 : ShortTree := (PR 1 2)
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_743 1 F [T,F,T] t479 = true := rfl
private def t470 : ShortTree := SN (some h471) t472 t479
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_743 1 F [F,T] t470 = true := checkShortTree_node_of h471_ok t472_ok t479_ok
private def t480 : ShortTree := (PR 5 1)
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_743 1 F [T,T] t480 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t480
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_743 1 F [T] t468 = true := checkShortTree_node_of h469_ok t470_ok t480_ok
private def t466 : ShortTree := SN none t467 t468
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_743 1 F [] t466 = true := checkShortTree_node_of rfl t467_ok t468_ok
private theorem st_743_ok : ∃ st mv, certSigmaS10Tbl.get 743 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_743) (mv := MF 1 F (LS (SW 1433 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) t466) rfl (checkSigmaMove_freeze_of rfl rfl t466_ok)

private def st_744 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 0)
private def t482 : ShortTree := (SN (some (HS (SW 1439 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1440 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1)))
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_744 0 F [F] t482 = true := rfl
private def h484 : HereWit := (DF 1)
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_744 0 [T] h484 = true := rfl
private def h486 : HereWit := (DF 0)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_744 0 [F,T] h486 = true := rfl
private def h488 : HereWit := (DF 1)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_744 0 [F,F,T] h488 = true := rfl
private def t489 : ShortTree := PF
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_744 0 F [F,F,F,T] t489 = true := rfl
private def h491 : HereWit := (HS (SW 1441 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h491_ok : checkHereWit certSigmaS10Tbl st_744 0 [T,F,F,T] h491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (HS (SW 1442 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 2 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_744 0 F [F,T,F,F,T] t492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_744 0 F [T,T,F,F,T] t493 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_744 0 F [T,F,F,T] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_744 0 F [F,F,T] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t494 : ShortTree := (PR 0 0)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_744 0 F [T,F,T] t494 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t494
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_744 0 F [F,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t494_ok
private def t495 : ShortTree := (PR 1 1)
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_744 0 F [T,T] t495 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t495
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_744 0 F [T] t483 = true := checkShortTree_node_of h484_ok t485_ok t495_ok
private def t481 : ShortTree := SN none t482 t483
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_744 0 F [] t481 = true := checkShortTree_node_of rfl t482_ok t483_ok
private theorem st_744_ok : ∃ st mv, certSigmaS10Tbl.get 744 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_744) (mv := MF 0 F (LS (SW 1438 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t481) rfl (checkSigmaMove_freeze_of rfl rfl t481_ok)

private def sl30 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 2)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 745 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 2)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 746 sl31 = true := rfl

private def st_747 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t496 : ShortTree := (SN none (PL 0 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 2 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_747 0 T [] t496 = true := rfl
private theorem st_747_ok : ∃ st mv, certSigmaS10Tbl.get 747 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_747) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) t496) rfl (checkSigmaMove_freeze_of rfl rfl t496_ok)

private def st_748 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t497 : ShortTree := (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 2 1))
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_748 0 F [] t497 = true := rfl
private theorem st_748_ok : ∃ st mv, certSigmaS10Tbl.get 748 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_748) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t497) rfl (checkSigmaMove_freeze_of rfl rfl t497_ok)

private def sl32 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 749 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 750 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 751 sl34 = true := rfl

private def st_752 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1] [] [T,T] [T]),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t498 : ShortTree := (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 3 1))
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_752 0 F [] t498 = true := rfl
private theorem st_752_ok : ∃ st mv, certSigmaS10Tbl.get 752 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_752) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t498) rfl (checkSigmaMove_freeze_of rfl rfl t498_ok)

private def sl35 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 4),(DL 5)])) (SN none (PL 4 0) (SN (some (DF 7)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 5 0) (PL 4 0)) (PL 4 0))) PF) PF))))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 753 sl35 = true := rfl

private def st_754 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F] [T]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t499 : ShortTree := (SN none (SN (some (DF 5)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 0) (PR 3 2)) PF))) PF) (PR 5 0))) (PR 7 1))
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_754 1 F [] t499 = true := rfl
private theorem st_754_ok : ∃ st mv, certSigmaS10Tbl.get 754 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_754) (mv := MF 1 F (LD (BS 1 [(BP 1 [(DR 5),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 5),(DR 5),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) t499) rfl (checkSigmaMove_freeze_of rfl rfl t499_ok)

private def sl36 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 2)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 755 sl36 = true := rfl

private def st_756 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t500 : ShortTree := (SN none (SN (some (DF 5)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (PR 3 2) (PR 4 0)) PF))) PF) (PR 3 2))) (PR 7 1))
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_756 1 F [] t500 = true := rfl
private theorem st_756_ok : ∃ st mv, certSigmaS10Tbl.get 756 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_756) (mv := MF 1 F (LD (BS 1 [(BP 1 [(DR 5),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 5),(DR 5),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) t500) rfl (checkSigmaMove_freeze_of rfl rfl t500_ok)

private def sl37 : List SigmaMove := [
  (MF 0 F (LS (SW 1443 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1444 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 3 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 757 sl37 = true := rfl

private def sl38 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 5),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4),(DR 4)])) (SN none (PR 4 0) (PR 7 1)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 760 sl38 = true := rfl

private def st_761 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 0)
private def t502 : ShortTree := (SN (some (DF 2)) (PR 2 1) (PR 1 1))
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_761 0 F [F] t502 = true := rfl
private def h504 : HereWit := (DF 1)
private theorem h504_ok : checkHereWit certSigmaS10Tbl st_761 0 [T] h504 = true := rfl
private def h506 : HereWit := (HS (SW 1446 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_761 0 [F,T] h506 = true := rfl
private def h508 : HereWit := (DF 0)
private theorem h508_ok : checkHereWit certSigmaS10Tbl st_761 0 [F,F,T] h508 = true := rfl
private def t509 : ShortTree := PF
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_761 0 F [F,F,F,T] t509 = true := rfl
private def h511 : HereWit := (DF 0)
private theorem h511_ok : checkHereWit certSigmaS10Tbl st_761 0 [T,F,F,T] h511 = true := rfl
private def t512 : ShortTree := (SN (some (HS (SW 1447 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 1)))) PF) PF))) PF)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_761 0 F [F,T,F,F,T] t512 = true := rfl
private def t513 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_761 0 F [T,T,F,F,T] t513 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t513
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_761 0 F [T,F,F,T] t510 = true := checkShortTree_node_of h511_ok t512_ok t513_ok
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_761 0 F [F,F,T] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t514 : ShortTree := (PR 2 1)
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_761 0 F [T,F,T] t514 = true := rfl
private def t505 : ShortTree := SN (some h506) t507 t514
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_761 0 F [F,T] t505 = true := checkShortTree_node_of h506_ok t507_ok t514_ok
private def t515 : ShortTree := (PR 0 0)
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_761 0 F [T,T] t515 = true := rfl
private def t503 : ShortTree := SN (some h504) t505 t515
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_761 0 F [T] t503 = true := checkShortTree_node_of h504_ok t505_ok t515_ok
private def t501 : ShortTree := SN none t502 t503
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_761 0 F [] t501 = true := checkShortTree_node_of rfl t502_ok t503_ok
private theorem st_761_ok : ∃ st mv, certSigmaS10Tbl.get 761 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_761) (mv := MF 0 F (LS (SW 1445 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t501) rfl (checkSigmaMove_freeze_of rfl rfl t501_ok)

private def st_762 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 0)
private def t517 : ShortTree := (SN (some (DF 2)) (PR 2 1) (PR 1 1))
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_762 0 F [F] t517 = true := rfl
private def h519 : HereWit := (DF 1)
private theorem h519_ok : checkHereWit certSigmaS10Tbl st_762 0 [T] h519 = true := rfl
private def h521 : HereWit := (HS (SW 1449 1 2 0 0 [0,2,3,4,1,5,7,6]))
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_762 0 [F,T] h521 = true := rfl
private def h523 : HereWit := (DF 0)
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_762 0 [F,F,T] h523 = true := rfl
private def t524 : ShortTree := PF
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_762 0 F [F,F,F,T] t524 = true := rfl
private def h526 : HereWit := (DF 0)
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_762 0 [T,F,F,T] h526 = true := rfl
private def t527 : ShortTree := (SN (some (HS (SW 1450 1 2 0 0 [0,2,3,4,1,5,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 1)))) PF) PF))) PF)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_762 0 F [F,T,F,F,T] t527 = true := rfl
private def t528 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_762 0 F [T,T,F,F,T] t528 = true := rfl
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_762 0 F [T,F,F,T] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t522 : ShortTree := SN (some h523) t524 t525
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_762 0 F [F,F,T] t522 = true := checkShortTree_node_of h523_ok t524_ok t525_ok
private def t529 : ShortTree := (PR 2 1)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_762 0 F [T,F,T] t529 = true := rfl
private def t520 : ShortTree := SN (some h521) t522 t529
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_762 0 F [F,T] t520 = true := checkShortTree_node_of h521_ok t522_ok t529_ok
private def t530 : ShortTree := (PR 0 0)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_762 0 F [T,T] t530 = true := rfl
private def t518 : ShortTree := SN (some h519) t520 t530
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_762 0 F [T] t518 = true := checkShortTree_node_of h519_ok t520_ok t530_ok
private def t516 : ShortTree := SN none t517 t518
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_762 0 F [] t516 = true := checkShortTree_node_of rfl t517_ok t518_ok
private theorem st_762_ok : ∃ st mv, certSigmaS10Tbl.get 762 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_762) (mv := MF 0 F (LS (SW 1448 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t516) rfl (checkSigmaMove_freeze_of rfl rfl t516_ok)

private def sl39 : List SigmaMove := [
  (MF 2 F (LS (SW 1451 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (HS (SW 1452 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 7 0) (PR 3 2)) PF))) PF) (PR 7 0))) (PR 9 1)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 763 sl39 = true := rfl

private def sl40 : List SigmaMove := [
  (MF 2 F (LS (SW 1453 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 6)) (SN (some (DF 3)) (SN (some (HS (SW 1454 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 6 2) (PR 3 2)) PF))) PF) (PR 6 2))) (PR 9 1)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 764 sl40 = true := rfl

private def sl41 : List SigmaMove := [
  (MF 2 F (LS (SW 1455 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (DF 6)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (HS (SW 1456 0 1 0 0 [0,6,1,2,3,7,4,5]))) PF (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (PR 6 0) (PR 5 2)) PF))) PF) (PR 6 0))) (PR 9 1)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 765 sl41 = true := rfl

private def sl42 : List SigmaMove := [
  (MF 2 F (LS (SW 1457 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (DF 6)) (PR 7 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HS (SW 1458 0 1 0 0 [0,6,1,2,7,3,4,5]))) PF (SN (some (DF 6)) (PR 7 1) (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (PR 7 1)) PF))) PF) (PR 5 2))) (PR 9 1)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS10Tbl 766 sl42 = true := rfl

private def sl43 : List SigmaMove := [
  (MF 1 F (LS (SW 1459 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (SN none (SN (some (DF 3)) (PR 1 2) (SN (some (DF 3)) (SN (some (DF 1)) (SN (some (HS (SW 1460 0 2 0 0 [0,3,1,2,4,5,6,7]))) PF (SN (some (DF 3)) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 3 0) (PR 1 2)) PF))) PF) (PR 3 0))) (PR 5 1)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS10Tbl 767 sl43 = true := rfl

private def st_768 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T] [T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 0)
private def h533 : HereWit := (DF 0)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_768 0 [F] h533 = true := rfl
private def h535 : HereWit := (HS (SW 1462 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_768 0 [F,F] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,F,F] t536 = true := rfl
private def h538 : HereWit := (DF 1)
private theorem h538_ok : checkHereWit certSigmaS10Tbl st_768 0 [F,F,T] h538 = true := rfl
private def h540 : HereWit := (HS (SW 1463 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_768 0 [F,F,T,F] h540 = true := rfl
private def t541 : ShortTree := (SN (some (HS (SW 1464 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF) PF)))
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,F,T,F,F] t541 = true := rfl
private def t542 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF))
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,F,T,F,T] t542 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,F,T,F] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t543 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (DF 1))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,F,T,T] t543 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t543
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,F,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t543_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t544 : ShortTree := (PL 0 0)
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F,T] t544 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t544
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_768 0 T [F] t532 = true := checkShortTree_node_of h533_ok t534_ok t544_ok
private def t545 : ShortTree := (PL 0 0)
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_768 0 T [T] t545 = true := rfl
private def t531 : ShortTree := SN none t532 t545
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_768 0 T [] t531 = true := checkShortTree_node_of rfl t532_ok t545_ok
private theorem st_768_ok : ∃ st mv, certSigmaS10Tbl.get 768 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_768) (mv := MF 0 T (LS (SW 1461 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t531) rfl (checkSigmaMove_freeze_of rfl rfl t531_ok)

private def st_769 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F] [T]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def lst_769 : SState := ⟨st_769.frags, setBit4 st_769.lmask 1⟩
private def d546_tl : List DesubTree := [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4)]
private theorem d546_tl_ok : checkDesubChildren certSigmaS10Tbl lst_769 A0 1 T 2 d546_tl = true := rfl
private def d547 : DesubTree := (DL 4)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl lst_769 (A0.setS 1 1) d547 = true := rfl
private def d546_l1 : List DesubTree := d547 :: d546_tl
private theorem d546_l1_ok : checkDesubChildren certSigmaS10Tbl lst_769 A0 1 T 1 d546_l1 = true := checkDesubChildren_cons_of d547_ok d546_tl_ok
private def d548 : DesubTree := (DL 4)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl lst_769 (A0.setS 1 0) d548 = true := rfl
private def d546_l0 : List DesubTree := d548 :: d546_l1
private theorem d546_l0_ok : checkDesubChildren certSigmaS10Tbl lst_769 A0 1 T 0 d546_l0 = true := checkDesubChildren_cons_of d548_ok d546_l1_ok
private def d546 : DesubTree := BS 1 d546_l0
private theorem d546_ok : checkDesubTree certSigmaS10Tbl lst_769 A0 d546 = true := checkDesubTree_branchS_of rfl d546_l0_ok
private def t549 : ShortTree := (SN none (PL 6 1) (SN (some (DF 7)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 6)) (PL 4 0) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_769 1 T [] t549 = true := rfl
private theorem st_769_ok : ∃ st mv, certSigmaS10Tbl.get 769 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_769) (mv := MF 1 T (LD d546) t549) rfl (checkSigmaMove_freeze_of rfl d546_ok t549_ok)

private def st_770 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F] [T]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t550 : ShortTree := (SN none (SN (some (DF 4)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 4 0) (PR 3 2)) PF))) PF) (PR 4 0))) (PR 7 1))
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_770 1 F [] t550 = true := rfl
private theorem st_770_ok : ∃ st mv, certSigmaS10Tbl.get 770 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_770) (mv := MF 1 F (LD (BS 1 [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) t550) rfl (checkSigmaMove_freeze_of rfl rfl t550_ok)

private def st_771 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def lst_771 : SState := ⟨st_771.frags, setBit4 st_771.lmask 1⟩
private def d551_tl : List DesubTree := [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4)]
private theorem d551_tl_ok : checkDesubChildren certSigmaS10Tbl lst_771 A0 1 T 2 d551_tl = true := rfl
private def d552 : DesubTree := (DL 4)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl lst_771 (A0.setS 1 1) d552 = true := rfl
private def d551_l1 : List DesubTree := d552 :: d551_tl
private theorem d551_l1_ok : checkDesubChildren certSigmaS10Tbl lst_771 A0 1 T 1 d551_l1 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d553 : DesubTree := (DL 4)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl lst_771 (A0.setS 1 0) d553 = true := rfl
private def d551_l0 : List DesubTree := d553 :: d551_l1
private theorem d551_l0_ok : checkDesubChildren certSigmaS10Tbl lst_771 A0 1 T 0 d551_l0 = true := checkDesubChildren_cons_of d553_ok d551_l1_ok
private def d551 : DesubTree := BS 1 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS10Tbl lst_771 A0 d551 = true := checkDesubTree_branchS_of rfl d551_l0_ok
private def t554 : ShortTree := (SN none (PL 6 1) (SN (some (DF 7)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 6)) (PL 4 0) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_771 1 T [] t554 = true := rfl
private theorem st_771_ok : ∃ st mv, certSigmaS10Tbl.get 771 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_771) (mv := MF 1 T (LD d551) t554) rfl (checkSigmaMove_freeze_of rfl d551_ok t554_ok)

private def st_772 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t555 : ShortTree := (SN none (SN (some (DF 4)) (PR 6 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (DF 3)) (SN (some (DF 4)) (PR 3 2) (PR 6 1)) PF))) PF) (PR 3 2))) (PR 7 1))
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_772 1 F [] t555 = true := rfl
private theorem st_772_ok : ∃ st mv, certSigmaS10Tbl.get 772 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_772) (mv := MF 1 F (LD (BS 1 [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) t555) rfl (checkSigmaMove_freeze_of rfl rfl t555_ok)

private def sl44 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PR 6 1) (PR 7 1)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS10Tbl 773 sl44 = true := rfl

private def st_774 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F] [F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 0)
private def t557 : ShortTree := (PR 0 0)
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_774 0 F [F] t557 = true := rfl
private def h559 : HereWit := (HS (SW 1466 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h559_ok : checkHereWit certSigmaS10Tbl st_774 0 [T] h559 = true := rfl
private def h561 : HereWit := (DF 1)
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_774 0 [F,T] h561 = true := rfl
private def t562 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1467 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1468 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF)))
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_774 0 F [F,F,T] t562 = true := rfl
private def t563 : ShortTree := (PR 0 0)
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_774 0 F [T,F,T] t563 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t563
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_774 0 F [F,T] t560 = true := checkShortTree_node_of h561_ok t562_ok t563_ok
private def h565 : HereWit := (HS (SW 1469 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_774 0 [T,T] h565 = true := rfl
private def h567 : HereWit := (DF 1)
private theorem h567_ok : checkHereWit certSigmaS10Tbl st_774 0 [F,T,T] h567 = true := rfl
private def h569 : HereWit := (DF 0)
private theorem h569_ok : checkHereWit certSigmaS10Tbl st_774 0 [F,F,T,T] h569 = true := rfl
private def t570 : ShortTree := PF
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_774 0 F [F,F,F,T,T] t570 = true := rfl
private def h572 : HereWit := (HS (SW 1470 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_774 0 [T,F,F,T,T] h572 = true := rfl
private def t573 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_774 0 F [F,T,F,F,T,T] t573 = true := rfl
private def t574 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1471 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 1)) (SL (DF 1)))) PF) PF)) PF)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_774 0 F [T,T,F,F,T,T] t574 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t574
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_774 0 F [T,F,F,T,T] t571 = true := checkShortTree_node_of h572_ok t573_ok t574_ok
private def t568 : ShortTree := SN (some h569) t570 t571
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_774 0 F [F,F,T,T] t568 = true := checkShortTree_node_of h569_ok t570_ok t571_ok
private def t575 : ShortTree := (SN (some (HS (SW 1472 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_774 0 F [T,F,T,T] t575 = true := rfl
private def t566 : ShortTree := SN (some h567) t568 t575
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_774 0 F [F,T,T] t566 = true := checkShortTree_node_of h567_ok t568_ok t575_ok
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_774 0 F [T,T,T] t576 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t576
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_774 0 F [T,T] t564 = true := checkShortTree_node_of h565_ok t566_ok t576_ok
private def t558 : ShortTree := SN (some h559) t560 t564
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_774 0 F [T] t558 = true := checkShortTree_node_of h559_ok t560_ok t564_ok
private def t556 : ShortTree := SN none t557 t558
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_774 0 F [] t556 = true := checkShortTree_node_of rfl t557_ok t558_ok
private theorem st_774_ok : ∃ st mv, certSigmaS10Tbl.get 774 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_774) (mv := MF 0 F (LS (SW 1465 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t556) rfl (checkSigmaMove_freeze_of rfl rfl t556_ok)

private def st_775 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 0)
private def t578 : ShortTree := (PL 1 1)
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_775 0 T [F] t578 = true := rfl
private def h580 : HereWit := (HS (SW 1474 1 2 0 0 [2,0,3,4,5,1,7,6]))
private theorem h580_ok : checkHereWit certSigmaS10Tbl st_775 0 [T] h580 = true := rfl
private def h582 : HereWit := (DF 0)
private theorem h582_ok : checkHereWit certSigmaS10Tbl st_775 0 [T,F] h582 = true := rfl
private def h584 : HereWit := (DF 0)
private theorem h584_ok : checkHereWit certSigmaS10Tbl st_775 0 [T,F,F] h584 = true := rfl
private def t585 : ShortTree := PF
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,F,F,F] t585 = true := rfl
private def h587 : HereWit := (DF 0)
private theorem h587_ok : checkHereWit certSigmaS10Tbl st_775 0 [T,F,F,T] h587 = true := rfl
private def t588 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (HS (SW 1475 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,F,F,T,F] t588 = true := rfl
private def t589 : ShortTree := (SN (some (HS (SW 1476 1 2 0 0 [2,0,3,4,5,1,7,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,F,F,T,T] t589 = true := rfl
private def t586 : ShortTree := SN (some h587) t588 t589
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,F,F,T] t586 = true := checkShortTree_node_of h587_ok t588_ok t589_ok
private def t583 : ShortTree := SN (some h584) t585 t586
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,F,F] t583 = true := checkShortTree_node_of h584_ok t585_ok t586_ok
private def t590 : ShortTree := (PL 3 2)
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,F,T] t590 = true := rfl
private def t581 : ShortTree := SN (some h582) t583 t590
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,F] t581 = true := checkShortTree_node_of h582_ok t583_ok t590_ok
private def t591 : ShortTree := (PL 3 2)
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T,T] t591 = true := rfl
private def t579 : ShortTree := SN (some h580) t581 t591
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_775 0 T [T] t579 = true := checkShortTree_node_of h580_ok t581_ok t591_ok
private def t577 : ShortTree := SN none t578 t579
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_775 0 T [] t577 = true := checkShortTree_node_of rfl t578_ok t579_ok
private theorem st_775_ok : ∃ st mv, certSigmaS10Tbl.get 775 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_775) (mv := MF 0 T (LS (SW 1473 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t577) rfl (checkSigmaMove_freeze_of rfl rfl t577_ok)

private def st_776 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 0)
private def t593 : ShortTree := (PL 1 1)
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_776 0 T [F] t593 = true := rfl
private def h595 : HereWit := (HS (SW 1478 1 2 0 0 [2,0,3,4,5,1,6,7]))
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_776 0 [T] h595 = true := rfl
private def h597 : HereWit := (DF 0)
private theorem h597_ok : checkHereWit certSigmaS10Tbl st_776 0 [T,F] h597 = true := rfl
private def h599 : HereWit := (DF 0)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_776 0 [T,F,F] h599 = true := rfl
private def t600 : ShortTree := PF
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,F,F,F] t600 = true := rfl
private def h602 : HereWit := (DF 0)
private theorem h602_ok : checkHereWit certSigmaS10Tbl st_776 0 [T,F,F,T] h602 = true := rfl
private def t603 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (HS (SW 1479 1 2 0 0 [2,0,3,4,5,1,6,7]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,F,F,T,F] t603 = true := rfl
private def t604 : ShortTree := (SN (some (HS (SW 1480 1 2 0 0 [2,0,3,4,5,1,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,F,F,T,T] t604 = true := rfl
private def t601 : ShortTree := SN (some h602) t603 t604
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,F,F,T] t601 = true := checkShortTree_node_of h602_ok t603_ok t604_ok
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,F,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t605 : ShortTree := (PL 3 2)
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,F,T] t605 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t605
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,F] t596 = true := checkShortTree_node_of h597_ok t598_ok t605_ok
private def t606 : ShortTree := (PL 3 2)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T,T] t606 = true := rfl
private def t594 : ShortTree := SN (some h595) t596 t606
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_776 0 T [T] t594 = true := checkShortTree_node_of h595_ok t596_ok t606_ok
private def t592 : ShortTree := SN none t593 t594
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_776 0 T [] t592 = true := checkShortTree_node_of rfl t593_ok t594_ok
private theorem st_776_ok : ∃ st mv, certSigmaS10Tbl.get 776 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_776) (mv := MF 0 T (LS (SW 1477 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t592) rfl (checkSigmaMove_freeze_of rfl rfl t592_ok)

private def sl45 : List SigmaMove := [
  (MF 2 T (LS (SW 1481 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (HS (SW 1482 0 1 0 0 [0,1,3,2,4,7,5,6]))) (PL 3 1) (SN (some (HS (SW 1483 0 1 0 0 [0,1,3,2,4,7,5,6]))) (PL 6 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 1484 0 1 0 0 [0,1,3,2,4,7,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 6 1) (PL 3 1)) (PL 3 1))) PF) PF))) (SN (some (DF 6)) (PL 9 1) (PL 6 1))))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS10Tbl 777 sl45 = true := rfl

private def st_778 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 0)
private def t608 : ShortTree := (PL 1 1)
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_778 0 T [F] t608 = true := rfl
private def h610 : HereWit := (HS (SW 1486 1 2 0 0 [1,0,2,3,4,6,7,5]))
private theorem h610_ok : checkHereWit certSigmaS10Tbl st_778 0 [T] h610 = true := rfl
private def h612 : HereWit := (DF 0)
private theorem h612_ok : checkHereWit certSigmaS10Tbl st_778 0 [T,F] h612 = true := rfl
private def h614 : HereWit := (DF 0)
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_778 0 [T,F,F] h614 = true := rfl
private def t615 : ShortTree := PF
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,F,F,F] t615 = true := rfl
private def h617 : HereWit := (DF 0)
private theorem h617_ok : checkHereWit certSigmaS10Tbl st_778 0 [T,F,F,T] h617 = true := rfl
private def t618 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 7 1) (SN (some (HS (SW 1487 1 2 0 0 [1,0,2,3,4,6,7,5]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,F,F,T,F] t618 = true := rfl
private def t619 : ShortTree := (SN (some (HS (SW 1488 1 2 0 0 [1,0,2,3,4,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,F,F,T,T] t619 = true := rfl
private def t616 : ShortTree := SN (some h617) t618 t619
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,F,F,T] t616 = true := checkShortTree_node_of h617_ok t618_ok t619_ok
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,F,F] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t620 : ShortTree := (PL 7 1)
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,F,T] t620 = true := rfl
private def t611 : ShortTree := SN (some h612) t613 t620
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,F] t611 = true := checkShortTree_node_of h612_ok t613_ok t620_ok
private def t621 : ShortTree := (PL 7 1)
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T,T] t621 = true := rfl
private def t609 : ShortTree := SN (some h610) t611 t621
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_778 0 T [T] t609 = true := checkShortTree_node_of h610_ok t611_ok t621_ok
private def t607 : ShortTree := SN none t608 t609
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_778 0 T [] t607 = true := checkShortTree_node_of rfl t608_ok t609_ok
private theorem st_778_ok : ∃ st mv, certSigmaS10Tbl.get 778 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_778) (mv := MF 0 T (LS (SW 1485 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t607) rfl (checkSigmaMove_freeze_of rfl rfl t607_ok)

private def sl46 : List SigmaMove := [
  (MF 2 T (LS (SW 1489 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (HS (SW 1490 0 1 0 0 [0,6,1,2,3,7,4,5]))) (PL 6 0) (SN (some (HS (SW 1491 0 1 0 0 [0,6,1,2,3,7,4,5]))) (PL 5 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HS (SW 1492 0 1 0 0 [0,6,1,2,3,7,4,5]))) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 5 1) (PL 6 0)) (PL 6 0))) PF) PF))) (SN (some (DF 5)) (PL 9 1) (PL 5 1))))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS10Tbl 779 sl46 = true := rfl

private def sl47 : List SigmaMove := [
  (MF 1 T (LS (SW 1493 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (SN none (SN (some (HS (SW 1494 0 2 0 0 [0,3,1,2,5,4,6,7]))) (PL 1 1) (SN (some (HS (SW 1495 0 2 0 0 [0,3,1,2,5,4,6,7]))) (PL 6 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1496 0 2 0 0 [0,3,1,2,5,4,6,7]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 6 2) (PL 1 1)) (PL 1 1))) PF) PF))) (SN (some (DF 5)) (PL 5 1) (PL 6 2))))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS10Tbl 780 sl47 = true := rfl

private def sl48 : List SigmaMove := [
  (MF 0 T (LS (SW 1497 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (HS (SW 1498 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PL 0 0) (SN (some (HS (SW 1499 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PL 2 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1500 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 1 1) (PL 2 2))))
]
private theorem sl48_ok : checkSigmaMoveSlice certSigmaS10Tbl 781 sl48 = true := rfl

private def sl49 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl49_ok : checkSigmaMoveSlice certSigmaS10Tbl 782 sl49 = true := rfl

private def st_783 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T]] [] [T])] 0)
private def lst_783 : SState := ⟨st_783.frags, setBit4 st_783.lmask 1⟩
private def d622_tl : List DesubTree := [(BS 1 [(DL 4),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)])]
private theorem d622_tl_ok : checkDesubChildren certSigmaS10Tbl lst_783 A0 1 F 3 d622_tl = true := rfl
private def d623 : DesubTree := (BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 7 0),(DG 6 0)])
private theorem d623_ok : checkDesubTree certSigmaS10Tbl lst_783 (A0.setP 1 2) d623 = true := rfl
private def d622_l2 : List DesubTree := d623 :: d622_tl
private theorem d622_l2_ok : checkDesubChildren certSigmaS10Tbl lst_783 A0 1 F 2 d622_l2 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d624 : DesubTree := (DR 4)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl lst_783 (A0.setP 1 1) d624 = true := rfl
private def d622_l1 : List DesubTree := d624 :: d622_l2
private theorem d622_l1_ok : checkDesubChildren certSigmaS10Tbl lst_783 A0 1 F 1 d622_l1 = true := checkDesubChildren_cons_of d624_ok d622_l2_ok
private def d625 : DesubTree := (DR 4)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl lst_783 (A0.setP 1 0) d625 = true := rfl
private def d622_l0 : List DesubTree := d625 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS10Tbl lst_783 A0 1 F 0 d622_l0 = true := checkDesubChildren_cons_of d625_ok d622_l1_ok
private def d622 : DesubTree := BP 1 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS10Tbl lst_783 A0 d622 = true := checkDesubTree_branchP_of rfl d622_l0_ok
private def t626 : ShortTree := (SN none (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1))
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_783 1 T [] t626 = true := rfl
private theorem st_783_ok : ∃ st mv, certSigmaS10Tbl.get 783 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_783) (mv := MF 1 T (LD d622) t626) rfl (checkSigmaMove_freeze_of rfl d622_ok t626_ok)

private def sl50 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)]),(DL 4),(DL 5),(DL 5),(DL 5)])) (SN none (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 2)) (PL 0 0) (PL 2 1)) (PL 2 1)))
]
private theorem sl50_ok : checkSigmaMoveSlice certSigmaS10Tbl 784 sl50 = true := rfl

private def sl51 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 6),(DL 6),(DL 5),(DL 6),(BP 1 [(DR 5),(DR 5),(DG 7 0),(DR 6),(DR 5),(DR 6),(DR 5),(DR 5),(DR 6)]),(DL 5),(DL 6),(DL 6),(DL 6)])) (SN none (SN (some (DF 8)) (PL 4 1) (PL 8 1)) (PL 8 1)))
]
private theorem sl51_ok : checkSigmaMoveSlice certSigmaS10Tbl 786 sl51 = true := rfl

private def sl52 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)]),(DL 4),(DL 5),(DL 5),(DL 5)])) (SN none (SN (some (DF 8)) (PL 4 0) (PL 8 1)) (PL 8 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 3)) (PL 0 0) (PL 3 1)) (PL 3 1)))
]
private theorem sl52_ok : checkSigmaMoveSlice certSigmaS10Tbl 788 sl52 = true := rfl

private def sl53 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)]),(DL 4),(DL 5),(DL 5),(DL 5)])) (SN none (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1)))
]
private theorem sl53_ok : checkSigmaMoveSlice certSigmaS10Tbl 790 sl53 = true := rfl

private def sl54 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)]),(DL 4),(DL 5),(DL 5),(DL 5)])) (SN none (SN (some (DF 7)) (PL 4 0) (PL 7 1)) (PL 7 1)))
]
private theorem sl54_ok : checkSigmaMoveSlice certSigmaS10Tbl 792 sl54 = true := rfl

private def st_794 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F] [T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 0)
private def t628 : ShortTree := (PL 0 0)
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_794 0 T [F] t628 = true := rfl
private def h630 : HereWit := (DF 2)
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_794 0 [T] h630 = true := rfl
private def h632 : HereWit := (DF 0)
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_794 0 [T,F] h632 = true := rfl
private def h634 : HereWit := (DF 0)
private theorem h634_ok : checkHereWit certSigmaS10Tbl st_794 0 [T,F,F] h634 = true := rfl
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,F,F,F] t635 = true := rfl
private def h637 : HereWit := (HS (SW 1502 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_794 0 [T,F,F,T] h637 = true := rfl
private def t638 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1503 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PL 2 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,F,F,T,F] t638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,F,F,T,T] t639 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,F,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,F,F] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t640 : ShortTree := (PL 2 2)
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,F,T] t640 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t640
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,F] t631 = true := checkShortTree_node_of h632_ok t633_ok t640_ok
private def t641 : ShortTree := (PL 2 2)
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T,T] t641 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t641
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_794 0 T [T] t629 = true := checkShortTree_node_of h630_ok t631_ok t641_ok
private def t627 : ShortTree := SN none t628 t629
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_794 0 T [] t627 = true := checkShortTree_node_of rfl t628_ok t629_ok
private theorem st_794_ok : ∃ st mv, certSigmaS10Tbl.get 794 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_794) (mv := MF 0 T (LS (SW 1501 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t627) rfl (checkSigmaMove_freeze_of rfl rfl t627_ok)

private def sl55 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 0) (PL 2 1))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 0) (PL 3 1))),
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 5 0) (PL 7 1)))
]
private theorem sl55_ok : checkSigmaMoveSlice certSigmaS10Tbl 795 sl55 = true := rfl

private def st_798 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 0)
private def t643 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1505 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_798 0 T [F] t643 = true := rfl
private def h645 : HereWit := (DF 0)
private theorem h645_ok : checkHereWit certSigmaS10Tbl st_798 0 [T] h645 = true := rfl
private def h647 : HereWit := (HS (SW 1506 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_798 0 [T,F] h647 = true := rfl
private def h649 : HereWit := (DF 0)
private theorem h649_ok : checkHereWit certSigmaS10Tbl st_798 0 [T,F,F] h649 = true := rfl
private def t650 : ShortTree := PF
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,F,F,F] t650 = true := rfl
private def h652 : HereWit := (HS (SW 1507 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h652_ok : checkHereWit certSigmaS10Tbl st_798 0 [T,F,F,T] h652 = true := rfl
private def t653 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)))
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,F,F,T,F] t653 = true := rfl
private def t654 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 2 2))) PF) PF)) PF) PF)
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,F,F,T,T] t654 = true := rfl
private def t651 : ShortTree := SN (some h652) t653 t654
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,F,F,T] t651 = true := checkShortTree_node_of h652_ok t653_ok t654_ok
private def t648 : ShortTree := SN (some h649) t650 t651
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,F,F] t648 = true := checkShortTree_node_of h649_ok t650_ok t651_ok
private def t655 : ShortTree := (PL 0 0)
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,F,T] t655 = true := rfl
private def t646 : ShortTree := SN (some h647) t648 t655
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,F] t646 = true := checkShortTree_node_of h647_ok t648_ok t655_ok
private def t656 : ShortTree := (PL 0 0)
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T,T] t656 = true := rfl
private def t644 : ShortTree := SN (some h645) t646 t656
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_798 0 T [T] t644 = true := checkShortTree_node_of h645_ok t646_ok t656_ok
private def t642 : ShortTree := SN none t643 t644
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_798 0 T [] t642 = true := checkShortTree_node_of rfl t643_ok t644_ok
private theorem st_798_ok : ∃ st mv, certSigmaS10Tbl.get 798 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_798) (mv := MF 0 T (LS (SW 1504 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t642) rfl (checkSigmaMove_freeze_of rfl rfl t642_ok)

private def st_799 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 0)
private def t658 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1509 1 2 0 0 [0,2,3,4,1,5,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_799 0 T [F] t658 = true := rfl
private def h660 : HereWit := (DF 0)
private theorem h660_ok : checkHereWit certSigmaS10Tbl st_799 0 [T] h660 = true := rfl
private def h662 : HereWit := (HS (SW 1510 1 2 0 0 [2,0,3,4,5,1,7,6]))
private theorem h662_ok : checkHereWit certSigmaS10Tbl st_799 0 [T,F] h662 = true := rfl
private def h664 : HereWit := (DF 0)
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_799 0 [T,F,F] h664 = true := rfl
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,F,F,F] t665 = true := rfl
private def h667 : HereWit := (HS (SW 1511 1 2 0 0 [2,0,3,4,5,1,7,6]))
private theorem h667_ok : checkHereWit certSigmaS10Tbl st_799 0 [T,F,F,T] h667 = true := rfl
private def t668 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)))
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,F,F,T,F] t668 = true := rfl
private def t669 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 2 2))) PF) PF)) PF) PF)
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,F,F,T,T] t669 = true := rfl
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,F,F,T] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t663 : ShortTree := SN (some h664) t665 t666
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,F,F] t663 = true := checkShortTree_node_of h664_ok t665_ok t666_ok
private def t670 : ShortTree := (PL 0 0)
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,F,T] t670 = true := rfl
private def t661 : ShortTree := SN (some h662) t663 t670
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,F] t661 = true := checkShortTree_node_of h662_ok t663_ok t670_ok
private def t671 : ShortTree := (PL 0 0)
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T,T] t671 = true := rfl
private def t659 : ShortTree := SN (some h660) t661 t671
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_799 0 T [T] t659 = true := checkShortTree_node_of h660_ok t661_ok t671_ok
private def t657 : ShortTree := SN none t658 t659
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_799 0 T [] t657 = true := checkShortTree_node_of rfl t658_ok t659_ok
private theorem st_799_ok : ∃ st mv, certSigmaS10Tbl.get 799 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_799) (mv := MF 0 T (LS (SW 1508 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t657) rfl (checkSigmaMove_freeze_of rfl rfl t657_ok)

private def sl56 : List SigmaMove := [
  (MF 2 T (LS (SW 1512 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 9)) (PL 3 1) (PL 9 1)) (PL 9 1))),
  (MF 2 T (LS (SW 1513 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 9)) (PL 3 1) (PL 9 1)) (PL 9 1))),
  (MF 2 T (LS (SW 1514 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (DF 9)) (PL 5 1) (PL 9 1)) (PL 9 1))),
  (MF 2 T (LS (SW 1515 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (DF 9)) (PL 7 2) (PL 9 1)) (PL 9 1))),
  (MF 1 T (LS (SW 1516 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (SN none (SN (some (DF 5)) (PL 1 1) (PL 5 1)) (PL 5 1)))
]
private theorem sl56_ok : checkSigmaMoveSlice certSigmaS10Tbl 800 sl56 = true := rfl

private def st_805 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T] [T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 0)
private def h674 : HereWit := (DF 1)
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_805 0 [F] h674 = true := rfl
private def h676 : HereWit := (HS (SW 1518 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_805 0 [F,F] h676 = true := rfl
private def t677 : ShortTree := PF
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,F,F] t677 = true := rfl
private def h679 : HereWit := (DF 0)
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_805 0 [F,F,T] h679 = true := rfl
private def h681 : HereWit := (HS (SW 1519 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_805 0 [F,F,T,F] h681 = true := rfl
private def t682 : ShortTree := (SN (some (HS (SW 1520 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,F,T,F,F] t682 = true := rfl
private def t683 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,F,T,F,T] t683 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t683
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,F,T,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t683_ok
private def t684 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,F,T,T] t684 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t684
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,F,T] t678 = true := checkShortTree_node_of h679_ok t680_ok t684_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,F] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t685 : ShortTree := (PL 1 1)
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F,T] t685 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t685
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_805 0 T [F] t673 = true := checkShortTree_node_of h674_ok t675_ok t685_ok
private def t686 : ShortTree := (PL 1 1)
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_805 0 T [T] t686 = true := rfl
private def t672 : ShortTree := SN none t673 t686
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_805 0 T [] t672 = true := checkShortTree_node_of rfl t673_ok t686_ok
private theorem st_805_ok : ∃ st mv, certSigmaS10Tbl.get 805 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_805) (mv := MF 0 T (LS (SW 1517 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t672) rfl (checkSigmaMove_freeze_of rfl rfl t672_ok)

private def sl57 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl57_ok : checkSigmaMoveSlice certSigmaS10Tbl 806 sl57 = true := rfl

private def sl58 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1)))
]
private theorem sl58_ok : checkSigmaMoveSlice certSigmaS10Tbl 807 sl58 = true := rfl

private def st_808 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [T] [T,T]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,T]] [] [F])] 0)
private def t687 : ShortTree := (SN none (PR 6 1) (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 6 1) (SN (some (DF 3)) (SN (some (DF 6)) (PR 4 0) (PR 6 1)) PF))) (PR 3 2)) (PR 4 0)))
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_808 1 F [] t687 = true := rfl
private theorem st_808_ok : ∃ st mv, certSigmaS10Tbl.get 808 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_808) (mv := MF 1 F (LD (BP 1 [(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4)])) t687) rfl (checkSigmaMove_freeze_of rfl rfl t687_ok)

private def sl59 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 1)) (PL 7 1)))
]
private theorem sl59_ok : checkSigmaMoveSlice certSigmaS10Tbl 809 sl59 = true := rfl

private def sl60 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 6 1) (PL 7 1)))
]
private theorem sl60_ok : checkSigmaMoveSlice certSigmaS10Tbl 810 sl60 = true := rfl

private def st_811 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 1)
private def h690 : HereWit := (DF 0)
private theorem h690_ok : checkHereWit certSigmaS10Tbl st_811 1 [F] h690 = true := rfl
private def t691 : ShortTree := (PR 0 2)
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F] t691 = true := rfl
private def h693 : HereWit := (HS (SW 812 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h693_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F] h693 = true := rfl
private def h695 : HereWit := (HS (SW 813 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h695_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,T,F] h695 = true := rfl
private def h697 : HereWit := (DF 0)
private theorem h697_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,F,T,F] h697 = true := rfl
private def t698 : ShortTree := PF
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,F,T,F] t698 = true := rfl
private def h700 : HereWit := (DF 0)
private theorem h700_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F,F,T,F] h700 = true := rfl
private def t701 : ShortTree := (PR 0 2)
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F,F,T,F] t701 = true := rfl
private def t702 : ShortTree := (SN (some (HS (SW 814 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 815 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 816 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 817 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 818 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (HS (SW 819 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF))) (PR 0 2)) PF)
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F,F,T,F] t702 = true := rfl
private def t699 : ShortTree := SN (some h700) t701 t702
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,F,T,F] t699 = true := checkShortTree_node_of h700_ok t701_ok t702_ok
private def t696 : ShortTree := SN (some h697) t698 t699
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,T,F] t696 = true := checkShortTree_node_of h697_ok t698_ok t699_ok
private def t703 : ShortTree := PF
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,T,F] t703 = true := rfl
private def t694 : ShortTree := SN (some h695) t696 t703
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F] t694 = true := checkShortTree_node_of h695_ok t696_ok t703_ok
private def h705 : HereWit := (HS (SW 820 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h705_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,T,F] h705 = true := rfl
private def h707 : HereWit := (HS (SW 821 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,T,T,F] h707 = true := rfl
private def h709 : HereWit := (DF 0)
private theorem h709_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,F,T,T,F] h709 = true := rfl
private def t710 : ShortTree := PF
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,F,T,T,F] t710 = true := rfl
private def h712 : HereWit := (HS (SW 822 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h712_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F,F,T,T,F] h712 = true := rfl
private def t713 : ShortTree := (SN (some (HS (SW 823 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 824 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 825 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) PF) PF))) PF)
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F,F,T,T,F] t713 = true := rfl
private def t714 : ShortTree := (SN (some (HS (SW 826 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 827 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 828 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (HS (SW 829 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF) PF)) PF)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F,F,T,T,F] t714 = true := rfl
private def t711 : ShortTree := SN (some h712) t713 t714
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,F,T,T,F] t711 = true := checkShortTree_node_of h712_ok t713_ok t714_ok
private def t708 : ShortTree := SN (some h709) t710 t711
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,T,T,F] t708 = true := checkShortTree_node_of h709_ok t710_ok t711_ok
private def h716 : HereWit := (HS (SW 830 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F,T,T,F] h716 = true := rfl
private def h718 : HereWit := (HS (SW 831 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h718_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,T,F,T,T,F] h718 = true := rfl
private def t719 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 832 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 833 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 834 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) (SN (some (HS (SW 835 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 836 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 837 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF)) PF)))
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,T,F,T,T,F] t719 = true := rfl
private def t720 : ShortTree := PF
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,T,F,T,T,F] t720 = true := rfl
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F,T,T,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def t721 : ShortTree := PF
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F,T,T,F] t721 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t721
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,T,T,F] t715 = true := checkShortTree_node_of h716_ok t717_ok t721_ok
private def t706 : ShortTree := SN (some h707) t708 t715
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,T,F] t706 = true := checkShortTree_node_of h707_ok t708_ok t715_ok
private def t722 : ShortTree := PF
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,T,F] t722 = true := rfl
private def t704 : ShortTree := SN (some h705) t706 t722
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F] t704 = true := checkShortTree_node_of h705_ok t706_ok t722_ok
private def t692 : ShortTree := SN (some h693) t694 t704
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F] t692 = true := checkShortTree_node_of h693_ok t694_ok t704_ok
private def t689 : ShortTree := SN (some h690) t691 t692
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F] t689 = true := checkShortTree_node_of h690_ok t691_ok t692_ok
private def h724 : HereWit := (HS (SW 838 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h724_ok : checkHereWit certSigmaS10Tbl st_811 1 [T] h724 = true := rfl
private def h726 : HereWit := (HS (SW 839 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,T] h726 = true := rfl
private def h728 : HereWit := (DF 0)
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,F,T] h728 = true := rfl
private def t729 : ShortTree := PF
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,F,T] t729 = true := rfl
private def h731 : HereWit := (HS (SW 840 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h731_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F,F,T] h731 = true := rfl
private def t732 : ShortTree := (SN (some (HS (SW 841 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 842 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 843 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 844 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 845 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 846 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) PF))) PF)
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F,F,T] t732 = true := rfl
private def h734 : HereWit := (HS (SW 847 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h734_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,T,F,F,T] h734 = true := rfl
private def h736 : HereWit := (HS (SW 848 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h736_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,T,T,F,F,T] h736 = true := rfl
private def t737 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 849 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 850 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 851 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) (SN (some (HS (SW 852 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 853 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 854 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF)) PF)))
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,T,T,F,F,T] t737 = true := rfl
private def t738 : ShortTree := (SN (some (HS (SW 855 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 856 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 857 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 858 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,T,T,F,F,T] t738 = true := rfl
private def t735 : ShortTree := SN (some h736) t737 t738
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,T,F,F,T] t735 = true := checkShortTree_node_of h736_ok t737_ok t738_ok
private def t739 : ShortTree := PF
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,T,F,F,T] t739 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t739
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F,F,T] t733 = true := checkShortTree_node_of h734_ok t735_ok t739_ok
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,F,T] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,T] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def t740 : ShortTree := (PR 0 2)
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,T] t740 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t740
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T] t725 = true := checkShortTree_node_of h726_ok t727_ok t740_ok
private def h742 : HereWit := (HS (SW 859 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h742_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,T] h742 = true := rfl
private def h744 : HereWit := (HS (SW 860 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h744_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,T,T] h744 = true := rfl
private def h746 : HereWit := (DF 0)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,F,T,T] h746 = true := rfl
private def t747 : ShortTree := PF
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,F,T,T] t747 = true := rfl
private def h749 : HereWit := (HS (SW 861 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F,F,T,T] h749 = true := rfl
private def t750 : ShortTree := (SN (some (HS (SW 862 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 863 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 864 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F,F,T,T] t750 = true := rfl
private def t751 : ShortTree := (SN (some (HS (SW 865 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 866 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 867 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 868 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 869 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 870 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) PF)) PF)
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F,F,T,T] t751 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,F,T,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,T,T] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def h753 : HereWit := (HS (SW 871 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F,T,T] h753 = true := rfl
private def h755 : HereWit := (HS (SW 872 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,T,F,T,T] h755 = true := rfl
private def h757 : HereWit := (DF 0)
private theorem h757_ok : checkHereWit certSigmaS10Tbl st_811 1 [F,F,T,F,T,T] h757 = true := rfl
private def t758 : ShortTree := PF
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,F,T,F,T,T] t758 = true := rfl
private def h760 : HereWit := (HS (SW 873 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h760_ok : checkHereWit certSigmaS10Tbl st_811 1 [T,F,F,T,F,T,T] h760 = true := rfl
private def t761 : ShortTree := (SN (some (HS (SW 874 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 875 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 876 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF))) PF)
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F,F,T,F,T,T] t761 = true := rfl
private def t762 : ShortTree := (SN (some (HS (SW 877 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 878 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 879 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) PF) PF)) PF)
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F,F,T,F,T,T] t762 = true := rfl
private def t759 : ShortTree := SN (some h760) t761 t762
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,F,T,F,T,T] t759 = true := checkShortTree_node_of h760_ok t761_ok t762_ok
private def t756 : ShortTree := SN (some h757) t758 t759
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,F,T,F,T,T] t756 = true := checkShortTree_node_of h757_ok t758_ok t759_ok
private def t763 : ShortTree := PF
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,T,F,T,T] t763 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t763
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,F,T,T] t754 = true := checkShortTree_node_of h755_ok t756_ok t763_ok
private def t764 : ShortTree := PF
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,F,T,T] t764 = true := rfl
private def t752 : ShortTree := SN (some h753) t754 t764
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,F,T,T] t752 = true := checkShortTree_node_of h753_ok t754_ok t764_ok
private def t743 : ShortTree := SN (some h744) t745 t752
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_811 1 F [F,T,T] t743 = true := checkShortTree_node_of h744_ok t745_ok t752_ok
private def t765 : ShortTree := PF
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T,T] t765 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t765
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T,T] t741 = true := checkShortTree_node_of h742_ok t743_ok t765_ok
private def t723 : ShortTree := SN (some h724) t725 t741
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_811 1 F [T] t723 = true := checkShortTree_node_of h724_ok t725_ok t741_ok
private def t688 : ShortTree := SN none t689 t723
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_811 1 F [] t688 = true := checkShortTree_node_of rfl t689_ok t723_ok
private theorem st_811_ok : ∃ st mv, certSigmaS10Tbl.get 811 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_811) (mv := MF 1 F (LS (SW 1521 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t688) rfl (checkSigmaMove_freeze_of rfl rfl t688_ok)

private def st_812 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F] [F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F]] [F] [])] 0)
private def h768 : HereWit := (DF 0)
private theorem h768_ok : checkHereWit certSigmaS10Tbl st_812 0 [F] h768 = true := rfl
private def t769 : ShortTree := (PR 0 0)
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_812 0 F [F,F] t769 = true := rfl
private def h771 : HereWit := (DF 0)
private theorem h771_ok : checkHereWit certSigmaS10Tbl st_812 0 [T,F] h771 = true := rfl
private def t772 : ShortTree := (PR 1 1)
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_812 0 F [F,T,F] t772 = true := rfl
private def h774 : HereWit := (HS (SW 1523 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h774_ok : checkHereWit certSigmaS10Tbl st_812 0 [T,T,F] h774 = true := rfl
private def t775 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1524 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 1 1))
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_812 0 F [F,T,T,F] t775 = true := rfl
private def t776 : ShortTree := PF
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_812 0 F [T,T,T,F] t776 = true := rfl
private def t773 : ShortTree := SN (some h774) t775 t776
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_812 0 F [T,T,F] t773 = true := checkShortTree_node_of h774_ok t775_ok t776_ok
private def t770 : ShortTree := SN (some h771) t772 t773
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_812 0 F [T,F] t770 = true := checkShortTree_node_of h771_ok t772_ok t773_ok
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_812 0 F [F] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t777 : ShortTree := (PR 0 0)
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_812 0 F [T] t777 = true := rfl
private def t766 : ShortTree := SN none t767 t777
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_812 0 F [] t766 = true := checkShortTree_node_of rfl t767_ok t777_ok
private theorem st_812_ok : ∃ st mv, certSigmaS10Tbl.get 812 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_812) (mv := MF 0 F (LS (SW 1522 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t766) rfl (checkSigmaMove_freeze_of rfl rfl t766_ok)

private def st_813 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F] [F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F]] [F] [])] 0)
private def t779 : ShortTree := (PR 0 0)
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_813 0 F [F] t779 = true := rfl
private def h781 : HereWit := (DF 0)
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_813 0 [T] h781 = true := rfl
private def t782 : ShortTree := (PR 1 1)
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_813 0 F [F,T] t782 = true := rfl
private def h784 : HereWit := (HS (SW 1526 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h784_ok : checkHereWit certSigmaS10Tbl st_813 0 [T,T] h784 = true := rfl
private def h786 : HereWit := (DF 0)
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_813 0 [F,T,T] h786 = true := rfl
private def h788 : HereWit := (DF 0)
private theorem h788_ok : checkHereWit certSigmaS10Tbl st_813 0 [F,F,T,T] h788 = true := rfl
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_813 0 F [F,F,F,T,T] t789 = true := rfl
private def h791 : HereWit := (DF 0)
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_813 0 [T,F,F,T,T] h791 = true := rfl
private def t792 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_813 0 F [F,T,F,F,T,T] t792 = true := rfl
private def t793 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1527 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_813 0 F [T,T,F,F,T,T] t793 = true := rfl
private def t790 : ShortTree := SN (some h791) t792 t793
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_813 0 F [T,F,F,T,T] t790 = true := checkShortTree_node_of h791_ok t792_ok t793_ok
private def t787 : ShortTree := SN (some h788) t789 t790
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_813 0 F [F,F,T,T] t787 = true := checkShortTree_node_of h788_ok t789_ok t790_ok
private def t794 : ShortTree := (PR 1 1)
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_813 0 F [T,F,T,T] t794 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t794
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_813 0 F [F,T,T] t785 = true := checkShortTree_node_of h786_ok t787_ok t794_ok
private def t795 : ShortTree := PF
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_813 0 F [T,T,T] t795 = true := rfl
private def t783 : ShortTree := SN (some h784) t785 t795
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_813 0 F [T,T] t783 = true := checkShortTree_node_of h784_ok t785_ok t795_ok
private def t780 : ShortTree := SN (some h781) t782 t783
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_813 0 F [T] t780 = true := checkShortTree_node_of h781_ok t782_ok t783_ok
private def t778 : ShortTree := SN none t779 t780
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_813 0 F [] t778 = true := checkShortTree_node_of rfl t779_ok t780_ok
private theorem st_813_ok : ∃ st mv, certSigmaS10Tbl.get 813 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_813) (mv := MF 0 F (LS (SW 1525 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t778) rfl (checkSigmaMove_freeze_of rfl rfl t778_ok)

private def st_814 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [F] [])] 0)
private def h798 : HereWit := (DF 0)
private theorem h798_ok : checkHereWit certSigmaS10Tbl st_814 0 [F] h798 = true := rfl
private def t799 : ShortTree := (PR 0 0)
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_814 0 F [F,F] t799 = true := rfl
private def h801 : HereWit := (DF 0)
private theorem h801_ok : checkHereWit certSigmaS10Tbl st_814 0 [T,F] h801 = true := rfl
private def t802 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_814 0 F [F,T,F] t802 = true := rfl
private def t803 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1529 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1530 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_814 0 F [T,T,F] t803 = true := rfl
private def t800 : ShortTree := SN (some h801) t802 t803
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_814 0 F [T,F] t800 = true := checkShortTree_node_of h801_ok t802_ok t803_ok
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_814 0 F [F] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t804 : ShortTree := (PR 1 1)
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_814 0 F [T] t804 = true := rfl
private def t796 : ShortTree := SN none t797 t804
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_814 0 F [] t796 = true := checkShortTree_node_of rfl t797_ok t804_ok
private theorem st_814_ok : ∃ st mv, certSigmaS10Tbl.get 814 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_814) (mv := MF 0 F (LS (SW 1528 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t796) rfl (checkSigmaMove_freeze_of rfl rfl t796_ok)

private def st_815 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [F] [])] 0)
private def t806 : ShortTree := (PL 0 0)
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_815 0 T [F] t806 = true := rfl
private def h808 : HereWit := (DF 0)
private theorem h808_ok : checkHereWit certSigmaS10Tbl st_815 0 [T] h808 = true := rfl
private def h810 : HereWit := (DF 0)
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_815 0 [T,F] h810 = true := rfl
private def t811 : ShortTree := (PL 0 0)
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_815 0 T [T,F,F] t811 = true := rfl
private def h813 : HereWit := (DF 0)
private theorem h813_ok : checkHereWit certSigmaS10Tbl st_815 0 [T,F,T] h813 = true := rfl
private def t814 : ShortTree := PF
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_815 0 T [T,F,T,F] t814 = true := rfl
private def t815 : ShortTree := (SN (some (HS (SW 1532 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1533 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF)) PF) PF))) PF) PF)
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_815 0 T [T,F,T,T] t815 = true := rfl
private def t812 : ShortTree := SN (some h813) t814 t815
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_815 0 T [T,F,T] t812 = true := checkShortTree_node_of h813_ok t814_ok t815_ok
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_815 0 T [T,F] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t816 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_815 0 T [T,T] t816 = true := rfl
private def t807 : ShortTree := SN (some h808) t809 t816
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_815 0 T [T] t807 = true := checkShortTree_node_of h808_ok t809_ok t816_ok
private def t805 : ShortTree := SN none t806 t807
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_815 0 T [] t805 = true := checkShortTree_node_of rfl t806_ok t807_ok
private theorem st_815_ok : ∃ st mv, certSigmaS10Tbl.get 815 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_815) (mv := MF 0 T (LS (SW 1531 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t805) rfl (checkSigmaMove_freeze_of rfl rfl t805_ok)

private def sl61 : List SigmaMove := [
  (MF 0 T (LS (SW 1534 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl61_ok : checkSigmaMoveSlice certSigmaS10Tbl 816 sl61 = true := rfl

private def sl62 : List SigmaMove := [
  (MF 0 T (LS (SW 1535 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl62_ok : checkSigmaMoveSlice certSigmaS10Tbl 817 sl62 = true := rfl

private def st_818 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 0)
private def t818 : ShortTree := (PR 0 0)
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_818 0 F [F] t818 = true := rfl
private def h820 : HereWit := (HS (SW 1537 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_818 0 [T] h820 = true := rfl
private def h822 : HereWit := (DF 0)
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_818 0 [F,T] h822 = true := rfl
private def h824 : HereWit := (DF 0)
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_818 0 [F,F,T] h824 = true := rfl
private def t825 : ShortTree := PF
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_818 0 F [F,F,F,T] t825 = true := rfl
private def h827 : HereWit := (DF 0)
private theorem h827_ok : checkHereWit certSigmaS10Tbl st_818 0 [T,F,F,T] h827 = true := rfl
private def t828 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_818 0 F [F,T,F,F,T] t828 = true := rfl
private def t829 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1538 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_818 0 F [T,T,F,F,T] t829 = true := rfl
private def t826 : ShortTree := SN (some h827) t828 t829
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_818 0 F [T,F,F,T] t826 = true := checkShortTree_node_of h827_ok t828_ok t829_ok
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_818 0 F [F,F,T] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t830 : ShortTree := (PR 0 0)
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_818 0 F [T,F,T] t830 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t830
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_818 0 F [F,T] t821 = true := checkShortTree_node_of h822_ok t823_ok t830_ok
private def t831 : ShortTree := (PR 0 0)
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_818 0 F [T,T] t831 = true := rfl
private def t819 : ShortTree := SN (some h820) t821 t831
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_818 0 F [T] t819 = true := checkShortTree_node_of h820_ok t821_ok t831_ok
private def t817 : ShortTree := SN none t818 t819
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_818 0 F [] t817 = true := checkShortTree_node_of rfl t818_ok t819_ok
private theorem st_818_ok : ∃ st mv, certSigmaS10Tbl.get 818 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_818) (mv := MF 0 F (LS (SW 1536 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t817) rfl (checkSigmaMove_freeze_of rfl rfl t817_ok)

private def st_819 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 0)
private def h834 : HereWit := (DF 0)
private theorem h834_ok : checkHereWit certSigmaS10Tbl st_819 0 [F] h834 = true := rfl
private def t835 : ShortTree := (PR 0 0)
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_819 0 F [F,F] t835 = true := rfl
private def h837 : HereWit := (DF 0)
private theorem h837_ok : checkHereWit certSigmaS10Tbl st_819 0 [T,F] h837 = true := rfl
private def t838 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_819 0 F [F,T,F] t838 = true := rfl
private def t839 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1540 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1541 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_819 0 F [T,T,F] t839 = true := rfl
private def t836 : ShortTree := SN (some h837) t838 t839
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_819 0 F [T,F] t836 = true := checkShortTree_node_of h837_ok t838_ok t839_ok
private def t833 : ShortTree := SN (some h834) t835 t836
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_819 0 F [F] t833 = true := checkShortTree_node_of h834_ok t835_ok t836_ok
private def t840 : ShortTree := (PR 0 0)
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_819 0 F [T] t840 = true := rfl
private def t832 : ShortTree := SN none t833 t840
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_819 0 F [] t832 = true := checkShortTree_node_of rfl t833_ok t840_ok
private theorem st_819_ok : ∃ st mv, certSigmaS10Tbl.get 819 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_819) (mv := MF 0 F (LS (SW 1539 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t832) rfl (checkSigmaMove_freeze_of rfl rfl t832_ok)

theorem sigmaS10P10_ok :
    ∀ i, 679 ≤ i → i < 820 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 745
  · 
    by_cases h1 : i < 710
    · 
      by_cases h2 : i < 694
      · 
        by_cases h3 : i < 686
        · 
          by_cases h4 : i < 682
          · 
            by_cases h5 : i < 680
            · exact (by omega : 679 = i) ▸ st_679_ok
            · 
              by_cases h6 : i < 681
              · exact (by omega : 680 = i) ▸ st_680_ok
              · exact (by omega : 681 = i) ▸ st_681_ok
          · 
            by_cases h7 : i < 684
            · 
              by_cases h8 : i < 683
              · exact (by omega : 682 = i) ▸ st_682_ok
              · exact (by omega : 683 = i) ▸ st_683_ok
            · 
              by_cases h9 : i < 685
              · exact (by omega : 684 = i) ▸ st_684_ok
              · exact (by omega : 685 = i) ▸ st_685_ok
        · 
          by_cases h10 : i < 690
          · 
            by_cases h11 : i < 688
            · 
              by_cases h12 : i < 687
              · exact (by omega : 686 = i) ▸ st_686_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 688; omega)
            · 
              by_cases h13 : i < 689
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 689; omega)
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 690; omega)
          · 
            by_cases h14 : i < 692
            · 
              by_cases h15 : i < 691
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 691; omega)
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 692; omega)
            · 
              by_cases h16 : i < 693
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 693; omega)
              · exact (by omega : 693 = i) ▸ st_693_ok
      · 
        by_cases h17 : i < 702
        · 
          by_cases h18 : i < 698
          · 
            by_cases h19 : i < 696
            · 
              by_cases h20 : i < 695
              · exact (by omega : 694 = i) ▸ st_694_ok
              · exact (by omega : 695 = i) ▸ st_695_ok
            · 
              by_cases h21 : i < 697
              · exact (by omega : 696 = i) ▸ st_696_ok
              · exact (by omega : 697 = i) ▸ st_697_ok
          · 
            by_cases h22 : i < 700
            · 
              by_cases h23 : i < 699
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 699; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 700; omega)
            · 
              by_cases h24 : i < 701
              · exact (by omega : 700 = i) ▸ st_700_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 702; omega)
        · 
          by_cases h25 : i < 706
          · 
            by_cases h26 : i < 704
            · 
              by_cases h27 : i < 703
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 703; omega)
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 704; omega)
            · 
              by_cases h28 : i < 705
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 705; omega)
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 706; omega)
          · 
            by_cases h29 : i < 708
            · 
              by_cases h30 : i < 707
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 707; omega)
              · exact (by omega : 707 = i) ▸ st_707_ok
            · 
              by_cases h31 : i < 709
              · exact (by omega : 708 = i) ▸ st_708_ok
              · exact (by omega : 709 = i) ▸ st_709_ok
    · 
      by_cases h32 : i < 729
      · 
        by_cases h33 : i < 717
        · 
          by_cases h34 : i < 713
          · 
            by_cases h35 : i < 711
            · exact (by omega : 710 = i) ▸ st_710_ok
            · 
              by_cases h36 : i < 712
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 712; omega)
              · exact (by omega : 712 = i) ▸ st_712_ok
          · 
            by_cases h37 : i < 715
            · 
              by_cases h38 : i < 714
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 714; omega)
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 715; omega)
            · 
              by_cases h39 : i < 716
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 716; omega)
              · exact (by omega : 716 = i) ▸ st_716_ok
        · 
          by_cases h40 : i < 721
          · 
            by_cases h41 : i < 719
            · 
              by_cases h42 : i < 718
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 718; omega)
              · exact (by omega : 718 = i) ▸ st_718_ok
            · 
              by_cases h43 : i < 720
              · exact (by omega : 719 = i) ▸ st_719_ok
              · exact (by omega : 720 = i) ▸ st_720_ok
          · 
            by_cases h44 : i < 723
            · 
              by_cases h45 : i < 722
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 722; omega)
              · exact (by omega : 722 = i) ▸ st_722_ok
            · 
              by_cases h46 : i < 728
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 728; omega)
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 729; omega)
      · 
        by_cases h47 : i < 737
        · 
          by_cases h48 : i < 733
          · 
            by_cases h49 : i < 731
            · 
              by_cases h50 : i < 730
              · exact (by omega : 729 = i) ▸ st_729_ok
              · exact (by omega : 730 = i) ▸ st_730_ok
            · 
              by_cases h51 : i < 732
              · exact (by omega : 731 = i) ▸ st_731_ok
              · exact (by omega : 732 = i) ▸ st_732_ok
          · 
            by_cases h52 : i < 735
            · 
              by_cases h53 : i < 734
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 734; omega)
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 735; omega)
            · 
              by_cases h54 : i < 736
              · exact (by omega : 735 = i) ▸ st_735_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 737; omega)
        · 
          by_cases h55 : i < 741
          · 
            by_cases h56 : i < 739
            · 
              by_cases h57 : i < 738
              · exact (by omega : 737 = i) ▸ st_737_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 739; omega)
            · 
              by_cases h58 : i < 740
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 740; omega)
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 741; omega)
          · 
            by_cases h59 : i < 743
            · 
              by_cases h60 : i < 742
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 742; omega)
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 743; omega)
            · 
              by_cases h61 : i < 744
              · exact (by omega : 743 = i) ▸ st_743_ok
              · exact (by omega : 744 = i) ▸ st_744_ok
  · 
    by_cases h62 : i < 778
    · 
      by_cases h63 : i < 762
      · 
        by_cases h64 : i < 752
        · 
          by_cases h65 : i < 748
          · 
            by_cases h66 : i < 746
            · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 746; omega)
            · 
              by_cases h67 : i < 747
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 747; omega)
              · exact (by omega : 747 = i) ▸ st_747_ok
          · 
            by_cases h68 : i < 750
            · 
              by_cases h69 : i < 749
              · exact (by omega : 748 = i) ▸ st_748_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 750; omega)
            · 
              by_cases h70 : i < 751
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 751; omega)
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 752; omega)
        · 
          by_cases h71 : i < 756
          · 
            by_cases h72 : i < 754
            · 
              by_cases h73 : i < 753
              · exact (by omega : 752 = i) ▸ st_752_ok
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 754; omega)
            · 
              by_cases h74 : i < 755
              · exact (by omega : 754 = i) ▸ st_754_ok
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 756; omega)
          · 
            by_cases h75 : i < 760
            · 
              by_cases h76 : i < 757
              · exact (by omega : 756 = i) ▸ st_756_ok
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 760; omega)
            · 
              by_cases h77 : i < 761
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 761; omega)
              · exact (by omega : 761 = i) ▸ st_761_ok
      · 
        by_cases h78 : i < 770
        · 
          by_cases h79 : i < 766
          · 
            by_cases h80 : i < 764
            · 
              by_cases h81 : i < 763
              · exact (by omega : 762 = i) ▸ st_762_ok
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 764; omega)
            · 
              by_cases h82 : i < 765
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 765; omega)
              · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 766; omega)
          · 
            by_cases h83 : i < 768
            · 
              by_cases h84 : i < 767
              · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 767; omega)
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 768; omega)
            · 
              by_cases h85 : i < 769
              · exact (by omega : 768 = i) ▸ st_768_ok
              · exact (by omega : 769 = i) ▸ st_769_ok
        · 
          by_cases h86 : i < 774
          · 
            by_cases h87 : i < 772
            · 
              by_cases h88 : i < 771
              · exact (by omega : 770 = i) ▸ st_770_ok
              · exact (by omega : 771 = i) ▸ st_771_ok
            · 
              by_cases h89 : i < 773
              · exact (by omega : 772 = i) ▸ st_772_ok
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 774; omega)
          · 
            by_cases h90 : i < 776
            · 
              by_cases h91 : i < 775
              · exact (by omega : 774 = i) ▸ st_774_ok
              · exact (by omega : 775 = i) ▸ st_775_ok
            · 
              by_cases h92 : i < 777
              · exact (by omega : 776 = i) ▸ st_776_ok
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 778; omega)
    · 
      by_cases h93 : i < 800
      · 
        by_cases h94 : i < 786
        · 
          by_cases h95 : i < 781
          · 
            by_cases h96 : i < 779
            · exact (by omega : 778 = i) ▸ st_778_ok
            · 
              by_cases h97 : i < 780
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 780; omega)
              · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 781; omega)
          · 
            by_cases h98 : i < 783
            · 
              by_cases h99 : i < 782
              · exact sigma_step_of_checkMoveSlice sl48_ok i (by omega) (by change i < 782; omega)
              · exact sigma_step_of_checkMoveSlice sl49_ok i (by omega) (by change i < 783; omega)
            · 
              by_cases h100 : i < 784
              · exact (by omega : 783 = i) ▸ st_783_ok
              · exact sigma_step_of_checkMoveSlice sl50_ok i (by omega) (by change i < 786; omega)
        · 
          by_cases h101 : i < 794
          · 
            by_cases h102 : i < 790
            · 
              by_cases h103 : i < 788
              · exact sigma_step_of_checkMoveSlice sl51_ok i (by omega) (by change i < 788; omega)
              · exact sigma_step_of_checkMoveSlice sl52_ok i (by omega) (by change i < 790; omega)
            · 
              by_cases h104 : i < 792
              · exact sigma_step_of_checkMoveSlice sl53_ok i (by omega) (by change i < 792; omega)
              · exact sigma_step_of_checkMoveSlice sl54_ok i (by omega) (by change i < 794; omega)
          · 
            by_cases h105 : i < 798
            · 
              by_cases h106 : i < 795
              · exact (by omega : 794 = i) ▸ st_794_ok
              · exact sigma_step_of_checkMoveSlice sl55_ok i (by omega) (by change i < 798; omega)
            · 
              by_cases h107 : i < 799
              · exact (by omega : 798 = i) ▸ st_798_ok
              · exact (by omega : 799 = i) ▸ st_799_ok
      · 
        by_cases h108 : i < 812
        · 
          by_cases h109 : i < 808
          · 
            by_cases h110 : i < 806
            · 
              by_cases h111 : i < 805
              · exact sigma_step_of_checkMoveSlice sl56_ok i (by omega) (by change i < 805; omega)
              · exact (by omega : 805 = i) ▸ st_805_ok
            · 
              by_cases h112 : i < 807
              · exact sigma_step_of_checkMoveSlice sl57_ok i (by omega) (by change i < 807; omega)
              · exact sigma_step_of_checkMoveSlice sl58_ok i (by omega) (by change i < 808; omega)
          · 
            by_cases h113 : i < 810
            · 
              by_cases h114 : i < 809
              · exact (by omega : 808 = i) ▸ st_808_ok
              · exact sigma_step_of_checkMoveSlice sl59_ok i (by omega) (by change i < 810; omega)
            · 
              by_cases h115 : i < 811
              · exact sigma_step_of_checkMoveSlice sl60_ok i (by omega) (by change i < 811; omega)
              · exact (by omega : 811 = i) ▸ st_811_ok
        · 
          by_cases h116 : i < 816
          · 
            by_cases h117 : i < 814
            · 
              by_cases h118 : i < 813
              · exact (by omega : 812 = i) ▸ st_812_ok
              · exact (by omega : 813 = i) ▸ st_813_ok
            · 
              by_cases h119 : i < 815
              · exact (by omega : 814 = i) ▸ st_814_ok
              · exact (by omega : 815 = i) ▸ st_815_ok
          · 
            by_cases h120 : i < 818
            · 
              by_cases h121 : i < 817
              · exact sigma_step_of_checkMoveSlice sl61_ok i (by omega) (by change i < 817; omega)
              · exact sigma_step_of_checkMoveSlice sl62_ok i (by omega) (by change i < 818; omega)
            · 
              by_cases h122 : i < 819
              · exact (by omega : 818 = i) ▸ st_818_ok
              · exact (by omega : 819 = i) ▸ st_819_ok

end SigmaS10P10

end XYXAvoid
