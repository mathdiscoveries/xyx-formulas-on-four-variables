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
# Pure-Kernel `W_sigma` Verification Part 31 for `S10` (states 2727..2769)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P31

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

private def st_2727 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h2 : HereWit := (HS (SW 3813 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F] h2 = true := rfl
private def h4 : HereWit := (DF 2)
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,F] t5 = true := rfl
private def h7 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T] h7 = true := rfl
private def h9 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h9_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F] h9 = true := rfl
private def h11 : HereWit := (DF 2)
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F] h11 = true := rfl
private def t12 : ShortTree := PF
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,F] t12 = true := rfl
private def h14 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h14_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T] h14 = true := rfl
private def h16 : HereWit := (DF 2)
private theorem h16_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,F] h16 = true := rfl
private def t17 : ShortTree := PF
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,F] t17 = true := rfl
private def h19 : HereWit := (DF 2)
private theorem h19_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,F,T] h19 = true := rfl
private def t20 : ShortTree := PF
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,T,F] t20 = true := rfl
private def h22 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,F,T,T] h22 = true := rfl
private def h24 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(BS 1 [(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,F,T,T,F] h24 = true := rfl
private def t25 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))))
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,T,T,F,F] t25 = true := rfl
private def t26 : ShortTree := PF
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,T,T,F,T] t26 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t26
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,T,T,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t26_ok
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,T,T,T] t27 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t27
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,T,T] t21 = true := checkShortTree_node_of h22_ok t23_ok t27_ok
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F,T] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,F] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def h29 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,T] h29 = true := rfl
private def h31 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h31_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,T,F] h31 = true := rfl
private def h33 : HereWit := (DF 2)
private theorem h33_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,T,F,F] h33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,F,F,F] t34 = true := rfl
private def h36 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h36_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,F,T,T,F,F,T] h36 = true := rfl
private def t37 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,F,F,T,F] t37 = true := rfl
private def t38 : ShortTree := PF
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,F,F,T,T] t38 = true := rfl
private def t35 : ShortTree := SN (some h36) t37 t38
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,F,F,T] t35 = true := checkShortTree_node_of h36_ok t37_ok t38_ok
private def t32 : ShortTree := SN (some h33) t34 t35
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,F,F] t32 = true := checkShortTree_node_of h33_ok t34_ok t35_ok
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,F,T] t39 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t39
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,F] t30 = true := checkShortTree_node_of h31_ok t32_ok t39_ok
private def t40 : ShortTree := PF
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T,T] t40 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t40
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t40_ok
private def t13 : ShortTree := SN (some h14) t15 t28
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F,T] t13 = true := checkShortTree_node_of h14_ok t15_ok t28_ok
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,F] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def h42 : HereWit := (DF 2)
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,T] h42 = true := rfl
private def t43 : ShortTree := PF
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,F] t43 = true := rfl
private def h45 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,T,T] h45 = true := rfl
private def h47 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h47_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,T,T,F] h47 = true := rfl
private def h49 : HereWit := (DF 2)
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,T,T,F,F] h49 = true := rfl
private def t50 : ShortTree := PF
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,F,F] t50 = true := rfl
private def h52 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,T,T,F,F,T] h52 = true := rfl
private def t53 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)])))))
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,F,T,F] t53 = true := rfl
private def h55 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h55_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,F,T,T,F,F,T,T] h55 = true := rfl
private def t56 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,F,T,T,F] t56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,F,T,T,T] t57 = true := rfl
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,F,T,T] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,F,T] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,F] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F,T] t58 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t58
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,F] t46 = true := checkShortTree_node_of h47_ok t48_ok t58_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T,T] t59 = true := rfl
private def t44 : ShortTree := SN (some h45) t46 t59
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T,T] t44 = true := checkShortTree_node_of h45_ok t46_ok t59_ok
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F,T] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t8 : ShortTree := SN (some h9) t10 t41
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,F] t8 = true := checkShortTree_node_of h9_ok t10_ok t41_ok
private def h61 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T] h61 = true := rfl
private def h63 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T,F] h63 = true := rfl
private def h65 : HereWit := (DF 2)
private theorem h65_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T,F,F] h65 = true := rfl
private def t66 : ShortTree := PF
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,F] t66 = true := rfl
private def h68 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h68_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T,F,F,T] h68 = true := rfl
private def h70 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T,F,F,T,F] h70 = true := rfl
private def h72 : HereWit := (DF 2)
private theorem h72_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T,F,F,T,F,F] h72 = true := rfl
private def t73 : ShortTree := PF
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,F,F] t73 = true := rfl
private def h75 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T,F,F,T,F,F,T] h75 = true := rfl
private def t76 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,F,T,F] t76 = true := rfl
private def h78 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,F,T,T,F,F,T,F,F,T,T] h78 = true := rfl
private def t79 : ShortTree := (SL (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)])))
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t79 = true := rfl
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t80 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,F,T,T] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,F,T] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t71 : ShortTree := SN (some h72) t73 t74
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,F] t71 = true := checkShortTree_node_of h72_ok t73_ok t74_ok
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F,T] t81 = true := rfl
private def t69 : ShortTree := SN (some h70) t71 t81
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,F] t69 = true := checkShortTree_node_of h70_ok t71_ok t81_ok
private def t82 : ShortTree := PF
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T,T] t82 = true := rfl
private def t67 : ShortTree := SN (some h68) t69 t82
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F,T] t67 = true := checkShortTree_node_of h68_ok t69_ok t82_ok
private def t64 : ShortTree := SN (some h65) t66 t67
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,F] t64 = true := checkShortTree_node_of h65_ok t66_ok t67_ok
private def t83 : ShortTree := PF
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F,T] t83 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t83
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t83_ok
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T,T] t84 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t84
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t84_ok
private def t6 : ShortTree := SN (some h7) t8 t60
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t60_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h86 : HereWit := (DF 2)
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T] h86 = true := rfl
private def t87 : ShortTree := (PL 2 1)
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,F] t87 = true := rfl
private def h89 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T] h89 = true := rfl
private def h91 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F] h91 = true := rfl
private def h93 : HereWit := (DF 2)
private theorem h93_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F] h93 = true := rfl
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,F] t94 = true := rfl
private def h96 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T] h96 = true := rfl
private def h98 : HereWit := (DF 2)
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T,F] h98 = true := rfl
private def t99 : ShortTree := (PL 2 1)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,F,F] t99 = true := rfl
private def h101 : HereWit := (DF 2)
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T,F,T] h101 = true := rfl
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,F,T,F] t102 = true := rfl
private def h104 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h104_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T,F,T,T] h104 = true := rfl
private def t105 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,F,T,T,F] t105 = true := rfl
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,F,T,T,T] t106 = true := rfl
private def t103 : ShortTree := SN (some h104) t105 t106
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,F,T,T] t103 = true := checkShortTree_node_of h104_ok t105_ok t106_ok
private def t100 : ShortTree := SN (some h101) t102 t103
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,F,T] t100 = true := checkShortTree_node_of h101_ok t102_ok t103_ok
private def t97 : ShortTree := SN (some h98) t99 t100
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,F] t97 = true := checkShortTree_node_of h98_ok t99_ok t100_ok
private def h108 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T,T] h108 = true := rfl
private def h110 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h110_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T,T,F] h110 = true := rfl
private def h112 : HereWit := (DF 2)
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T,T,F,F] h112 = true := rfl
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,F,F,F] t113 = true := rfl
private def h115 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_2727 3 [F,T,T,F,F,T,T,F,F,T] h115 = true := rfl
private def t116 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))) (SL (DF 2)) PF)
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,F,F,T,F] t116 = true := rfl
private def t117 : ShortTree := PF
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,F,F,T,T] t117 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,F,F,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t111 : ShortTree := SN (some h112) t113 t114
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,F,F] t111 = true := checkShortTree_node_of h112_ok t113_ok t114_ok
private def t118 : ShortTree := PF
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,F,T] t118 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t118
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,F] t109 = true := checkShortTree_node_of h110_ok t111_ok t118_ok
private def t119 : ShortTree := PF
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T,T] t119 = true := rfl
private def t107 : ShortTree := SN (some h108) t109 t119
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T,T] t107 = true := checkShortTree_node_of h108_ok t109_ok t119_ok
private def t95 : ShortTree := SN (some h96) t97 t107
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t107_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t120 : ShortTree := PF
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F,T] t120 = true := rfl
private def t90 : ShortTree := SN (some h91) t92 t120
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t120_ok
private def t121 : ShortTree := PF
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T,T] t121 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t121
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T,T] t88 = true := checkShortTree_node_of h89_ok t90_ok t121_ok
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F,T] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t1 : ShortTree := SN (some h2) t3 t85
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t85_ok
private def h123 : HereWit := (HS (SW 3799 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T] h123 = true := rfl
private def h125_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T]),(SF [0] [] [T,F,F] [T,T,F,F]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [2] [] [T,F,F] [T,T,F,F])] 7)
private def d126_tl : List DesubTree := [(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]
private theorem d126_tl_ok : checkDesubChildren certSigmaS10Tbl h125_st A0 0 F 3 d126_tl = true := rfl
private def d127 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d127_ok : checkDesubTree certSigmaS10Tbl h125_st (A0.setP 0 2) d127 = true := rfl
private def d126_l2 : List DesubTree := d127 :: d126_tl
private theorem d126_l2_ok : checkDesubChildren certSigmaS10Tbl h125_st A0 0 F 2 d126_l2 = true := checkDesubChildren_cons_of d127_ok d126_tl_ok
private def d128 : DesubTree := (DR 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl h125_st (A0.setP 0 1) d128 = true := rfl
private def d126_l1 : List DesubTree := d128 :: d126_l2
private theorem d126_l1_ok : checkDesubChildren certSigmaS10Tbl h125_st A0 0 F 1 d126_l1 = true := checkDesubChildren_cons_of d128_ok d126_l2_ok
private def d129 : DesubTree := (DR 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl h125_st (A0.setP 0 0) d129 = true := rfl
private def d126_l0 : List DesubTree := d129 :: d126_l1
private theorem d126_l0_ok : checkDesubChildren certSigmaS10Tbl h125_st A0 0 F 0 d126_l0 = true := checkDesubChildren_cons_of d129_ok d126_l1_ok
private def d126 : DesubTree := BP 0 d126_l0
private theorem d126_ok : checkDesubTree certSigmaS10Tbl h125_st A0 d126 = true := checkDesubTree_branchP_of rfl d126_l0_ok
private def h125 : HereWit := HD d126
private theorem h125_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F] h125 = true := checkHereWit_deadDesub_of (st' := h125_st) rfl d126_ok
private def h131 : HereWit := (DF 2)
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F] h131 = true := rfl
private def t132 : ShortTree := PF
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,F] t132 = true := rfl
private def h134 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h134_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T] h134 = true := rfl
private def h136 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h136_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F] h136 = true := rfl
private def h138 : HereWit := (DF 2)
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F] h138 = true := rfl
private def t139 : ShortTree := PF
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,F] t139 = true := rfl
private def h141 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T] h141 = true := rfl
private def h143 : HereWit := (DF 2)
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T,F] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,F,F] t144 = true := rfl
private def h146 : HereWit := (DF 2)
private theorem h146_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T,F,T] h146 = true := rfl
private def t147 : ShortTree := PF
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,F,T,F] t147 = true := rfl
private def h149 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h149_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T,F,T,T] h149 = true := rfl
private def t150 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))) (SL (DF 2)) PF)
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,F,T,T,F] t150 = true := rfl
private def t151 : ShortTree := PF
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,F,T,T,T] t151 = true := rfl
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,F,T,T] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,F,T] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def h153 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h153_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T,T] h153 = true := rfl
private def h155 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h155_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T,T,F] h155 = true := rfl
private def h157 : HereWit := (DF 2)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T,T,F,F] h157 = true := rfl
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,F,F,F] t158 = true := rfl
private def h160 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,F,T,T,F,F,T] h160 = true := rfl
private def t161 : ShortTree := (SL (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7)])))
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t161 = true := rfl
private def t162 : ShortTree := PF
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t162 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,F,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,F,F] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,F,T] t163 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t163
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t163_ok
private def t164 : ShortTree := PF
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T,T] t164 = true := rfl
private def t152 : ShortTree := SN (some h153) t154 t164
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T,T] t152 = true := checkShortTree_node_of h153_ok t154_ok t164_ok
private def t140 : ShortTree := SN (some h141) t142 t152
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t152_ok
private def t137 : ShortTree := SN (some h138) t139 t140
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,F] t137 = true := checkShortTree_node_of h138_ok t139_ok t140_ok
private def h166 : HereWit := (DF 2)
private theorem h166_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,T] h166 = true := rfl
private def t167 : ShortTree := PF
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,T,F] t167 = true := rfl
private def h169 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h169_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,T,T] h169 = true := rfl
private def h171 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,F,T,T,F] h171 = true := rfl
private def t172 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (SL (HS (SW 3450 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) PF)))
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,T,T,F,F] t172 = true := rfl
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,T,T,F,T] t173 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t173
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,T,T,F] t170 = true := checkShortTree_node_of h171_ok t172_ok t173_ok
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,T,T,T] t174 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t174
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,T,T] t168 = true := checkShortTree_node_of h169_ok t170_ok t174_ok
private def t165 : ShortTree := SN (some h166) t167 t168
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F,T] t165 = true := checkShortTree_node_of h166_ok t167_ok t168_ok
private def t135 : ShortTree := SN (some h136) t137 t165
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,F] t135 = true := checkShortTree_node_of h136_ok t137_ok t165_ok
private def h176 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h176_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,T] h176 = true := rfl
private def h178 : HereWit := (HS (SW 3451 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h178_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,T,F] h178 = true := rfl
private def h180 : HereWit := (DF 2)
private theorem h180_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,T,F,F] h180 = true := rfl
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,F] t181 = true := rfl
private def h183 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h183_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,T,F,F,T] h183 = true := rfl
private def h185 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,T,F,F,T,F] h185 = true := rfl
private def h187 : HereWit := (DF 2)
private theorem h187_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,T,F,F,T,F,F] h187 = true := rfl
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,F,F,F] t188 = true := rfl
private def h190 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_2727 3 [T,F,F,T,T,F,F,T,F,F,T] h190 = true := rfl
private def t191 : ShortTree := (SL (DF 2))
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t191 = true := rfl
private def t192 : ShortTree := (SL (HD (BS 0 [(DL 7),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)])))
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t192 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,F,F,T] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,F,F] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def t193 : ShortTree := PF
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,F,T] t193 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t193
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,F] t184 = true := checkShortTree_node_of h185_ok t186_ok t193_ok
private def t194 : ShortTree := PF
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T,T] t194 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t194
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F,T] t182 = true := checkShortTree_node_of h183_ok t184_ok t194_ok
private def t179 : ShortTree := SN (some h180) t181 t182
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t182_ok
private def t195 : ShortTree := PF
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F,T] t195 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t195
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,F] t177 = true := checkShortTree_node_of h178_ok t179_ok t195_ok
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T,T] t196 = true := rfl
private def t175 : ShortTree := SN (some h176) t177 t196
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T,T] t175 = true := checkShortTree_node_of h176_ok t177_ok t196_ok
private def t133 : ShortTree := SN (some h134) t135 t175
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F,T] t133 = true := checkShortTree_node_of h134_ok t135_ok t175_ok
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t197 : ShortTree := (PL 2 1)
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F,T] t197 = true := rfl
private def t124 : ShortTree := SN (some h125) t130 t197
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,F] t124 = true := checkShortTree_node_of h125_ok t130_ok t197_ok
private def t198 : ShortTree := (PL 2 1)
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T,T] t198 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t198
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [T] t122 = true := checkShortTree_node_of h123_ok t124_ok t198_ok
private def t0 : ShortTree := SN none t1 t122
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2727 3 T [] t0 = true := checkShortTree_node_of rfl t1_ok t122_ok
private theorem st_2727_ok : ∃ st mv, certSigmaS10Tbl.get 2727 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2727) (mv := MF 3 T (LS (SW 3449 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2728 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 3)
private def h201 : HereWit := (DF 6)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_2728 2 [F] h201 = true := rfl
private def h203 : HereWit := (DF 5)
private theorem h203_ok : checkHereWit certSigmaS10Tbl st_2728 2 [F,F] h203 = true := rfl
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,F] t204 = true := rfl
private def h206 : HereWit := (DF 6)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_2728 2 [F,F,T] h206 = true := rfl
private def h208 : HereWit := (DF 6)
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_2728 2 [F,F,T,F] h208 = true := rfl
private def t209 : ShortTree := (PL 6 0)
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,F,F] t209 = true := rfl
private def h211 : HereWit := (DF 5)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_2728 2 [F,F,T,F,T] h211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,F,T,F] t212 = true := rfl
private def h214 : HereWit := (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_2728 2 [F,F,T,F,T,T] h214 = true := rfl
private def t215 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0)]))))) (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) PF))) PF)
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,F,T,T,F] t215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,F,T,T,T] t216 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,F,T,T] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,F,T] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t217 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T,T] t217 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t217
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F,T] t205 = true := checkShortTree_node_of h206_ok t207_ok t217_ok
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,F] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t218 : ShortTree := (PL 9 1)
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F,T] t218 = true := rfl
private def t200 : ShortTree := SN (some h201) t202 t218
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [F] t200 = true := checkShortTree_node_of h201_ok t202_ok t218_ok
private def t219 : ShortTree := (PL 9 1)
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [T] t219 = true := rfl
private def t199 : ShortTree := SN none t200 t219
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_2728 2 T [] t199 = true := checkShortTree_node_of rfl t200_ok t219_ok
private theorem st_2728_ok : ∃ st mv, certSigmaS10Tbl.get 2728 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2728) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t199) rfl (checkSigmaMove_freeze_of rfl rfl t199_ok)

private def st_2729 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h222 : HereWit := (DF 6)
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_2729 2 [F] h222 = true := rfl
private def t223 : ShortTree := (PR 5 2)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [F,F] t223 = true := rfl
private def h225 : HereWit := (DF 6)
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_2729 2 [T,F] h225 = true := rfl
private def t226 : ShortTree := (PR 6 0)
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [F,T,F] t226 = true := rfl
private def h228 : HereWit := (DF 5)
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_2729 2 [T,T,F] h228 = true := rfl
private def h230 : HereWit := (DF 6)
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_2729 2 [F,T,T,F] h230 = true := rfl
private def t231 : ShortTree := (SN (some (DF 6)) PF (SN (some (HS (SW 3453 0 1 0 0 [0,6,1,2,7,3,4,5]))) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 6)) PF) PF))) PF) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SL (HS (SW 3454 0 1 0 0 [0,6,1,2,7,3,4,5])))) PF) PF)) PF)))
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [F,F,T,T,F] t231 = true := rfl
private def t232 : ShortTree := (PR 6 0)
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [T,F,T,T,F] t232 = true := rfl
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [F,T,T,F] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t233 : ShortTree := PF
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [T,T,T,F] t233 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t233
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [T,T,F] t227 = true := checkShortTree_node_of h228_ok t229_ok t233_ok
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [T,F] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [F] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def t234 : ShortTree := (PR 6 0)
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [T] t234 = true := rfl
private def t220 : ShortTree := SN none t221 t234
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_2729 2 F [] t220 = true := checkShortTree_node_of rfl t221_ok t234_ok
private theorem st_2729_ok : ∃ st mv, certSigmaS10Tbl.get 2729 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2729) (mv := MF 2 F (LS (SW 3452 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t220) rfl (checkSigmaMove_freeze_of rfl rfl t220_ok)

private def st_2730 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def t235 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (SL (HS (SW 3456 0 1 0 0 [6,0,1,2,7,3,5,4]))) PF))) PF) PF))) (PL 9 1))) (PL 5 1)) (PL 5 1)))
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_2730 2 T [] t235 = true := rfl
private theorem st_2730_ok : ∃ st mv, certSigmaS10Tbl.get 2730 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2730) (mv := MF 2 T (LS (SW 3455 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t235) rfl (checkSigmaMove_freeze_of rfl rfl t235_ok)

private def st_2731 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 3)
private def lst_2731 : SState := ⟨st_2731.frags, setBit4 st_2731.lmask 2⟩
private def d236_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d236_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2731 A0 0 F 3 d236_tl = true := rfl
private def d237_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2731 (A0.setP 0 2) 2 T 5 d237_tl = true := rfl
private def d238 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d238_ok : checkDesubTree certSigmaS10Tbl lst_2731 ((A0.setP 0 2).setS 2 4) d238 = true := rfl
private def d237_l4 : List DesubTree := d238 :: d237_tl
private theorem d237_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2731 (A0.setP 0 2) 2 T 4 d237_l4 = true := checkDesubChildren_cons_of d238_ok d237_tl_ok
private def d239 : DesubTree := (DG 3 0)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl lst_2731 ((A0.setP 0 2).setS 2 3) d239 = true := rfl
private def d237_l3 : List DesubTree := d239 :: d237_l4
private theorem d237_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2731 (A0.setP 0 2) 2 T 3 d237_l3 = true := checkDesubChildren_cons_of d239_ok d237_l4_ok
private def d240 : DesubTree := (DG 3 0)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl lst_2731 ((A0.setP 0 2).setS 2 2) d240 = true := rfl
private def d237_l2 : List DesubTree := d240 :: d237_l3
private theorem d237_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2731 (A0.setP 0 2) 2 T 2 d237_l2 = true := checkDesubChildren_cons_of d240_ok d237_l3_ok
private def d241 : DesubTree := (DG 3 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl lst_2731 ((A0.setP 0 2).setS 2 1) d241 = true := rfl
private def d237_l1 : List DesubTree := d241 :: d237_l2
private theorem d237_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2731 (A0.setP 0 2) 2 T 1 d237_l1 = true := checkDesubChildren_cons_of d241_ok d237_l2_ok
private def d242 : DesubTree := (DG 3 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl lst_2731 ((A0.setP 0 2).setS 2 0) d242 = true := rfl
private def d237_l0 : List DesubTree := d242 :: d237_l1
private theorem d237_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2731 (A0.setP 0 2) 2 T 0 d237_l0 = true := checkDesubChildren_cons_of d242_ok d237_l1_ok
private def d237 : DesubTree := BS 2 d237_l0
private theorem d237_ok : checkDesubTree certSigmaS10Tbl lst_2731 (A0.setP 0 2) d237 = true := checkDesubTree_branchS_of rfl d237_l0_ok
private def d236_l2 : List DesubTree := d237 :: d236_tl
private theorem d236_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2731 A0 0 F 2 d236_l2 = true := checkDesubChildren_cons_of d237_ok d236_tl_ok
private def d243 : DesubTree := (DR 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl lst_2731 (A0.setP 0 1) d243 = true := rfl
private def d236_l1 : List DesubTree := d243 :: d236_l2
private theorem d236_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2731 A0 0 F 1 d236_l1 = true := checkDesubChildren_cons_of d243_ok d236_l2_ok
private def d244 : DesubTree := (DR 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl lst_2731 (A0.setP 0 0) d244 = true := rfl
private def d236_l0 : List DesubTree := d244 :: d236_l1
private theorem d236_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2731 A0 0 F 0 d236_l0 = true := checkDesubChildren_cons_of d244_ok d236_l1_ok
private def d236 : DesubTree := BP 0 d236_l0
private theorem d236_ok : checkDesubTree certSigmaS10Tbl lst_2731 A0 d236 = true := checkDesubTree_branchP_of rfl d236_l0_ok
private def h247 : HereWit := (DF 9)
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_2731 2 [F] h247 = true := rfl
private def h249 : HereWit := (DF 3)
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_2731 2 [F,F] h249 = true := rfl
private def t250 : ShortTree := PF
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,F] t250 = true := rfl
private def h252 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_2731 2 [F,F,T] h252 = true := rfl
private def h254 : HereWit := (DF 9)
private theorem h254_ok : checkHereWit certSigmaS10Tbl st_2731 2 [F,F,T,F] h254 = true := rfl
private def t255 : ShortTree := (PL 9 1)
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,F,F] t255 = true := rfl
private def h257 : HereWit := (DF 3)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_2731 2 [F,F,T,F,T] h257 = true := rfl
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,F,T,F] t258 = true := rfl
private def h260 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_2731 2 [F,F,T,F,T,T] h260 = true := rfl
private def t261 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))))) (SN (some (DF 9)) (SN (some (DF 9)) (SL (DF 3)) PF) PF))) PF)
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,F,T,T,F] t261 = true := rfl
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,F,T,T,T] t262 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t262
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,F,T,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t262_ok
private def t256 : ShortTree := SN (some h257) t258 t259
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,F,T] t256 = true := checkShortTree_node_of h257_ok t258_ok t259_ok
private def t253 : ShortTree := SN (some h254) t255 t256
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,F] t253 = true := checkShortTree_node_of h254_ok t255_ok t256_ok
private def t263 : ShortTree := (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 9 1))) PF) PF)) PF) PF)
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T,T] t263 = true := rfl
private def t251 : ShortTree := SN (some h252) t253 t263
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F,T] t251 = true := checkShortTree_node_of h252_ok t253_ok t263_ok
private def t248 : ShortTree := SN (some h249) t250 t251
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,F] t248 = true := checkShortTree_node_of h249_ok t250_ok t251_ok
private def t264 : ShortTree := (PL 9 1)
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F,T] t264 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t264
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [F] t246 = true := checkShortTree_node_of h247_ok t248_ok t264_ok
private def t265 : ShortTree := (PL 9 1)
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [T] t265 = true := rfl
private def t245 : ShortTree := SN none t246 t265
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_2731 2 T [] t245 = true := checkShortTree_node_of rfl t246_ok t265_ok
private theorem st_2731_ok : ∃ st mv, certSigmaS10Tbl.get 2731 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2731) (mv := MF 2 T (LD d236) t245) rfl (checkSigmaMove_freeze_of rfl d236_ok t245_ok)

private def st_2732 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h268 : HereWit := (DF 9)
private theorem h268_ok : checkHereWit certSigmaS10Tbl st_2732 2 [F] h268 = true := rfl
private def t269 : ShortTree := (PR 3 2)
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [F,F] t269 = true := rfl
private def h271 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_2732 2 [T,F] h271 = true := rfl
private def t272 : ShortTree := (PR 9 1)
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [F,T,F] t272 = true := rfl
private def h274 : HereWit := (DF 3)
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_2732 2 [T,T,F] h274 = true := rfl
private def h276 : HereWit := (DF 9)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_2732 2 [F,T,T,F] h276 = true := rfl
private def t277 : ShortTree := (SN (some (DF 9)) PF (SN (some (HS (SW 3458 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (HS (SW 3459 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF)) PF)))
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [F,F,T,T,F] t277 = true := rfl
private def t278 : ShortTree := (PR 9 1)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [T,F,T,T,F] t278 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [F,T,T,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [T,T,T,F] t279 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t279
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [T,T,F] t273 = true := checkShortTree_node_of h274_ok t275_ok t279_ok
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [T,F] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [F] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t280 : ShortTree := (PR 9 1)
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [T] t280 = true := rfl
private def t266 : ShortTree := SN none t267 t280
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_2732 2 F [] t266 = true := checkShortTree_node_of rfl t267_ok t280_ok
private theorem st_2732_ok : ∃ st mv, certSigmaS10Tbl.get 2732 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2732) (mv := MF 2 F (LS (SW 3457 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t266) rfl (checkSigmaMove_freeze_of rfl rfl t266_ok)

private def st_2733 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t281 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (SL (HS (SW 3461 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1)))
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_2733 1 T [] t281 = true := rfl
private theorem st_2733_ok : ∃ st mv, certSigmaS10Tbl.get 2733 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2733) (mv := MF 1 T (LS (SW 3460 0 1 0 0 [0,1,2,3,4,5,6,7])) t281) rfl (checkSigmaMove_freeze_of rfl rfl t281_ok)

private def st_2734 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def t283 : ShortTree := (PL 9 1)
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_2734 2 T [F] t283 = true := rfl
private def h285 : HereWit := (DF 9)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_2734 2 [T] h285 = true := rfl
private def h287 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_2734 2 [T,F] h287 = true := rfl
private def t288 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (PL 9 1) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 9)) (SL (HS (SW 3463 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF))) PF) PF))) (PL 9 1)))
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_2734 2 T [T,F,F] t288 = true := rfl
private def t289 : ShortTree := (PL 3 1)
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_2734 2 T [T,F,T] t289 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t289
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_2734 2 T [T,F] t286 = true := checkShortTree_node_of h287_ok t288_ok t289_ok
private def t290 : ShortTree := (PL 3 1)
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_2734 2 T [T,T] t290 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t290
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2734 2 T [T] t284 = true := checkShortTree_node_of h285_ok t286_ok t290_ok
private def t282 : ShortTree := SN none t283 t284
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_2734 2 T [] t282 = true := checkShortTree_node_of rfl t283_ok t284_ok
private theorem st_2734_ok : ∃ st mv, certSigmaS10Tbl.get 2734 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2734) (mv := MF 2 T (LS (SW 3462 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t282) rfl (checkSigmaMove_freeze_of rfl rfl t282_ok)

private def st_2735 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t291 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (SL (HS (SW 3465 0 0 0 0 [4,0,1,3,2]))) PF))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1)))
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_2735 1 T [] t291 = true := rfl
private theorem st_2735_ok : ∃ st mv, certSigmaS10Tbl.get 2735 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2735) (mv := MF 1 T (LS (SW 3464 1 0 0 0 [4,6,7,5,0,3,1,2])) t291) rfl (checkSigmaMove_freeze_of rfl rfl t291_ok)

private def st_2736 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 3)
private def h294 : HereWit := (DF 6)
private theorem h294_ok : checkHereWit certSigmaS10Tbl st_2736 2 [F] h294 = true := rfl
private def h296 : HereWit := (DF 5)
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_2736 2 [F,F] h296 = true := rfl
private def t297 : ShortTree := PF
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,F] t297 = true := rfl
private def h299 : HereWit := (DF 6)
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_2736 2 [F,F,T] h299 = true := rfl
private def h301 : HereWit := (DF 6)
private theorem h301_ok : checkHereWit certSigmaS10Tbl st_2736 2 [F,F,T,F] h301 = true := rfl
private def t302 : ShortTree := (PL 6 0)
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,F,F] t302 = true := rfl
private def h304 : HereWit := (DF 5)
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_2736 2 [F,F,T,F,T] h304 = true := rfl
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,F,T,F] t305 = true := rfl
private def h307 : HereWit := (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h307_ok : checkHereWit certSigmaS10Tbl st_2736 2 [F,F,T,F,T,T] h307 = true := rfl
private def t308 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0)]))))) (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) PF))) PF)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,F,T,T,F] t308 = true := rfl
private def t309 : ShortTree := PF
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,F,T,T,T] t309 = true := rfl
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,F,T,T] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t303 : ShortTree := SN (some h304) t305 t306
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,F,T] t303 = true := checkShortTree_node_of h304_ok t305_ok t306_ok
private def t300 : ShortTree := SN (some h301) t302 t303
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,F] t300 = true := checkShortTree_node_of h301_ok t302_ok t303_ok
private def t310 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T,T] t310 = true := rfl
private def t298 : ShortTree := SN (some h299) t300 t310
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F,T] t298 = true := checkShortTree_node_of h299_ok t300_ok t310_ok
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,F] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t311 : ShortTree := (PL 9 1)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F,T] t311 = true := rfl
private def t293 : ShortTree := SN (some h294) t295 t311
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [F] t293 = true := checkShortTree_node_of h294_ok t295_ok t311_ok
private def t312 : ShortTree := (PL 9 1)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [T] t312 = true := rfl
private def t292 : ShortTree := SN none t293 t312
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2736 2 T [] t292 = true := checkShortTree_node_of rfl t293_ok t312_ok
private theorem st_2736_ok : ∃ st mv, certSigmaS10Tbl.get 2736 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2736) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t292) rfl (checkSigmaMove_freeze_of rfl rfl t292_ok)

private def st_2737 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h315 : HereWit := (DF 6)
private theorem h315_ok : checkHereWit certSigmaS10Tbl st_2737 2 [F] h315 = true := rfl
private def t316 : ShortTree := (PR 5 2)
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [F,F] t316 = true := rfl
private def h318 : HereWit := (DF 6)
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_2737 2 [T,F] h318 = true := rfl
private def t319 : ShortTree := (PR 6 0)
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [F,T,F] t319 = true := rfl
private def h321 : HereWit := (DF 5)
private theorem h321_ok : checkHereWit certSigmaS10Tbl st_2737 2 [T,T,F] h321 = true := rfl
private def h323 : HereWit := (DF 6)
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_2737 2 [F,T,T,F] h323 = true := rfl
private def t324 : ShortTree := (SN (some (DF 6)) PF (SN (some (HS (SW 3467 0 1 0 0 [0,6,1,2,3,7,4,5]))) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 6)) PF) PF))) PF) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SL (HS (SW 3468 0 1 0 0 [0,6,1,2,3,7,4,5])))) PF) PF)) PF)))
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [F,F,T,T,F] t324 = true := rfl
private def t325 : ShortTree := (PR 6 0)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [T,F,T,T,F] t325 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t325
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [F,T,T,F] t322 = true := checkShortTree_node_of h323_ok t324_ok t325_ok
private def t326 : ShortTree := PF
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [T,T,T,F] t326 = true := rfl
private def t320 : ShortTree := SN (some h321) t322 t326
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [T,T,F] t320 = true := checkShortTree_node_of h321_ok t322_ok t326_ok
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [T,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [F] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t327 : ShortTree := (PR 6 0)
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [T] t327 = true := rfl
private def t313 : ShortTree := SN none t314 t327
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_2737 2 F [] t313 = true := checkShortTree_node_of rfl t314_ok t327_ok
private theorem st_2737_ok : ∃ st mv, certSigmaS10Tbl.get 2737 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2737) (mv := MF 2 F (LS (SW 3466 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t313) rfl (checkSigmaMove_freeze_of rfl rfl t313_ok)

private def st_2738 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t328 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (SL (HS (SW 3470 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1)))
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2738 1 T [] t328 = true := rfl
private theorem st_2738_ok : ∃ st mv, certSigmaS10Tbl.get 2738 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2738) (mv := MF 1 T (LS (SW 3469 1 0 0 0 [4,6,7,5,0,1,3,2])) t328) rfl (checkSigmaMove_freeze_of rfl rfl t328_ok)

private def st_2739 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t329 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 2742 0 0 0 0 [0,4,1,2,3]))) PF))) PF) PF))) (PL 8 1))) (PL 4 0)) (PL 4 0)))
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2739 1 T [] t329 = true := rfl
private theorem st_2739_ok : ∃ st mv, certSigmaS10Tbl.get 2739 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2739) (mv := MF 1 T (LS (SW 3471 1 0 0 0 [4,5,7,8,6,0,1,2,3])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def st_2740 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def t330 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (HS (SW 3473 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PR 7 0) (SN (some (DF 6)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SL (DF 6)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_2740 2 F [] t330 = true := rfl
private theorem st_2740_ok : ∃ st mv, certSigmaS10Tbl.get 2740 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2740) (mv := MF 2 F (LS (SW 3472 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t330) rfl (checkSigmaMove_freeze_of rfl rfl t330_ok)

private def sl0 : List SigmaMove := [
  (MF 1 F (LS (SW 3474 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3475 0 0 0 0 [4,0,1,3,2]))) (PR 5 0) (PR 4 0))) PF) (PR 3 2))) (PR 4 0))),
  (MF 0 F (LS (SW 3476 0 0 0 0 [0,1,2,3,4])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2741 sl0 = true := rfl

private def st_2743 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h333 : HereWit := (DF 1)
private theorem h333_ok : checkHereWit certSigmaS10Tbl st_2743 3 [F] h333 = true := rfl
private def t334 : ShortTree := (PL 1 1)
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,F] t334 = true := rfl
private def h336 : HereWit := (DF 4)
private theorem h336_ok : checkHereWit certSigmaS10Tbl st_2743 3 [F,T] h336 = true := rfl
private def t337 : ShortTree := (PL 4 1)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,F] t337 = true := rfl
private def h339 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(DR 8),(DR 0)]))
private theorem h339_ok : checkHereWit certSigmaS10Tbl st_2743 3 [F,T,T] h339 = true := rfl
private def h341 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(DR 8),(DR 0)]))
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_2743 3 [F,T,T,F] h341 = true := rfl
private def h343 : HereWit := (DF 1)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_2743 3 [F,T,T,F,F] h343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,F,F,F] t344 = true := rfl
private def h346 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(DR 8),(DR 0)]))
private theorem h346_ok : checkHereWit certSigmaS10Tbl st_2743 3 [F,T,T,F,F,T] h346 = true := rfl
private def t347 : ShortTree := (SN (some (DF 4)) (PL 4 1) (PL 1 1))
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,F,F,T,F] t347 = true := rfl
private def t348 : ShortTree := (PL 1 1)
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,F,F,T,T] t348 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t348
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,F,F,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t348_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,F,F] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t349 : ShortTree := PF
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,F,T] t349 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t349
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,F] t340 = true := checkShortTree_node_of h341_ok t342_ok t349_ok
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T,T] t350 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t350
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T,T] t338 = true := checkShortTree_node_of h339_ok t340_ok t350_ok
private def t335 : ShortTree := SN (some h336) t337 t338
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F,T] t335 = true := checkShortTree_node_of h336_ok t337_ok t338_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [F] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def h352 : HereWit := (HS (SW 3741 0 1 2 0 [8,1,0,2,4,3,9,5,6,7]))
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T] h352 = true := rfl
private def h354 : HereWit := (HD (BP 0 [(DR 8),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 5 0),(DG 1 0),(DG 5 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h354_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F] h354 = true := rfl
private def h356 : HereWit := (DF 1)
private theorem h356_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F] h356 = true := rfl
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,F] t357 = true := rfl
private def h359 : HereWit := (HD (BP 0 [(DR 8),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 5 0),(DG 1 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h359_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T] h359 = true := rfl
private def h361 : HereWit := (DF 1)
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,F] h361 = true := rfl
private def t362 : ShortTree := (PL 1 1)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,F] t362 = true := rfl
private def h364 : HereWit := (DF 1)
private theorem h364_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,F,T] h364 = true := rfl
private def t365 : ShortTree := PF
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,T,F] t365 = true := rfl
private def h367 : HereWit := (HD (BP 0 [(DR 8),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 5 0),(DG 1 0),(DG 5 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,F,T,T] h367 = true := rfl
private def h369 : HereWit := (HD (BP 0 [(DR 8),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 5 0),(DG 1 0),(DG 5 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h369_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,F,T,T,F] h369 = true := rfl
private def t370 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (HD (BS 0 [(DL 8),(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))) (SL (HS (SW 2744 2 1 0 0 [9,7,6,5,3,4,2,8,0,1]))) PF)))
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,T,T,F,F] t370 = true := rfl
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,T,T,F,T] t371 = true := rfl
private def t368 : ShortTree := SN (some h369) t370 t371
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,T,T,F] t368 = true := checkShortTree_node_of h369_ok t370_ok t371_ok
private def t372 : ShortTree := PF
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,T,T,T] t372 = true := rfl
private def t366 : ShortTree := SN (some h367) t368 t372
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,T,T] t366 = true := checkShortTree_node_of h367_ok t368_ok t372_ok
private def t363 : ShortTree := SN (some h364) t365 t366
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F,T] t363 = true := checkShortTree_node_of h364_ok t365_ok t366_ok
private def t360 : ShortTree := SN (some h361) t362 t363
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,F] t360 = true := checkShortTree_node_of h361_ok t362_ok t363_ok
private def h374 : HereWit := (HD (BS 0 [(DL 8),(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,T] h374 = true := rfl
private def h376 : HereWit := (HS (SW 2745 2 1 0 0 [9,7,6,5,3,4,2,8,0,1]))
private theorem h376_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,T,F] h376 = true := rfl
private def h378 : HereWit := (DF 1)
private theorem h378_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,T,F,F] h378 = true := rfl
private def t379 : ShortTree := PF
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,F,F] t379 = true := rfl
private def h381 : HereWit := (HD (BP 0 [(DR 8),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 5 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h381_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,T,F,F,T] h381 = true := rfl
private def h383 : HereWit := (HD (BP 0 [(DR 8),(DR 8),(DR 0),(DR 8),(DR 0),(DR 0),(DR 8),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 5 0),(DG 1 0),(DG 1 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_2743 3 [T,F,F,T,T,F,F,T,F] h383 = true := rfl
private def t384 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 0 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 8)]))) (SL (DF 1)) (PL 1 1)))
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,F,T,F,F] t384 = true := rfl
private def t385 : ShortTree := PF
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,F,T,F,T] t385 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,F,T,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,F,T,T] t386 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t386
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,F,T] t380 = true := checkShortTree_node_of h381_ok t382_ok t386_ok
private def t377 : ShortTree := SN (some h378) t379 t380
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,F] t377 = true := checkShortTree_node_of h378_ok t379_ok t380_ok
private def t387 : ShortTree := PF
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F,T] t387 = true := rfl
private def t375 : ShortTree := SN (some h376) t377 t387
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,F] t375 = true := checkShortTree_node_of h376_ok t377_ok t387_ok
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T,T] t388 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t388
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T,T] t373 = true := checkShortTree_node_of h374_ok t375_ok t388_ok
private def t358 : ShortTree := SN (some h359) t360 t373
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F,T] t358 = true := checkShortTree_node_of h359_ok t360_ok t373_ok
private def t355 : ShortTree := SN (some h356) t357 t358
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,F] t355 = true := checkShortTree_node_of h356_ok t357_ok t358_ok
private def t389 : ShortTree := (PL 4 1)
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F,T] t389 = true := rfl
private def t353 : ShortTree := SN (some h354) t355 t389
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,F] t353 = true := checkShortTree_node_of h354_ok t355_ok t389_ok
private def t390 : ShortTree := (PL 4 1)
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T,T] t390 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t390
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [T] t351 = true := checkShortTree_node_of h352_ok t353_ok t390_ok
private def t331 : ShortTree := SN none t332 t351
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_2743 3 T [] t331 = true := checkShortTree_node_of rfl t332_ok t351_ok
private theorem st_2743_ok : ∃ st mv, certSigmaS10Tbl.get 2743 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2743) (mv := MF 3 T (LS (SW 3477 0 3 1 2 [1,0,8,9,2,4,3,5,7,6])) t331) rfl (checkSigmaMove_freeze_of rfl rfl t331_ok)

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 3478 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 7 0))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2744 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 2 T (LS (SW 3479 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (PL 9 1))) PF) PF))) (PL 9 1))) (PL 3 1)) (PL 3 1))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2745 sl2 = true := rfl

private def st_2746 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h393 : HereWit := (DF 2)
private theorem h393_ok : checkHereWit certSigmaS10Tbl st_2746 2 [F] h393 = true := rfl
private def t394 : ShortTree := (PR 2 2)
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [F,F] t394 = true := rfl
private def h396 : HereWit := (DF 7)
private theorem h396_ok : checkHereWit certSigmaS10Tbl st_2746 2 [T,F] h396 = true := rfl
private def t397 : ShortTree := (PR 7 0)
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [F,T,F] t397 = true := rfl
private def h399 : HereWit := (DF 6)
private theorem h399_ok : checkHereWit certSigmaS10Tbl st_2746 2 [T,T,F] h399 = true := rfl
private def h401 : HereWit := (DF 7)
private theorem h401_ok : checkHereWit certSigmaS10Tbl st_2746 2 [F,T,T,F] h401 = true := rfl
private def t402 : ShortTree := (SN (some (DF 2)) PF (SN (some (HS (SW 3481 0 1 0 0 [0,7,2,1,3,4,5,6]))) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 3482 0 1 0 0 [0,7,2,1,3,4,5,6])))) PF) PF)) PF)))
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [F,F,T,T,F] t402 = true := rfl
private def t403 : ShortTree := (PR 7 0)
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [T,F,T,T,F] t403 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t403
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [F,T,T,F] t400 = true := checkShortTree_node_of h401_ok t402_ok t403_ok
private def t404 : ShortTree := PF
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [T,T,T,F] t404 = true := rfl
private def t398 : ShortTree := SN (some h399) t400 t404
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [T,T,F] t398 = true := checkShortTree_node_of h399_ok t400_ok t404_ok
private def t395 : ShortTree := SN (some h396) t397 t398
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [T,F] t395 = true := checkShortTree_node_of h396_ok t397_ok t398_ok
private def t392 : ShortTree := SN (some h393) t394 t395
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [F] t392 = true := checkShortTree_node_of h393_ok t394_ok t395_ok
private def t405 : ShortTree := (PR 7 0)
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [T] t405 = true := rfl
private def t391 : ShortTree := SN none t392 t405
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_2746 2 F [] t391 = true := checkShortTree_node_of rfl t392_ok t405_ok
private theorem st_2746_ok : ∃ st mv, certSigmaS10Tbl.get 2746 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2746) (mv := MF 2 F (LS (SW 3480 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) t391) rfl (checkSigmaMove_freeze_of rfl rfl t391_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 3483 1 0 0 0 [5,6,7,8,0,1,4,2,3])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (PL 8 1))) PF) PF))) (PL 8 1))) (PL 4 1)) (PL 4 1))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2747 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 3484 1 0 0 0 [5,6,7,8,0,1,4,2,3])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 8 1) (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 7 1) (PL 6 0))) PF) PF)) PF) PF))) (PL 4 1)) (PL 4 1))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2748 sl4 = true := rfl

private def st_2749 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def t406 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 3486 0 0 0 0 [0,4,1,3,2]))) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 3409 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2749 1 F [] t406 = true := rfl
private theorem st_2749_ok : ∃ st mv, certSigmaS10Tbl.get 2749 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2749) (mv := MF 1 F (LS (SW 3485 1 0 0 0 [4,5,7,6,0,1,3,2])) t406) rfl (checkSigmaMove_freeze_of rfl rfl t406_ok)

private def st_2750 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F])] 3)
private def t407 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 6)) (SN (some (DF 7)) (SN (some (DF 2)) PF (SN (some (HS (SW 3488 0 1 0 0 [7,0,2,1,8,3,4,6,5]))) (PR 7 0) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 3407 0 1 0 0 [7,0,2,1,8,3,4,6,5])))) PF) PF)) PF))) (PR 7 0)) PF))) (PR 7 0))
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2750 2 F [] t407 = true := rfl
private theorem st_2750_ok : ∃ st mv, certSigmaS10Tbl.get 2750 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2750) (mv := MF 2 F (LS (SW 3487 0 2 1 0 [0,1,2,7,8,9,3,4,6,5])) t407) rfl (checkSigmaMove_freeze_of rfl rfl t407_ok)

private def sl5 : List SigmaMove := [
  (MF 1 F (LS (SW 3489 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 2697 0 0 0 0 [4,0,1,3,2]))) (PR 4 0) (PR 6 1))) PF) (PR 3 2))) (PR 4 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2751 sl5 = true := rfl

private def st_2752 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h410 : HereWit := (HS (SW 3811 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F] h410 = true := rfl
private def h412 : HereWit := (DF 2)
private theorem h412_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F] h412 = true := rfl
private def t413 : ShortTree := PF
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,F] t413 = true := rfl
private def h415 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8)]))
private theorem h415_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T] h415 = true := rfl
private def h417 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h417_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F] h417 = true := rfl
private def h419 : HereWit := (DF 2)
private theorem h419_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F] h419 = true := rfl
private def t420 : ShortTree := PF
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,F] t420 = true := rfl
private def h422 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8)]))
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T] h422 = true := rfl
private def h424 : HereWit := (DF 2)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,F] h424 = true := rfl
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,F] t425 = true := rfl
private def h427 : HereWit := (DF 2)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,F,T] h427 = true := rfl
private def t428 : ShortTree := PF
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,T,F] t428 = true := rfl
private def h430 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,F,T,T] h430 = true := rfl
private def h432 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,F,T,T,F] h432 = true := rfl
private def t433 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8)]))))
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,T,T,F,F] t433 = true := rfl
private def t434 : ShortTree := PF
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,T,T,F,T] t434 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t434
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,T,T,F] t431 = true := checkShortTree_node_of h432_ok t433_ok t434_ok
private def t435 : ShortTree := PF
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,T,T,T] t435 = true := rfl
private def t429 : ShortTree := SN (some h430) t431 t435
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,T,T] t429 = true := checkShortTree_node_of h430_ok t431_ok t435_ok
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def h437 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,T] h437 = true := rfl
private def h439 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h439_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,T,F] h439 = true := rfl
private def h441 : HereWit := (DF 2)
private theorem h441_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,T,F,F] h441 = true := rfl
private def t442 : ShortTree := PF
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,F,F,F] t442 = true := rfl
private def h444 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,F,T,T,F,F,T] h444 = true := rfl
private def t445 : ShortTree := (SN (some (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8)]))) (SL (DF 2)) PF)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,F,F,T,F] t445 = true := rfl
private def t446 : ShortTree := PF
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,F,F,T,T] t446 = true := rfl
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,F,F,T] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t440 : ShortTree := SN (some h441) t442 t443
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,F,F] t440 = true := checkShortTree_node_of h441_ok t442_ok t443_ok
private def t447 : ShortTree := PF
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,F,T] t447 = true := rfl
private def t438 : ShortTree := SN (some h439) t440 t447
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,F] t438 = true := checkShortTree_node_of h439_ok t440_ok t447_ok
private def t448 : ShortTree := PF
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T,T] t448 = true := rfl
private def t436 : ShortTree := SN (some h437) t438 t448
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T,T] t436 = true := checkShortTree_node_of h437_ok t438_ok t448_ok
private def t421 : ShortTree := SN (some h422) t423 t436
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F,T] t421 = true := checkShortTree_node_of h422_ok t423_ok t436_ok
private def t418 : ShortTree := SN (some h419) t420 t421
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,F] t418 = true := checkShortTree_node_of h419_ok t420_ok t421_ok
private def h450 : HereWit := (DF 2)
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,T] h450 = true := rfl
private def t451 : ShortTree := PF
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,F] t451 = true := rfl
private def h453 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,T,T] h453 = true := rfl
private def h455 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])]))
private theorem h455_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,T,T,F] h455 = true := rfl
private def h457 : HereWit := (DF 2)
private theorem h457_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,T,T,F,F] h457 = true := rfl
private def t458 : ShortTree := PF
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,F] t458 = true := rfl
private def h460 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8)]))
private theorem h460_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,T,T,F,F,T] h460 = true := rfl
private def t461 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))))
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,T,F] t461 = true := rfl
private def h463 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,T,T,F,F,T,T] h463 = true := rfl
private def h465 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,F,T,T,F,F,T,T,F] h465 = true := rfl
private def t466 : ShortTree := (SL (DF 2))
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,T,T,F,F] t466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,T,T,F,T] t467 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,T,T,F] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t468 : ShortTree := PF
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,T,T,T] t468 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t468
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,T,T] t462 = true := checkShortTree_node_of h463_ok t464_ok t468_ok
private def t459 : ShortTree := SN (some h460) t461 t462
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F,T] t459 = true := checkShortTree_node_of h460_ok t461_ok t462_ok
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,F] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t469 : ShortTree := PF
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F,T] t469 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t469
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,F] t454 = true := checkShortTree_node_of h455_ok t456_ok t469_ok
private def t470 : ShortTree := PF
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T,T] t470 = true := rfl
private def t452 : ShortTree := SN (some h453) t454 t470
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T,T] t452 = true := checkShortTree_node_of h453_ok t454_ok t470_ok
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F,T] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def t416 : ShortTree := SN (some h417) t418 t449
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,F] t416 = true := checkShortTree_node_of h417_ok t418_ok t449_ok
private def h472 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h472_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T] h472 = true := rfl
private def h474 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h474_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T,F] h474 = true := rfl
private def h476 : HereWit := (DF 2)
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T,F,F] h476 = true := rfl
private def t477 : ShortTree := PF
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,F] t477 = true := rfl
private def h479 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T,F,F,T] h479 = true := rfl
private def h481 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])]))
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T,F,F,T,F] h481 = true := rfl
private def h483 : HereWit := (DF 2)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T,F,F,T,F,F] h483 = true := rfl
private def t484 : ShortTree := PF
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,F,F] t484 = true := rfl
private def h486 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8)]))
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T,F,F,T,F,F,T] h486 = true := rfl
private def t487 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,F,T,F] t487 = true := rfl
private def h489 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h489_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,F,T,T,F,F,T,F,F,T,T] h489 = true := rfl
private def t490 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t490 = true := rfl
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t491 = true := rfl
private def t488 : ShortTree := SN (some h489) t490 t491
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,F,T,T] t488 = true := checkShortTree_node_of h489_ok t490_ok t491_ok
private def t485 : ShortTree := SN (some h486) t487 t488
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,F,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t488_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t492 : ShortTree := PF
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F,T] t492 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t492
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,F] t480 = true := checkShortTree_node_of h481_ok t482_ok t492_ok
private def t493 : ShortTree := PF
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T,T] t493 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t493
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F,T] t478 = true := checkShortTree_node_of h479_ok t480_ok t493_ok
private def t475 : ShortTree := SN (some h476) t477 t478
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,F] t475 = true := checkShortTree_node_of h476_ok t477_ok t478_ok
private def t494 : ShortTree := PF
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F,T] t494 = true := rfl
private def t473 : ShortTree := SN (some h474) t475 t494
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,F] t473 = true := checkShortTree_node_of h474_ok t475_ok t494_ok
private def t495 : ShortTree := PF
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T,T] t495 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t495
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T,T] t471 = true := checkShortTree_node_of h472_ok t473_ok t495_ok
private def t414 : ShortTree := SN (some h415) t416 t471
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F,T] t414 = true := checkShortTree_node_of h415_ok t416_ok t471_ok
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,F] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def h497 : HereWit := (DF 2)
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T] h497 = true := rfl
private def t498 : ShortTree := (PL 2 1)
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,F] t498 = true := rfl
private def h500_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F]] [] [T]),(SF [1] [] [F,T,T,F] [T,F,T,T,F]),(SF [2] [] [F,T,T,F] [T,F,T,T,F])] 7)
private def d501_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS10Tbl h500_st A0 1 F 3 d501_tl = true := rfl
private def d502_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d502_tl_ok : checkDesubChildren certSigmaS10Tbl h500_st (A0.setP 1 2) 0 T 5 d502_tl = true := rfl
private def d503 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d503_ok : checkDesubTree certSigmaS10Tbl h500_st ((A0.setP 1 2).setS 0 4) d503 = true := rfl
private def d502_l4 : List DesubTree := d503 :: d502_tl
private theorem d502_l4_ok : checkDesubChildren certSigmaS10Tbl h500_st (A0.setP 1 2) 0 T 4 d502_l4 = true := checkDesubChildren_cons_of d503_ok d502_tl_ok
private def d504 : DesubTree := (DG 0 1)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl h500_st ((A0.setP 1 2).setS 0 3) d504 = true := rfl
private def d502_l3 : List DesubTree := d504 :: d502_l4
private theorem d502_l3_ok : checkDesubChildren certSigmaS10Tbl h500_st (A0.setP 1 2) 0 T 3 d502_l3 = true := checkDesubChildren_cons_of d504_ok d502_l4_ok
private def d505 : DesubTree := (DG 0 1)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl h500_st ((A0.setP 1 2).setS 0 2) d505 = true := rfl
private def d502_l2 : List DesubTree := d505 :: d502_l3
private theorem d502_l2_ok : checkDesubChildren certSigmaS10Tbl h500_st (A0.setP 1 2) 0 T 2 d502_l2 = true := checkDesubChildren_cons_of d505_ok d502_l3_ok
private def d506 : DesubTree := (DG 0 1)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl h500_st ((A0.setP 1 2).setS 0 1) d506 = true := rfl
private def d502_l1 : List DesubTree := d506 :: d502_l2
private theorem d502_l1_ok : checkDesubChildren certSigmaS10Tbl h500_st (A0.setP 1 2) 0 T 1 d502_l1 = true := checkDesubChildren_cons_of d506_ok d502_l2_ok
private def d507 : DesubTree := (DG 0 1)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl h500_st ((A0.setP 1 2).setS 0 0) d507 = true := rfl
private def d502_l0 : List DesubTree := d507 :: d502_l1
private theorem d502_l0_ok : checkDesubChildren certSigmaS10Tbl h500_st (A0.setP 1 2) 0 T 0 d502_l0 = true := checkDesubChildren_cons_of d507_ok d502_l1_ok
private def d502 : DesubTree := BS 0 d502_l0
private theorem d502_ok : checkDesubTree certSigmaS10Tbl h500_st (A0.setP 1 2) d502 = true := checkDesubTree_branchS_of rfl d502_l0_ok
private def d501_l2 : List DesubTree := d502 :: d501_tl
private theorem d501_l2_ok : checkDesubChildren certSigmaS10Tbl h500_st A0 1 F 2 d501_l2 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d508 : DesubTree := (DR 3)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl h500_st (A0.setP 1 1) d508 = true := rfl
private def d501_l1 : List DesubTree := d508 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS10Tbl h500_st A0 1 F 1 d501_l1 = true := checkDesubChildren_cons_of d508_ok d501_l2_ok
private def d509 : DesubTree := (DR 3)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl h500_st (A0.setP 1 0) d509 = true := rfl
private def d501_l0 : List DesubTree := d509 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS10Tbl h500_st A0 1 F 0 d501_l0 = true := checkDesubChildren_cons_of d509_ok d501_l1_ok
private def d501 : DesubTree := BP 1 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS10Tbl h500_st A0 d501 = true := checkDesubTree_branchP_of rfl d501_l0_ok
private def h500 : HereWit := HD d501
private theorem h500_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T] h500 = true := checkHereWit_deadDesub_of (st' := h500_st) rfl d501_ok
private def h511_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T]),(SF [1] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F])] 7)
private def d512_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d512_tl_ok : checkDesubChildren certSigmaS10Tbl h511_st A0 1 F 3 d512_tl = true := rfl
private def d513_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d513_tl_ok : checkDesubChildren certSigmaS10Tbl h511_st (A0.setP 1 2) 0 T 5 d513_tl = true := rfl
private def d514 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d514_ok : checkDesubTree certSigmaS10Tbl h511_st ((A0.setP 1 2).setS 0 4) d514 = true := rfl
private def d513_l4 : List DesubTree := d514 :: d513_tl
private theorem d513_l4_ok : checkDesubChildren certSigmaS10Tbl h511_st (A0.setP 1 2) 0 T 4 d513_l4 = true := checkDesubChildren_cons_of d514_ok d513_tl_ok
private def d515 : DesubTree := (DG 0 1)
private theorem d515_ok : checkDesubTree certSigmaS10Tbl h511_st ((A0.setP 1 2).setS 0 3) d515 = true := rfl
private def d513_l3 : List DesubTree := d515 :: d513_l4
private theorem d513_l3_ok : checkDesubChildren certSigmaS10Tbl h511_st (A0.setP 1 2) 0 T 3 d513_l3 = true := checkDesubChildren_cons_of d515_ok d513_l4_ok
private def d516 : DesubTree := (DG 0 1)
private theorem d516_ok : checkDesubTree certSigmaS10Tbl h511_st ((A0.setP 1 2).setS 0 2) d516 = true := rfl
private def d513_l2 : List DesubTree := d516 :: d513_l3
private theorem d513_l2_ok : checkDesubChildren certSigmaS10Tbl h511_st (A0.setP 1 2) 0 T 2 d513_l2 = true := checkDesubChildren_cons_of d516_ok d513_l3_ok
private def d517 : DesubTree := (DG 0 1)
private theorem d517_ok : checkDesubTree certSigmaS10Tbl h511_st ((A0.setP 1 2).setS 0 1) d517 = true := rfl
private def d513_l1 : List DesubTree := d517 :: d513_l2
private theorem d513_l1_ok : checkDesubChildren certSigmaS10Tbl h511_st (A0.setP 1 2) 0 T 1 d513_l1 = true := checkDesubChildren_cons_of d517_ok d513_l2_ok
private def d518 : DesubTree := (DG 0 1)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl h511_st ((A0.setP 1 2).setS 0 0) d518 = true := rfl
private def d513_l0 : List DesubTree := d518 :: d513_l1
private theorem d513_l0_ok : checkDesubChildren certSigmaS10Tbl h511_st (A0.setP 1 2) 0 T 0 d513_l0 = true := checkDesubChildren_cons_of d518_ok d513_l1_ok
private def d513 : DesubTree := BS 0 d513_l0
private theorem d513_ok : checkDesubTree certSigmaS10Tbl h511_st (A0.setP 1 2) d513 = true := checkDesubTree_branchS_of rfl d513_l0_ok
private def d512_l2 : List DesubTree := d513 :: d512_tl
private theorem d512_l2_ok : checkDesubChildren certSigmaS10Tbl h511_st A0 1 F 2 d512_l2 = true := checkDesubChildren_cons_of d513_ok d512_tl_ok
private def d519 : DesubTree := (DR 3)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl h511_st (A0.setP 1 1) d519 = true := rfl
private def d512_l1 : List DesubTree := d519 :: d512_l2
private theorem d512_l1_ok : checkDesubChildren certSigmaS10Tbl h511_st A0 1 F 1 d512_l1 = true := checkDesubChildren_cons_of d519_ok d512_l2_ok
private def d520 : DesubTree := (DR 3)
private theorem d520_ok : checkDesubTree certSigmaS10Tbl h511_st (A0.setP 1 0) d520 = true := rfl
private def d512_l0 : List DesubTree := d520 :: d512_l1
private theorem d512_l0_ok : checkDesubChildren certSigmaS10Tbl h511_st A0 1 F 0 d512_l0 = true := checkDesubChildren_cons_of d520_ok d512_l1_ok
private def d512 : DesubTree := BP 1 d512_l0
private theorem d512_ok : checkDesubTree certSigmaS10Tbl h511_st A0 d512 = true := checkDesubTree_branchP_of rfl d512_l0_ok
private def h511 : HereWit := HD d512
private theorem h511_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F] h511 = true := checkHereWit_deadDesub_of (st' := h511_st) rfl d512_ok
private def h522 : HereWit := (DF 2)
private theorem h522_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F] h522 = true := rfl
private def t523 : ShortTree := PF
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,F] t523 = true := rfl
private def h525_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F])] 7)
private def d526_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d526_tl_ok : checkDesubChildren certSigmaS10Tbl h525_st A0 1 F 3 d526_tl = true := rfl
private def d527_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS10Tbl h525_st (A0.setP 1 2) 0 T 5 d527_tl = true := rfl
private def d528 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d528_ok : checkDesubTree certSigmaS10Tbl h525_st ((A0.setP 1 2).setS 0 4) d528 = true := rfl
private def d527_l4 : List DesubTree := d528 :: d527_tl
private theorem d527_l4_ok : checkDesubChildren certSigmaS10Tbl h525_st (A0.setP 1 2) 0 T 4 d527_l4 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d529 : DesubTree := (DG 0 1)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl h525_st ((A0.setP 1 2).setS 0 3) d529 = true := rfl
private def d527_l3 : List DesubTree := d529 :: d527_l4
private theorem d527_l3_ok : checkDesubChildren certSigmaS10Tbl h525_st (A0.setP 1 2) 0 T 3 d527_l3 = true := checkDesubChildren_cons_of d529_ok d527_l4_ok
private def d530 : DesubTree := (DG 0 1)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl h525_st ((A0.setP 1 2).setS 0 2) d530 = true := rfl
private def d527_l2 : List DesubTree := d530 :: d527_l3
private theorem d527_l2_ok : checkDesubChildren certSigmaS10Tbl h525_st (A0.setP 1 2) 0 T 2 d527_l2 = true := checkDesubChildren_cons_of d530_ok d527_l3_ok
private def d531 : DesubTree := (DG 0 1)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl h525_st ((A0.setP 1 2).setS 0 1) d531 = true := rfl
private def d527_l1 : List DesubTree := d531 :: d527_l2
private theorem d527_l1_ok : checkDesubChildren certSigmaS10Tbl h525_st (A0.setP 1 2) 0 T 1 d527_l1 = true := checkDesubChildren_cons_of d531_ok d527_l2_ok
private def d532 : DesubTree := (DG 0 1)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl h525_st ((A0.setP 1 2).setS 0 0) d532 = true := rfl
private def d527_l0 : List DesubTree := d532 :: d527_l1
private theorem d527_l0_ok : checkDesubChildren certSigmaS10Tbl h525_st (A0.setP 1 2) 0 T 0 d527_l0 = true := checkDesubChildren_cons_of d532_ok d527_l1_ok
private def d527 : DesubTree := BS 0 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS10Tbl h525_st (A0.setP 1 2) d527 = true := checkDesubTree_branchS_of rfl d527_l0_ok
private def d526_l2 : List DesubTree := d527 :: d526_tl
private theorem d526_l2_ok : checkDesubChildren certSigmaS10Tbl h525_st A0 1 F 2 d526_l2 = true := checkDesubChildren_cons_of d527_ok d526_tl_ok
private def d533 : DesubTree := (DR 3)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl h525_st (A0.setP 1 1) d533 = true := rfl
private def d526_l1 : List DesubTree := d533 :: d526_l2
private theorem d526_l1_ok : checkDesubChildren certSigmaS10Tbl h525_st A0 1 F 1 d526_l1 = true := checkDesubChildren_cons_of d533_ok d526_l2_ok
private def d534 : DesubTree := (DR 3)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl h525_st (A0.setP 1 0) d534 = true := rfl
private def d526_l0 : List DesubTree := d534 :: d526_l1
private theorem d526_l0_ok : checkDesubChildren certSigmaS10Tbl h525_st A0 1 F 0 d526_l0 = true := checkDesubChildren_cons_of d534_ok d526_l1_ok
private def d526 : DesubTree := BP 1 d526_l0
private theorem d526_ok : checkDesubTree certSigmaS10Tbl h525_st A0 d526 = true := checkDesubTree_branchP_of rfl d526_l0_ok
private def h525 : HereWit := HD d526
private theorem h525_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T] h525 = true := checkHereWit_deadDesub_of (st' := h525_st) rfl d526_ok
private def h536 : HereWit := (DF 2)
private theorem h536_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,F] h536 = true := rfl
private def t537 : ShortTree := (PL 2 1)
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,F,F] t537 = true := rfl
private def h539 : HereWit := (DF 2)
private theorem h539_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,F,T] h539 = true := rfl
private def t540 : ShortTree := PF
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,F,T,F] t540 = true := rfl
private def h542 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,F,T,T] h542 = true := rfl
private def t543 : ShortTree := (SN (some (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,F,T,T,F] t543 = true := rfl
private def t544 : ShortTree := PF
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,F,T,T,T] t544 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,F,T,T] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def t538 : ShortTree := SN (some h539) t540 t541
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,F,T] t538 = true := checkShortTree_node_of h539_ok t540_ok t541_ok
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,F] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def h546 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h546_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,T] h546 = true := rfl
private def h548 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h548_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,T,F] h548 = true := rfl
private def h550 : HereWit := (DF 2)
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,T,F,F] h550 = true := rfl
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,F,F] t551 = true := rfl
private def h553_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F])] 7)
private def d554_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d554_tl_ok : checkDesubChildren certSigmaS10Tbl h553_st A0 1 F 3 d554_tl = true := rfl
private def d555_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d555_tl_ok : checkDesubChildren certSigmaS10Tbl h553_st (A0.setP 1 2) 0 T 5 d555_tl = true := rfl
private def d556 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d556_ok : checkDesubTree certSigmaS10Tbl h553_st ((A0.setP 1 2).setS 0 4) d556 = true := rfl
private def d555_l4 : List DesubTree := d556 :: d555_tl
private theorem d555_l4_ok : checkDesubChildren certSigmaS10Tbl h553_st (A0.setP 1 2) 0 T 4 d555_l4 = true := checkDesubChildren_cons_of d556_ok d555_tl_ok
private def d557 : DesubTree := (DG 0 1)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl h553_st ((A0.setP 1 2).setS 0 3) d557 = true := rfl
private def d555_l3 : List DesubTree := d557 :: d555_l4
private theorem d555_l3_ok : checkDesubChildren certSigmaS10Tbl h553_st (A0.setP 1 2) 0 T 3 d555_l3 = true := checkDesubChildren_cons_of d557_ok d555_l4_ok
private def d558 : DesubTree := (DG 0 1)
private theorem d558_ok : checkDesubTree certSigmaS10Tbl h553_st ((A0.setP 1 2).setS 0 2) d558 = true := rfl
private def d555_l2 : List DesubTree := d558 :: d555_l3
private theorem d555_l2_ok : checkDesubChildren certSigmaS10Tbl h553_st (A0.setP 1 2) 0 T 2 d555_l2 = true := checkDesubChildren_cons_of d558_ok d555_l3_ok
private def d559 : DesubTree := (DG 0 1)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl h553_st ((A0.setP 1 2).setS 0 1) d559 = true := rfl
private def d555_l1 : List DesubTree := d559 :: d555_l2
private theorem d555_l1_ok : checkDesubChildren certSigmaS10Tbl h553_st (A0.setP 1 2) 0 T 1 d555_l1 = true := checkDesubChildren_cons_of d559_ok d555_l2_ok
private def d560 : DesubTree := (DG 0 1)
private theorem d560_ok : checkDesubTree certSigmaS10Tbl h553_st ((A0.setP 1 2).setS 0 0) d560 = true := rfl
private def d555_l0 : List DesubTree := d560 :: d555_l1
private theorem d555_l0_ok : checkDesubChildren certSigmaS10Tbl h553_st (A0.setP 1 2) 0 T 0 d555_l0 = true := checkDesubChildren_cons_of d560_ok d555_l1_ok
private def d555 : DesubTree := BS 0 d555_l0
private theorem d555_ok : checkDesubTree certSigmaS10Tbl h553_st (A0.setP 1 2) d555 = true := checkDesubTree_branchS_of rfl d555_l0_ok
private def d554_l2 : List DesubTree := d555 :: d554_tl
private theorem d554_l2_ok : checkDesubChildren certSigmaS10Tbl h553_st A0 1 F 2 d554_l2 = true := checkDesubChildren_cons_of d555_ok d554_tl_ok
private def d561 : DesubTree := (DR 3)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl h553_st (A0.setP 1 1) d561 = true := rfl
private def d554_l1 : List DesubTree := d561 :: d554_l2
private theorem d554_l1_ok : checkDesubChildren certSigmaS10Tbl h553_st A0 1 F 1 d554_l1 = true := checkDesubChildren_cons_of d561_ok d554_l2_ok
private def d562 : DesubTree := (DR 3)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl h553_st (A0.setP 1 0) d562 = true := rfl
private def d554_l0 : List DesubTree := d562 :: d554_l1
private theorem d554_l0_ok : checkDesubChildren certSigmaS10Tbl h553_st A0 1 F 0 d554_l0 = true := checkDesubChildren_cons_of d562_ok d554_l1_ok
private def d554 : DesubTree := BP 1 d554_l0
private theorem d554_ok : checkDesubTree certSigmaS10Tbl h553_st A0 d554 = true := checkDesubTree_branchP_of rfl d554_l0_ok
private def h553 : HereWit := HD d554
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,T,F,F,T] h553 = true := checkHereWit_deadDesub_of (st' := h553_st) rfl d554_ok
private def h564_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 7)
private def d565_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d565_tl_ok : checkDesubChildren certSigmaS10Tbl h564_st A0 1 F 3 d565_tl = true := rfl
private def d566_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS10Tbl h564_st (A0.setP 1 2) 0 T 5 d566_tl = true := rfl
private def d567 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d567_ok : checkDesubTree certSigmaS10Tbl h564_st ((A0.setP 1 2).setS 0 4) d567 = true := rfl
private def d566_l4 : List DesubTree := d567 :: d566_tl
private theorem d566_l4_ok : checkDesubChildren certSigmaS10Tbl h564_st (A0.setP 1 2) 0 T 4 d566_l4 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d568 : DesubTree := (DG 0 1)
private theorem d568_ok : checkDesubTree certSigmaS10Tbl h564_st ((A0.setP 1 2).setS 0 3) d568 = true := rfl
private def d566_l3 : List DesubTree := d568 :: d566_l4
private theorem d566_l3_ok : checkDesubChildren certSigmaS10Tbl h564_st (A0.setP 1 2) 0 T 3 d566_l3 = true := checkDesubChildren_cons_of d568_ok d566_l4_ok
private def d569 : DesubTree := (DG 0 1)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl h564_st ((A0.setP 1 2).setS 0 2) d569 = true := rfl
private def d566_l2 : List DesubTree := d569 :: d566_l3
private theorem d566_l2_ok : checkDesubChildren certSigmaS10Tbl h564_st (A0.setP 1 2) 0 T 2 d566_l2 = true := checkDesubChildren_cons_of d569_ok d566_l3_ok
private def d570 : DesubTree := (DG 0 1)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl h564_st ((A0.setP 1 2).setS 0 1) d570 = true := rfl
private def d566_l1 : List DesubTree := d570 :: d566_l2
private theorem d566_l1_ok : checkDesubChildren certSigmaS10Tbl h564_st (A0.setP 1 2) 0 T 1 d566_l1 = true := checkDesubChildren_cons_of d570_ok d566_l2_ok
private def d571 : DesubTree := (DG 0 1)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl h564_st ((A0.setP 1 2).setS 0 0) d571 = true := rfl
private def d566_l0 : List DesubTree := d571 :: d566_l1
private theorem d566_l0_ok : checkDesubChildren certSigmaS10Tbl h564_st (A0.setP 1 2) 0 T 0 d566_l0 = true := checkDesubChildren_cons_of d571_ok d566_l1_ok
private def d566 : DesubTree := BS 0 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS10Tbl h564_st (A0.setP 1 2) d566 = true := checkDesubTree_branchS_of rfl d566_l0_ok
private def d565_l2 : List DesubTree := d566 :: d565_tl
private theorem d565_l2_ok : checkDesubChildren certSigmaS10Tbl h564_st A0 1 F 2 d565_l2 = true := checkDesubChildren_cons_of d566_ok d565_tl_ok
private def d572 : DesubTree := (DR 3)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl h564_st (A0.setP 1 1) d572 = true := rfl
private def d565_l1 : List DesubTree := d572 :: d565_l2
private theorem d565_l1_ok : checkDesubChildren certSigmaS10Tbl h564_st A0 1 F 1 d565_l1 = true := checkDesubChildren_cons_of d572_ok d565_l2_ok
private def d573 : DesubTree := (DR 3)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl h564_st (A0.setP 1 0) d573 = true := rfl
private def d565_l0 : List DesubTree := d573 :: d565_l1
private theorem d565_l0_ok : checkDesubChildren certSigmaS10Tbl h564_st A0 1 F 0 d565_l0 = true := checkDesubChildren_cons_of d573_ok d565_l1_ok
private def d565 : DesubTree := BP 1 d565_l0
private theorem d565_ok : checkDesubTree certSigmaS10Tbl h564_st A0 d565 = true := checkDesubTree_branchP_of rfl d565_l0_ok
private def h564 : HereWit := HD d565
private theorem h564_ok : checkHereWit certSigmaS10Tbl st_2752 3 [F,T,T,F,F,T,T,F,F,T,F] h564 = true := checkHereWit_deadDesub_of (st' := h564_st) rfl d565_ok
private def t574 : ShortTree := (SL (DF 2))
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,F,T,F,F] t574 = true := rfl
private def t575 : ShortTree := PF
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,F,T,F,T] t575 = true := rfl
private def t563 : ShortTree := SN (some h564) t574 t575
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,F,T,F] t563 = true := checkShortTree_node_of h564_ok t574_ok t575_ok
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,F,T,T] t576 = true := rfl
private def t552 : ShortTree := SN (some h553) t563 t576
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,F,T] t552 = true := checkShortTree_node_of h553_ok t563_ok t576_ok
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,F] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F,T] t577 = true := rfl
private def t547 : ShortTree := SN (some h548) t549 t577
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,F] t547 = true := checkShortTree_node_of h548_ok t549_ok t577_ok
private def t578 : ShortTree := PF
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T,T] t578 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t578
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T,T] t545 = true := checkShortTree_node_of h546_ok t547_ok t578_ok
private def t524 : ShortTree := SN (some h525) t535 t545
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F,T] t524 = true := checkShortTree_node_of h525_ok t535_ok t545_ok
private def t521 : ShortTree := SN (some h522) t523 t524
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,F] t521 = true := checkShortTree_node_of h522_ok t523_ok t524_ok
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F,T] t579 = true := rfl
private def t510 : ShortTree := SN (some h511) t521 t579
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,F] t510 = true := checkShortTree_node_of h511_ok t521_ok t579_ok
private def t580 : ShortTree := PF
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T,T] t580 = true := rfl
private def t499 : ShortTree := SN (some h500) t510 t580
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T,T] t499 = true := checkShortTree_node_of h500_ok t510_ok t580_ok
private def t496 : ShortTree := SN (some h497) t498 t499
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F,T] t496 = true := checkShortTree_node_of h497_ok t498_ok t499_ok
private def t409 : ShortTree := SN (some h410) t411 t496
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [F] t409 = true := checkShortTree_node_of h410_ok t411_ok t496_ok
private def h582 : HereWit := (HS (SW 3743 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h582_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T] h582 = true := rfl
private def h584_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [2] [] [T,F,F] [T,T,F,F])] 7)
private def d585_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS10Tbl h584_st A0 1 F 3 d585_tl = true := rfl
private def d586_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d586_tl_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 1 2) 0 T 5 d586_tl = true := rfl
private def d587 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d587_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 1 2).setS 0 4) d587 = true := rfl
private def d586_l4 : List DesubTree := d587 :: d586_tl
private theorem d586_l4_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 1 2) 0 T 4 d586_l4 = true := checkDesubChildren_cons_of d587_ok d586_tl_ok
private def d588 : DesubTree := (DG 0 1)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 1 2).setS 0 3) d588 = true := rfl
private def d586_l3 : List DesubTree := d588 :: d586_l4
private theorem d586_l3_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 1 2) 0 T 3 d586_l3 = true := checkDesubChildren_cons_of d588_ok d586_l4_ok
private def d589 : DesubTree := (DG 0 1)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 1 2).setS 0 2) d589 = true := rfl
private def d586_l2 : List DesubTree := d589 :: d586_l3
private theorem d586_l2_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 1 2) 0 T 2 d586_l2 = true := checkDesubChildren_cons_of d589_ok d586_l3_ok
private def d590 : DesubTree := (DG 0 1)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 1 2).setS 0 1) d590 = true := rfl
private def d586_l1 : List DesubTree := d590 :: d586_l2
private theorem d586_l1_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 1 2) 0 T 1 d586_l1 = true := checkDesubChildren_cons_of d590_ok d586_l2_ok
private def d591 : DesubTree := (DG 0 1)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 1 2).setS 0 0) d591 = true := rfl
private def d586_l0 : List DesubTree := d591 :: d586_l1
private theorem d586_l0_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 1 2) 0 T 0 d586_l0 = true := checkDesubChildren_cons_of d591_ok d586_l1_ok
private def d586 : DesubTree := BS 0 d586_l0
private theorem d586_ok : checkDesubTree certSigmaS10Tbl h584_st (A0.setP 1 2) d586 = true := checkDesubTree_branchS_of rfl d586_l0_ok
private def d585_l2 : List DesubTree := d586 :: d585_tl
private theorem d585_l2_ok : checkDesubChildren certSigmaS10Tbl h584_st A0 1 F 2 d585_l2 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d592 : DesubTree := (DR 3)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl h584_st (A0.setP 1 1) d592 = true := rfl
private def d585_l1 : List DesubTree := d592 :: d585_l2
private theorem d585_l1_ok : checkDesubChildren certSigmaS10Tbl h584_st A0 1 F 1 d585_l1 = true := checkDesubChildren_cons_of d592_ok d585_l2_ok
private def d593 : DesubTree := (DR 3)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl h584_st (A0.setP 1 0) d593 = true := rfl
private def d585_l0 : List DesubTree := d593 :: d585_l1
private theorem d585_l0_ok : checkDesubChildren certSigmaS10Tbl h584_st A0 1 F 0 d585_l0 = true := checkDesubChildren_cons_of d593_ok d585_l1_ok
private def d585 : DesubTree := BP 1 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS10Tbl h584_st A0 d585 = true := checkDesubTree_branchP_of rfl d585_l0_ok
private def h584 : HereWit := HD d585
private theorem h584_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F] h584 = true := checkHereWit_deadDesub_of (st' := h584_st) rfl d585_ok
private def h595 : HereWit := (DF 2)
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F] h595 = true := rfl
private def t596 : ShortTree := PF
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,F] t596 = true := rfl
private def h598_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T]),(SF [1] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [2] [] [T,F,F,T,F] [T,T,F,F,T,F])] 7)
private def d599_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d599_tl_ok : checkDesubChildren certSigmaS10Tbl h598_st A0 1 F 3 d599_tl = true := rfl
private def d600_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d600_tl_ok : checkDesubChildren certSigmaS10Tbl h598_st (A0.setP 1 2) 0 T 5 d600_tl = true := rfl
private def d601 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d601_ok : checkDesubTree certSigmaS10Tbl h598_st ((A0.setP 1 2).setS 0 4) d601 = true := rfl
private def d600_l4 : List DesubTree := d601 :: d600_tl
private theorem d600_l4_ok : checkDesubChildren certSigmaS10Tbl h598_st (A0.setP 1 2) 0 T 4 d600_l4 = true := checkDesubChildren_cons_of d601_ok d600_tl_ok
private def d602 : DesubTree := (DG 0 1)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl h598_st ((A0.setP 1 2).setS 0 3) d602 = true := rfl
private def d600_l3 : List DesubTree := d602 :: d600_l4
private theorem d600_l3_ok : checkDesubChildren certSigmaS10Tbl h598_st (A0.setP 1 2) 0 T 3 d600_l3 = true := checkDesubChildren_cons_of d602_ok d600_l4_ok
private def d603 : DesubTree := (DG 0 1)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl h598_st ((A0.setP 1 2).setS 0 2) d603 = true := rfl
private def d600_l2 : List DesubTree := d603 :: d600_l3
private theorem d600_l2_ok : checkDesubChildren certSigmaS10Tbl h598_st (A0.setP 1 2) 0 T 2 d600_l2 = true := checkDesubChildren_cons_of d603_ok d600_l3_ok
private def d604 : DesubTree := (DG 0 1)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl h598_st ((A0.setP 1 2).setS 0 1) d604 = true := rfl
private def d600_l1 : List DesubTree := d604 :: d600_l2
private theorem d600_l1_ok : checkDesubChildren certSigmaS10Tbl h598_st (A0.setP 1 2) 0 T 1 d600_l1 = true := checkDesubChildren_cons_of d604_ok d600_l2_ok
private def d605 : DesubTree := (DG 0 1)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl h598_st ((A0.setP 1 2).setS 0 0) d605 = true := rfl
private def d600_l0 : List DesubTree := d605 :: d600_l1
private theorem d600_l0_ok : checkDesubChildren certSigmaS10Tbl h598_st (A0.setP 1 2) 0 T 0 d600_l0 = true := checkDesubChildren_cons_of d605_ok d600_l1_ok
private def d600 : DesubTree := BS 0 d600_l0
private theorem d600_ok : checkDesubTree certSigmaS10Tbl h598_st (A0.setP 1 2) d600 = true := checkDesubTree_branchS_of rfl d600_l0_ok
private def d599_l2 : List DesubTree := d600 :: d599_tl
private theorem d599_l2_ok : checkDesubChildren certSigmaS10Tbl h598_st A0 1 F 2 d599_l2 = true := checkDesubChildren_cons_of d600_ok d599_tl_ok
private def d606 : DesubTree := (DR 3)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl h598_st (A0.setP 1 1) d606 = true := rfl
private def d599_l1 : List DesubTree := d606 :: d599_l2
private theorem d599_l1_ok : checkDesubChildren certSigmaS10Tbl h598_st A0 1 F 1 d599_l1 = true := checkDesubChildren_cons_of d606_ok d599_l2_ok
private def d607 : DesubTree := (DR 3)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl h598_st (A0.setP 1 0) d607 = true := rfl
private def d599_l0 : List DesubTree := d607 :: d599_l1
private theorem d599_l0_ok : checkDesubChildren certSigmaS10Tbl h598_st A0 1 F 0 d599_l0 = true := checkDesubChildren_cons_of d607_ok d599_l1_ok
private def d599 : DesubTree := BP 1 d599_l0
private theorem d599_ok : checkDesubTree certSigmaS10Tbl h598_st A0 d599 = true := checkDesubTree_branchP_of rfl d599_l0_ok
private def h598 : HereWit := HD d599
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T] h598 = true := checkHereWit_deadDesub_of (st' := h598_st) rfl d599_ok
private def h609_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F]] [] [T]),(SF [1] [] [T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [2] [] [T,F,F,T,F,F] [T,T,F,F,T,F,F])] 7)
private def d610_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d610_tl_ok : checkDesubChildren certSigmaS10Tbl h609_st A0 1 F 3 d610_tl = true := rfl
private def d611_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d611_tl_ok : checkDesubChildren certSigmaS10Tbl h609_st (A0.setP 1 2) 0 T 5 d611_tl = true := rfl
private def d612 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d612_ok : checkDesubTree certSigmaS10Tbl h609_st ((A0.setP 1 2).setS 0 4) d612 = true := rfl
private def d611_l4 : List DesubTree := d612 :: d611_tl
private theorem d611_l4_ok : checkDesubChildren certSigmaS10Tbl h609_st (A0.setP 1 2) 0 T 4 d611_l4 = true := checkDesubChildren_cons_of d612_ok d611_tl_ok
private def d613 : DesubTree := (DG 0 1)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl h609_st ((A0.setP 1 2).setS 0 3) d613 = true := rfl
private def d611_l3 : List DesubTree := d613 :: d611_l4
private theorem d611_l3_ok : checkDesubChildren certSigmaS10Tbl h609_st (A0.setP 1 2) 0 T 3 d611_l3 = true := checkDesubChildren_cons_of d613_ok d611_l4_ok
private def d614 : DesubTree := (DG 0 1)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl h609_st ((A0.setP 1 2).setS 0 2) d614 = true := rfl
private def d611_l2 : List DesubTree := d614 :: d611_l3
private theorem d611_l2_ok : checkDesubChildren certSigmaS10Tbl h609_st (A0.setP 1 2) 0 T 2 d611_l2 = true := checkDesubChildren_cons_of d614_ok d611_l3_ok
private def d615 : DesubTree := (DG 0 1)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl h609_st ((A0.setP 1 2).setS 0 1) d615 = true := rfl
private def d611_l1 : List DesubTree := d615 :: d611_l2
private theorem d611_l1_ok : checkDesubChildren certSigmaS10Tbl h609_st (A0.setP 1 2) 0 T 1 d611_l1 = true := checkDesubChildren_cons_of d615_ok d611_l2_ok
private def d616 : DesubTree := (DG 0 1)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl h609_st ((A0.setP 1 2).setS 0 0) d616 = true := rfl
private def d611_l0 : List DesubTree := d616 :: d611_l1
private theorem d611_l0_ok : checkDesubChildren certSigmaS10Tbl h609_st (A0.setP 1 2) 0 T 0 d611_l0 = true := checkDesubChildren_cons_of d616_ok d611_l1_ok
private def d611 : DesubTree := BS 0 d611_l0
private theorem d611_ok : checkDesubTree certSigmaS10Tbl h609_st (A0.setP 1 2) d611 = true := checkDesubTree_branchS_of rfl d611_l0_ok
private def d610_l2 : List DesubTree := d611 :: d610_tl
private theorem d610_l2_ok : checkDesubChildren certSigmaS10Tbl h609_st A0 1 F 2 d610_l2 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d617 : DesubTree := (DR 3)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl h609_st (A0.setP 1 1) d617 = true := rfl
private def d610_l1 : List DesubTree := d617 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS10Tbl h609_st A0 1 F 1 d610_l1 = true := checkDesubChildren_cons_of d617_ok d610_l2_ok
private def d618 : DesubTree := (DR 3)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl h609_st (A0.setP 1 0) d618 = true := rfl
private def d610_l0 : List DesubTree := d618 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS10Tbl h609_st A0 1 F 0 d610_l0 = true := checkDesubChildren_cons_of d618_ok d610_l1_ok
private def d610 : DesubTree := BP 1 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS10Tbl h609_st A0 d610 = true := checkDesubTree_branchP_of rfl d610_l0_ok
private def h609 : HereWit := HD d610
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F] h609 = true := checkHereWit_deadDesub_of (st' := h609_st) rfl d610_ok
private def h620 : HereWit := (DF 2)
private theorem h620_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F] h620 = true := rfl
private def t621 : ShortTree := PF
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,F] t621 = true := rfl
private def h623 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8)]))
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T] h623 = true := rfl
private def h625 : HereWit := (DF 2)
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,F] h625 = true := rfl
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,F] t626 = true := rfl
private def h628 : HereWit := (DF 2)
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,F,T] h628 = true := rfl
private def t629 : ShortTree := PF
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,T,F] t629 = true := rfl
private def h631_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F])] 7)
private def d632_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d632_tl_ok : checkDesubChildren certSigmaS10Tbl h631_st A0 1 F 3 d632_tl = true := rfl
private def d633_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS10Tbl h631_st (A0.setP 1 2) 0 T 5 d633_tl = true := rfl
private def d634 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d634_ok : checkDesubTree certSigmaS10Tbl h631_st ((A0.setP 1 2).setS 0 4) d634 = true := rfl
private def d633_l4 : List DesubTree := d634 :: d633_tl
private theorem d633_l4_ok : checkDesubChildren certSigmaS10Tbl h631_st (A0.setP 1 2) 0 T 4 d633_l4 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d635 : DesubTree := (DG 0 1)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl h631_st ((A0.setP 1 2).setS 0 3) d635 = true := rfl
private def d633_l3 : List DesubTree := d635 :: d633_l4
private theorem d633_l3_ok : checkDesubChildren certSigmaS10Tbl h631_st (A0.setP 1 2) 0 T 3 d633_l3 = true := checkDesubChildren_cons_of d635_ok d633_l4_ok
private def d636 : DesubTree := (DG 0 1)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl h631_st ((A0.setP 1 2).setS 0 2) d636 = true := rfl
private def d633_l2 : List DesubTree := d636 :: d633_l3
private theorem d633_l2_ok : checkDesubChildren certSigmaS10Tbl h631_st (A0.setP 1 2) 0 T 2 d633_l2 = true := checkDesubChildren_cons_of d636_ok d633_l3_ok
private def d637 : DesubTree := (DG 0 1)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl h631_st ((A0.setP 1 2).setS 0 1) d637 = true := rfl
private def d633_l1 : List DesubTree := d637 :: d633_l2
private theorem d633_l1_ok : checkDesubChildren certSigmaS10Tbl h631_st (A0.setP 1 2) 0 T 1 d633_l1 = true := checkDesubChildren_cons_of d637_ok d633_l2_ok
private def d638 : DesubTree := (DG 0 1)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl h631_st ((A0.setP 1 2).setS 0 0) d638 = true := rfl
private def d633_l0 : List DesubTree := d638 :: d633_l1
private theorem d633_l0_ok : checkDesubChildren certSigmaS10Tbl h631_st (A0.setP 1 2) 0 T 0 d633_l0 = true := checkDesubChildren_cons_of d638_ok d633_l1_ok
private def d633 : DesubTree := BS 0 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS10Tbl h631_st (A0.setP 1 2) d633 = true := checkDesubTree_branchS_of rfl d633_l0_ok
private def d632_l2 : List DesubTree := d633 :: d632_tl
private theorem d632_l2_ok : checkDesubChildren certSigmaS10Tbl h631_st A0 1 F 2 d632_l2 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d639 : DesubTree := (DR 3)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl h631_st (A0.setP 1 1) d639 = true := rfl
private def d632_l1 : List DesubTree := d639 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS10Tbl h631_st A0 1 F 1 d632_l1 = true := checkDesubChildren_cons_of d639_ok d632_l2_ok
private def d640 : DesubTree := (DR 3)
private theorem d640_ok : checkDesubTree certSigmaS10Tbl h631_st (A0.setP 1 0) d640 = true := rfl
private def d632_l0 : List DesubTree := d640 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS10Tbl h631_st A0 1 F 0 d632_l0 = true := checkDesubChildren_cons_of d640_ok d632_l1_ok
private def d632 : DesubTree := BP 1 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS10Tbl h631_st A0 d632 = true := checkDesubTree_branchP_of rfl d632_l0_ok
private def h631 : HereWit := HD d632
private theorem h631_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,F,T,T] h631 = true := checkHereWit_deadDesub_of (st' := h631_st) rfl d632_ok
private def h642_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 7)
private def d643_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d643_tl_ok : checkDesubChildren certSigmaS10Tbl h642_st A0 1 F 3 d643_tl = true := rfl
private def d644_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS10Tbl h642_st (A0.setP 1 2) 0 T 5 d644_tl = true := rfl
private def d645 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d645_ok : checkDesubTree certSigmaS10Tbl h642_st ((A0.setP 1 2).setS 0 4) d645 = true := rfl
private def d644_l4 : List DesubTree := d645 :: d644_tl
private theorem d644_l4_ok : checkDesubChildren certSigmaS10Tbl h642_st (A0.setP 1 2) 0 T 4 d644_l4 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d646 : DesubTree := (DG 0 1)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl h642_st ((A0.setP 1 2).setS 0 3) d646 = true := rfl
private def d644_l3 : List DesubTree := d646 :: d644_l4
private theorem d644_l3_ok : checkDesubChildren certSigmaS10Tbl h642_st (A0.setP 1 2) 0 T 3 d644_l3 = true := checkDesubChildren_cons_of d646_ok d644_l4_ok
private def d647 : DesubTree := (DG 0 1)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl h642_st ((A0.setP 1 2).setS 0 2) d647 = true := rfl
private def d644_l2 : List DesubTree := d647 :: d644_l3
private theorem d644_l2_ok : checkDesubChildren certSigmaS10Tbl h642_st (A0.setP 1 2) 0 T 2 d644_l2 = true := checkDesubChildren_cons_of d647_ok d644_l3_ok
private def d648 : DesubTree := (DG 0 1)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl h642_st ((A0.setP 1 2).setS 0 1) d648 = true := rfl
private def d644_l1 : List DesubTree := d648 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS10Tbl h642_st (A0.setP 1 2) 0 T 1 d644_l1 = true := checkDesubChildren_cons_of d648_ok d644_l2_ok
private def d649 : DesubTree := (DG 0 1)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl h642_st ((A0.setP 1 2).setS 0 0) d649 = true := rfl
private def d644_l0 : List DesubTree := d649 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS10Tbl h642_st (A0.setP 1 2) 0 T 0 d644_l0 = true := checkDesubChildren_cons_of d649_ok d644_l1_ok
private def d644 : DesubTree := BS 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS10Tbl h642_st (A0.setP 1 2) d644 = true := checkDesubTree_branchS_of rfl d644_l0_ok
private def d643_l2 : List DesubTree := d644 :: d643_tl
private theorem d643_l2_ok : checkDesubChildren certSigmaS10Tbl h642_st A0 1 F 2 d643_l2 = true := checkDesubChildren_cons_of d644_ok d643_tl_ok
private def d650 : DesubTree := (DR 3)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl h642_st (A0.setP 1 1) d650 = true := rfl
private def d643_l1 : List DesubTree := d650 :: d643_l2
private theorem d643_l1_ok : checkDesubChildren certSigmaS10Tbl h642_st A0 1 F 1 d643_l1 = true := checkDesubChildren_cons_of d650_ok d643_l2_ok
private def d651 : DesubTree := (DR 3)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl h642_st (A0.setP 1 0) d651 = true := rfl
private def d643_l0 : List DesubTree := d651 :: d643_l1
private theorem d643_l0_ok : checkDesubChildren certSigmaS10Tbl h642_st A0 1 F 0 d643_l0 = true := checkDesubChildren_cons_of d651_ok d643_l1_ok
private def d643 : DesubTree := BP 1 d643_l0
private theorem d643_ok : checkDesubTree certSigmaS10Tbl h642_st A0 d643 = true := checkDesubTree_branchP_of rfl d643_l0_ok
private def h642 : HereWit := HD d643
private theorem h642_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,F,T,T,F] h642 = true := checkHereWit_deadDesub_of (st' := h642_st) rfl d643_ok
private def t652 : ShortTree := (SL (DF 2))
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,T,T,F,F] t652 = true := rfl
private def t653 : ShortTree := PF
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,T,T,F,T] t653 = true := rfl
private def t641 : ShortTree := SN (some h642) t652 t653
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,T,T,F] t641 = true := checkShortTree_node_of h642_ok t652_ok t653_ok
private def t654 : ShortTree := PF
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,T,T,T] t654 = true := rfl
private def t630 : ShortTree := SN (some h631) t641 t654
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,T,T] t630 = true := checkShortTree_node_of h631_ok t641_ok t654_ok
private def t627 : ShortTree := SN (some h628) t629 t630
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F,T] t627 = true := checkShortTree_node_of h628_ok t629_ok t630_ok
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def h656 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,T] h656 = true := rfl
private def h658 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h658_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,T,F] h658 = true := rfl
private def h660 : HereWit := (DF 2)
private theorem h660_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,T,F,F] h660 = true := rfl
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,F,F,F] t661 = true := rfl
private def h663 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h663_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,F,T,T,F,F,T] h663 = true := rfl
private def t664 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8)])))
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t664 = true := rfl
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t665 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t665
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,F,F,T] t662 = true := checkShortTree_node_of h663_ok t664_ok t665_ok
private def t659 : ShortTree := SN (some h660) t661 t662
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,F,F] t659 = true := checkShortTree_node_of h660_ok t661_ok t662_ok
private def t666 : ShortTree := PF
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,F,T] t666 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t666
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,F] t657 = true := checkShortTree_node_of h658_ok t659_ok t666_ok
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T,T] t667 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t667
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t667_ok
private def t622 : ShortTree := SN (some h623) t624 t655
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F,T] t622 = true := checkShortTree_node_of h623_ok t624_ok t655_ok
private def t619 : ShortTree := SN (some h620) t621 t622
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,F] t619 = true := checkShortTree_node_of h620_ok t621_ok t622_ok
private def h669 : HereWit := (DF 2)
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,T] h669 = true := rfl
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,T,F] t670 = true := rfl
private def h672 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,T,T] h672 = true := rfl
private def h674 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,F,T,T,F] h674 = true := rfl
private def t675 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))) (SL (HS (SW 3491 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) PF)))
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,T,T,F,F] t675 = true := rfl
private def t676 : ShortTree := PF
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,T,T,F,T] t676 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,T,T,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t677 : ShortTree := PF
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,T,T,T] t677 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t677
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,T,T] t671 = true := checkShortTree_node_of h672_ok t673_ok t677_ok
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F,T] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t608 : ShortTree := SN (some h609) t619 t668
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,F] t608 = true := checkShortTree_node_of h609_ok t619_ok t668_ok
private def h679 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,T] h679 = true := rfl
private def h681 : HereWit := (HS (SW 3492 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,T,F] h681 = true := rfl
private def h683 : HereWit := (DF 2)
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,T,F,F] h683 = true := rfl
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,F] t684 = true := rfl
private def h686 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,T,F,F,T] h686 = true := rfl
private def h688 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h688_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,T,F,F,T,F] h688 = true := rfl
private def h690 : HereWit := (DF 2)
private theorem h690_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,T,F,F,T,F,F] h690 = true := rfl
private def t691 : ShortTree := PF
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,F,F,F] t691 = true := rfl
private def h693 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8)]))
private theorem h693_ok : checkHereWit certSigmaS10Tbl st_2752 3 [T,F,F,T,T,F,F,T,F,F,T] h693 = true := rfl
private def t694 : ShortTree := (SL (DF 2))
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t694 = true := rfl
private def t695 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t695 = true := rfl
private def t692 : ShortTree := SN (some h693) t694 t695
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,F,F,T] t692 = true := checkShortTree_node_of h693_ok t694_ok t695_ok
private def t689 : ShortTree := SN (some h690) t691 t692
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,F,F] t689 = true := checkShortTree_node_of h690_ok t691_ok t692_ok
private def t696 : ShortTree := PF
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,F,T] t696 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t696
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,F] t687 = true := checkShortTree_node_of h688_ok t689_ok t696_ok
private def t697 : ShortTree := PF
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T,T] t697 = true := rfl
private def t685 : ShortTree := SN (some h686) t687 t697
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F,T] t685 = true := checkShortTree_node_of h686_ok t687_ok t697_ok
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,F] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t698 : ShortTree := PF
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F,T] t698 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t698
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t698_ok
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T,T] t699 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t699
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T,T] t678 = true := checkShortTree_node_of h679_ok t680_ok t699_ok
private def t597 : ShortTree := SN (some h598) t608 t678
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F,T] t597 = true := checkShortTree_node_of h598_ok t608_ok t678_ok
private def t594 : ShortTree := SN (some h595) t596 t597
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,F] t594 = true := checkShortTree_node_of h595_ok t596_ok t597_ok
private def t700 : ShortTree := (PL 2 1)
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F,T] t700 = true := rfl
private def t583 : ShortTree := SN (some h584) t594 t700
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,F] t583 = true := checkShortTree_node_of h584_ok t594_ok t700_ok
private def t701 : ShortTree := (PL 2 1)
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T,T] t701 = true := rfl
private def t581 : ShortTree := SN (some h582) t583 t701
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [T] t581 = true := checkShortTree_node_of h582_ok t583_ok t701_ok
private def t408 : ShortTree := SN none t409 t581
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2752 3 T [] t408 = true := checkShortTree_node_of rfl t409_ok t581_ok
private theorem st_2752_ok : ∃ st mv, certSigmaS10Tbl.get 2752 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2752) (mv := MF 3 T (LS (SW 3490 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) t408) rfl (checkSigmaMove_freeze_of rfl rfl t408_ok)

private def st_2753 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F])] 3)
private def lst_2753 : SState := ⟨st_2753.frags, setBit4 st_2753.lmask 2⟩
private def d702_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d702_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2753 A0 0 F 3 d702_tl = true := rfl
private def d703_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d703_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2753 (A0.setP 0 2) 2 T 5 d703_tl = true := rfl
private def d704 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d704_ok : checkDesubTree certSigmaS10Tbl lst_2753 ((A0.setP 0 2).setS 2 4) d704 = true := rfl
private def d703_l4 : List DesubTree := d704 :: d703_tl
private theorem d703_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2753 (A0.setP 0 2) 2 T 4 d703_l4 = true := checkDesubChildren_cons_of d704_ok d703_tl_ok
private def d705 : DesubTree := (DG 3 0)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl lst_2753 ((A0.setP 0 2).setS 2 3) d705 = true := rfl
private def d703_l3 : List DesubTree := d705 :: d703_l4
private theorem d703_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2753 (A0.setP 0 2) 2 T 3 d703_l3 = true := checkDesubChildren_cons_of d705_ok d703_l4_ok
private def d706 : DesubTree := (DG 3 0)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl lst_2753 ((A0.setP 0 2).setS 2 2) d706 = true := rfl
private def d703_l2 : List DesubTree := d706 :: d703_l3
private theorem d703_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2753 (A0.setP 0 2) 2 T 2 d703_l2 = true := checkDesubChildren_cons_of d706_ok d703_l3_ok
private def d707 : DesubTree := (DG 3 0)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl lst_2753 ((A0.setP 0 2).setS 2 1) d707 = true := rfl
private def d703_l1 : List DesubTree := d707 :: d703_l2
private theorem d703_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2753 (A0.setP 0 2) 2 T 1 d703_l1 = true := checkDesubChildren_cons_of d707_ok d703_l2_ok
private def d708 : DesubTree := (DG 3 0)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl lst_2753 ((A0.setP 0 2).setS 2 0) d708 = true := rfl
private def d703_l0 : List DesubTree := d708 :: d703_l1
private theorem d703_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2753 (A0.setP 0 2) 2 T 0 d703_l0 = true := checkDesubChildren_cons_of d708_ok d703_l1_ok
private def d703 : DesubTree := BS 2 d703_l0
private theorem d703_ok : checkDesubTree certSigmaS10Tbl lst_2753 (A0.setP 0 2) d703 = true := checkDesubTree_branchS_of rfl d703_l0_ok
private def d702_l2 : List DesubTree := d703 :: d702_tl
private theorem d702_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2753 A0 0 F 2 d702_l2 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d709 : DesubTree := (DR 0)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl lst_2753 (A0.setP 0 1) d709 = true := rfl
private def d702_l1 : List DesubTree := d709 :: d702_l2
private theorem d702_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2753 A0 0 F 1 d702_l1 = true := checkDesubChildren_cons_of d709_ok d702_l2_ok
private def d710 : DesubTree := (DR 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl lst_2753 (A0.setP 0 0) d710 = true := rfl
private def d702_l0 : List DesubTree := d710 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2753 A0 0 F 0 d702_l0 = true := checkDesubChildren_cons_of d710_ok d702_l1_ok
private def d702 : DesubTree := BP 0 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS10Tbl lst_2753 A0 d702 = true := checkDesubTree_branchP_of rfl d702_l0_ok
private def t712 : ShortTree := (PR 7 0)
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F] t712 = true := rfl
private def h714 : HereWit := (DF 7)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_2753 2 [T] h714 = true := rfl
private def h716 : HereWit := (DF 3)
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_2753 2 [F,T] h716 = true := rfl
private def h718 : HereWit := (DF 7)
private theorem h718_ok : checkHereWit certSigmaS10Tbl st_2753 2 [F,F,T] h718 = true := rfl
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,F,F,T] t719 = true := rfl
private def h721 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_2753 2 [T,F,F,T] h721 = true := rfl
private def t722 : ShortTree := (PR 7 0)
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,T,F,F,T] t722 = true := rfl
private def t723 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF))) (PR 7 0)) PF)
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,T,F,F,T] t723 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t723
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,F,F,T] t720 = true := checkShortTree_node_of h721_ok t722_ok t723_ok
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,F,T] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def t724 : ShortTree := (PR 3 2)
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,F,T] t724 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t724
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,T] t715 = true := checkShortTree_node_of h716_ok t717_ok t724_ok
private def h726 : HereWit := (DF 3)
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_2753 2 [T,T] h726 = true := rfl
private def h728 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_2753 2 [F,T,T] h728 = true := rfl
private def t729 : ShortTree := (PR 7 0)
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,F,T,T] t729 = true := rfl
private def h731 : HereWit := (DF 3)
private theorem h731_ok : checkHereWit certSigmaS10Tbl st_2753 2 [T,F,T,T] h731 = true := rfl
private def h733 : HereWit := (DF 3)
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_2753 2 [F,T,F,T,T] h733 = true := rfl
private def h735 : HereWit := (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_2753 2 [F,F,T,F,T,T] h735 = true := rfl
private def t736 : ShortTree := PF
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,F,F,T,F,T,T] t736 = true := rfl
private def h738 : HereWit := (DF 7)
private theorem h738_ok : checkHereWit certSigmaS10Tbl st_2753 2 [T,F,F,T,F,T,T] h738 = true := rfl
private def t739 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SL (DF 3)) PF))) PF)
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,T,F,F,T,F,T,T] t739 = true := rfl
private def t740 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HD (BS 0 [(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0)]))) PF) PF)) PF)
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,T,F,F,T,F,T,T] t740 = true := rfl
private def t737 : ShortTree := SN (some h738) t739 t740
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,F,F,T,F,T,T] t737 = true := checkShortTree_node_of h738_ok t739_ok t740_ok
private def t734 : ShortTree := SN (some h735) t736 t737
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,F,T,F,T,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t737_ok
private def t741 : ShortTree := PF
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,F,T,F,T,T] t741 = true := rfl
private def t732 : ShortTree := SN (some h733) t734 t741
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,T,F,T,T] t732 = true := checkShortTree_node_of h733_ok t734_ok t741_ok
private def t742 : ShortTree := PF
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,T,F,T,T] t742 = true := rfl
private def t730 : ShortTree := SN (some h731) t732 t742
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,F,T,T] t730 = true := checkShortTree_node_of h731_ok t732_ok t742_ok
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [F,T,T] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,T,T] t743 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t743
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T,T] t725 = true := checkShortTree_node_of h726_ok t727_ok t743_ok
private def t713 : ShortTree := SN (some h714) t715 t725
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [T] t713 = true := checkShortTree_node_of h714_ok t715_ok t725_ok
private def t711 : ShortTree := SN none t712 t713
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_2753 2 F [] t711 = true := checkShortTree_node_of rfl t712_ok t713_ok
private theorem st_2753_ok : ∃ st mv, certSigmaS10Tbl.get 2753 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2753) (mv := MF 2 F (LD d702) t711) rfl (checkSigmaMove_freeze_of rfl d702_ok t711_ok)

private def st_2754 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F])] 3)
private def h746 : HereWit := (DF 7)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_2754 2 [F] h746 = true := rfl
private def t747 : ShortTree := (PR 3 2)
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [F,F] t747 = true := rfl
private def h749 : HereWit := (DF 7)
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_2754 2 [T,F] h749 = true := rfl
private def t750 : ShortTree := (PR 7 0)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [F,T,F] t750 = true := rfl
private def h752 : HereWit := (DF 3)
private theorem h752_ok : checkHereWit certSigmaS10Tbl st_2754 2 [T,T,F] h752 = true := rfl
private def h754 : HereWit := (DF 7)
private theorem h754_ok : checkHereWit certSigmaS10Tbl st_2754 2 [F,T,T,F] h754 = true := rfl
private def t755 : ShortTree := (SN (some (DF 7)) PF (SN (some (HS (SW 3458 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3459 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF)) PF)))
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [F,F,T,T,F] t755 = true := rfl
private def t756 : ShortTree := (PR 7 0)
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [T,F,T,T,F] t756 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t756
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [F,T,T,F] t753 = true := checkShortTree_node_of h754_ok t755_ok t756_ok
private def t757 : ShortTree := PF
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [T,T,T,F] t757 = true := rfl
private def t751 : ShortTree := SN (some h752) t753 t757
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [T,T,F] t751 = true := checkShortTree_node_of h752_ok t753_ok t757_ok
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [T,F] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [F] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t758 : ShortTree := (PR 7 0)
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [T] t758 = true := rfl
private def t744 : ShortTree := SN none t745 t758
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2754 2 F [] t744 = true := checkShortTree_node_of rfl t745_ok t758_ok
private theorem st_2754_ok : ∃ st mv, certSigmaS10Tbl.get 2754 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2754) (mv := MF 2 F (LS (SW 3493 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t744) rfl (checkSigmaMove_freeze_of rfl rfl t744_ok)

private def st_2755 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F])] 3)
private def t759 : ShortTree := (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 3495 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3463 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF))) (PR 7 0)) PF))) (PR 7 0))
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_2755 2 F [] t759 = true := rfl
private theorem st_2755_ok : ∃ st mv, certSigmaS10Tbl.get 2755 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2755) (mv := MF 2 F (LS (SW 3494 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t759) rfl (checkSigmaMove_freeze_of rfl rfl t759_ok)

private def st_2756 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 3)
private def h762 : HereWit := (DF 7)
private theorem h762_ok : checkHereWit certSigmaS10Tbl st_2756 2 [F] h762 = true := rfl
private def h764 : HereWit := (DF 3)
private theorem h764_ok : checkHereWit certSigmaS10Tbl st_2756 2 [F,F] h764 = true := rfl
private def t765 : ShortTree := PF
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,F] t765 = true := rfl
private def h767 : HereWit := (DF 7)
private theorem h767_ok : checkHereWit certSigmaS10Tbl st_2756 2 [F,F,T] h767 = true := rfl
private def h769 : HereWit := (DF 7)
private theorem h769_ok : checkHereWit certSigmaS10Tbl st_2756 2 [F,F,T,F] h769 = true := rfl
private def t770 : ShortTree := (PL 7 0)
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,F] t770 = true := rfl
private def h772 : HereWit := (DF 3)
private theorem h772_ok : checkHereWit certSigmaS10Tbl st_2756 2 [F,F,T,F,T] h772 = true := rfl
private def t773 : ShortTree := PF
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,T,F] t773 = true := rfl
private def h775 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 7),(DG 2 0),(DG 2 0),(DL 7),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_2756 2 [F,F,T,F,T,T] h775 = true := rfl
private def h777 : HereWit := (DF 7)
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_2756 2 [F,F,T,F,T,T,F] h777 = true := rfl
private def t778 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HD (BS 1 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)))
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,T,T,F,F] t778 = true := rfl
private def t779 : ShortTree := PF
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,T,T,F,T] t779 = true := rfl
private def t776 : ShortTree := SN (some h777) t778 t779
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,T,T,F] t776 = true := checkShortTree_node_of h777_ok t778_ok t779_ok
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,T,T,T] t780 = true := rfl
private def t774 : ShortTree := SN (some h775) t776 t780
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,T,T] t774 = true := checkShortTree_node_of h775_ok t776_ok t780_ok
private def t771 : ShortTree := SN (some h772) t773 t774
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F,T] t771 = true := checkShortTree_node_of h772_ok t773_ok t774_ok
private def t768 : ShortTree := SN (some h769) t770 t771
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,F] t768 = true := checkShortTree_node_of h769_ok t770_ok t771_ok
private def t781 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T,T] t781 = true := rfl
private def t766 : ShortTree := SN (some h767) t768 t781
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F,T] t766 = true := checkShortTree_node_of h767_ok t768_ok t781_ok
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,F] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def t782 : ShortTree := (PL 9 1)
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F,T] t782 = true := rfl
private def t761 : ShortTree := SN (some h762) t763 t782
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [F] t761 = true := checkShortTree_node_of h762_ok t763_ok t782_ok
private def t783 : ShortTree := (PL 9 1)
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [T] t783 = true := rfl
private def t760 : ShortTree := SN none t761 t783
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_2756 2 T [] t760 = true := checkShortTree_node_of rfl t761_ok t783_ok
private theorem st_2756_ok : ∃ st mv, certSigmaS10Tbl.get 2756 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2756) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t760) rfl (checkSigmaMove_freeze_of rfl rfl t760_ok)

private def st_2757 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h786 : HereWit := (DF 7)
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_2757 2 [F] h786 = true := rfl
private def t787 : ShortTree := (PR 3 2)
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [F,F] t787 = true := rfl
private def h789 : HereWit := (DF 7)
private theorem h789_ok : checkHereWit certSigmaS10Tbl st_2757 2 [T,F] h789 = true := rfl
private def t790 : ShortTree := (PR 7 0)
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [F,T,F] t790 = true := rfl
private def h792 : HereWit := (DF 3)
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_2757 2 [T,T,F] h792 = true := rfl
private def h794 : HereWit := (DF 7)
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_2757 2 [F,T,T,F] h794 = true := rfl
private def t795 : ShortTree := (SN (some (DF 7)) PF (SN (some (HS (SW 3497 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3498 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF)) PF)))
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [F,F,T,T,F] t795 = true := rfl
private def t796 : ShortTree := (PR 7 0)
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [T,F,T,T,F] t796 = true := rfl
private def t793 : ShortTree := SN (some h794) t795 t796
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [F,T,T,F] t793 = true := checkShortTree_node_of h794_ok t795_ok t796_ok
private def t797 : ShortTree := PF
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [T,T,T,F] t797 = true := rfl
private def t791 : ShortTree := SN (some h792) t793 t797
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [T,T,F] t791 = true := checkShortTree_node_of h792_ok t793_ok t797_ok
private def t788 : ShortTree := SN (some h789) t790 t791
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [T,F] t788 = true := checkShortTree_node_of h789_ok t790_ok t791_ok
private def t785 : ShortTree := SN (some h786) t787 t788
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [F] t785 = true := checkShortTree_node_of h786_ok t787_ok t788_ok
private def t798 : ShortTree := (PR 7 0)
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [T] t798 = true := rfl
private def t784 : ShortTree := SN none t785 t798
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_2757 2 F [] t784 = true := checkShortTree_node_of rfl t785_ok t798_ok
private theorem st_2757_ok : ∃ st mv, certSigmaS10Tbl.get 2757 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2757) (mv := MF 2 F (LS (SW 3496 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) t784) rfl (checkSigmaMove_freeze_of rfl rfl t784_ok)

private def st_2758 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def t799 : ShortTree := (SN none (SN (some (DF 4)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 3500 0 0 0 0 [4,0,1,3,2]))) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3465 0 0 0 0 [4,0,1,3,2])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_2758 1 F [] t799 = true := rfl
private theorem st_2758_ok : ∃ st mv, certSigmaS10Tbl.get 2758 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2758) (mv := MF 1 F (LS (SW 3499 1 0 0 0 [4,5,7,6,0,3,1,2])) t799) rfl (checkSigmaMove_freeze_of rfl rfl t799_ok)

private def st_2759 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def t800 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (HS (SW 3502 0 1 0 0 [6,0,1,2,7,3,5,4]))) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF) PF)) PF))) PF) (PR 5 2))) (PR 6 0))
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_2759 2 F [] t800 = true := rfl
private theorem st_2759_ok : ∃ st mv, certSigmaS10Tbl.get 2759 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2759) (mv := MF 2 F (LS (SW 3501 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t800) rfl (checkSigmaMove_freeze_of rfl rfl t800_ok)

private def sl6 : List SigmaMove := [
  (MF 1 F (LS (SW 3503 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3461 0 0 0 0 [4,0,3,1,2]))) (PR 4 0) (PR 6 1))) PF) (PR 3 2))) (PR 4 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2760 sl6 = true := rfl

private def st_2761 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 3)
private def h803 : HereWit := (DF 7)
private theorem h803_ok : checkHereWit certSigmaS10Tbl st_2761 2 [F] h803 = true := rfl
private def h805 : HereWit := (DF 3)
private theorem h805_ok : checkHereWit certSigmaS10Tbl st_2761 2 [F,F] h805 = true := rfl
private def t806 : ShortTree := PF
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,F] t806 = true := rfl
private def h808 : HereWit := (DF 7)
private theorem h808_ok : checkHereWit certSigmaS10Tbl st_2761 2 [F,F,T] h808 = true := rfl
private def h810 : HereWit := (DF 7)
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_2761 2 [F,F,T,F] h810 = true := rfl
private def t811 : ShortTree := (PL 7 0)
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,F,F] t811 = true := rfl
private def h813 : HereWit := (DF 3)
private theorem h813_ok : checkHereWit certSigmaS10Tbl st_2761 2 [F,F,T,F,T] h813 = true := rfl
private def t814 : ShortTree := PF
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,F,T,F] t814 = true := rfl
private def h816 : HereWit := (HD (BS 1 [(DL 7),(DL 4),(DL 4),(DL 4),(DL 7),(DL 4),(DL 4),(DL 7),(DL 4),(DL 4),(DL 4)]))
private theorem h816_ok : checkHereWit certSigmaS10Tbl st_2761 2 [F,F,T,F,T,T] h816 = true := rfl
private def t817 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HD (BS 1 [(DL 7),(DL 4),(DL 4),(DL 4),(DL 7),(DL 4),(DL 4),(DL 7),(DL 4),(DL 4),(DL 4)]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF)
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,F,T,T,F] t817 = true := rfl
private def t818 : ShortTree := PF
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,F,T,T,T] t818 = true := rfl
private def t815 : ShortTree := SN (some h816) t817 t818
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,F,T,T] t815 = true := checkShortTree_node_of h816_ok t817_ok t818_ok
private def t812 : ShortTree := SN (some h813) t814 t815
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,F,T] t812 = true := checkShortTree_node_of h813_ok t814_ok t815_ok
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,F] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t819 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T,T] t819 = true := rfl
private def t807 : ShortTree := SN (some h808) t809 t819
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F,T] t807 = true := checkShortTree_node_of h808_ok t809_ok t819_ok
private def t804 : ShortTree := SN (some h805) t806 t807
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,F] t804 = true := checkShortTree_node_of h805_ok t806_ok t807_ok
private def t820 : ShortTree := (PL 9 1)
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F,T] t820 = true := rfl
private def t802 : ShortTree := SN (some h803) t804 t820
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [F] t802 = true := checkShortTree_node_of h803_ok t804_ok t820_ok
private def t821 : ShortTree := (PL 9 1)
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [T] t821 = true := rfl
private def t801 : ShortTree := SN none t802 t821
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_2761 2 T [] t801 = true := checkShortTree_node_of rfl t802_ok t821_ok
private theorem st_2761_ok : ∃ st mv, certSigmaS10Tbl.get 2761 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2761) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(DG 2 0),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t801) rfl (checkSigmaMove_freeze_of rfl rfl t801_ok)

private def st_2762 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h824 : HereWit := (DF 7)
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_2762 2 [F] h824 = true := rfl
private def t825 : ShortTree := (PR 3 2)
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [F,F] t825 = true := rfl
private def h827 : HereWit := (DF 7)
private theorem h827_ok : checkHereWit certSigmaS10Tbl st_2762 2 [T,F] h827 = true := rfl
private def t828 : ShortTree := (PR 7 0)
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [F,T,F] t828 = true := rfl
private def h830 : HereWit := (DF 3)
private theorem h830_ok : checkHereWit certSigmaS10Tbl st_2762 2 [T,T,F] h830 = true := rfl
private def h832 : HereWit := (DF 7)
private theorem h832_ok : checkHereWit certSigmaS10Tbl st_2762 2 [F,T,T,F] h832 = true := rfl
private def t833 : ShortTree := (SN (some (DF 7)) PF (SN (some (HS (SW 3505 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3506 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF) PF)) PF)))
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [F,F,T,T,F] t833 = true := rfl
private def t834 : ShortTree := (PR 7 0)
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [T,F,T,T,F] t834 = true := rfl
private def t831 : ShortTree := SN (some h832) t833 t834
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [F,T,T,F] t831 = true := checkShortTree_node_of h832_ok t833_ok t834_ok
private def t835 : ShortTree := PF
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [T,T,T,F] t835 = true := rfl
private def t829 : ShortTree := SN (some h830) t831 t835
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [T,T,F] t829 = true := checkShortTree_node_of h830_ok t831_ok t835_ok
private def t826 : ShortTree := SN (some h827) t828 t829
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [T,F] t826 = true := checkShortTree_node_of h827_ok t828_ok t829_ok
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [F] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t836 : ShortTree := (PR 7 0)
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [T] t836 = true := rfl
private def t822 : ShortTree := SN none t823 t836
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_2762 2 F [] t822 = true := checkShortTree_node_of rfl t823_ok t836_ok
private theorem st_2762_ok : ∃ st mv, certSigmaS10Tbl.get 2762 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2762) (mv := MF 2 F (LS (SW 3504 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) t822) rfl (checkSigmaMove_freeze_of rfl rfl t822_ok)

private def st_2763 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def t837 : ShortTree := (SN none (SN (some (DF 4)) (PR 3 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 3508 0 0 0 0 [0,4,1,3,2]))) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3470 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_2763 1 F [] t837 = true := rfl
private theorem st_2763_ok : ∃ st mv, certSigmaS10Tbl.get 2763 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2763) (mv := MF 1 F (LS (SW 3507 1 0 0 0 [4,5,7,6,0,1,3,2])) t837) rfl (checkSigmaMove_freeze_of rfl rfl t837_ok)

private def st_2764 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t838 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 5)) (SL (HS (SW 2767 0 0 0 0 [0,1,2,4,3]))) PF))) PF) PF))) (PL 8 1))) (PL 4 1)) (PL 4 1)))
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_2764 1 T [] t838 = true := rfl
private theorem st_2764_ok : ∃ st mv, certSigmaS10Tbl.get 2764 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2764) (mv := MF 1 T (LS (SW 3509 1 0 0 0 [5,6,7,8,0,1,4,2,3])) t838) rfl (checkSigmaMove_freeze_of rfl rfl t838_ok)

private def st_2765 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def t839 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (HS (SW 3511 0 1 0 0 [6,0,1,2,7,3,4,5]))) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF) PF)) PF))) PF) (PR 5 2))) (PR 6 0))
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_2765 2 F [] t839 = true := rfl
private theorem st_2765_ok : ∃ st mv, certSigmaS10Tbl.get 2765 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2765) (mv := MF 2 F (LS (SW 3510 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t839) rfl (checkSigmaMove_freeze_of rfl rfl t839_ok)

private def sl7 : List SigmaMove := [
  (MF 1 F (LS (SW 3512 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3475 0 0 0 0 [4,0,1,3,2]))) (PR 4 0) (PR 6 1))) PF) (PR 3 2))) (PR 4 0))),
  (MF 0 F (LS (SW 3513 0 0 0 0 [0,1,2,3,4])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2766 sl7 = true := rfl

private def st_2768 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 7)
private def h842 : HereWit := (HS (SW 3731 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h842_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F] h842 = true := rfl
private def h844_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T]] [] [T]),(SF [1] [] [F,F,T] [T,F,F,T]),(SF [2] [] [F,F,T] [T,F,F,T])] 7)
private def d845_tl : List DesubTree := [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8)]
private theorem d845_tl_ok : checkDesubChildren certSigmaS10Tbl h844_st A0 1 T 5 d845_tl = true := rfl
private def d846 : DesubTree := (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])
private theorem d846_ok : checkDesubTree certSigmaS10Tbl h844_st (A0.setS 1 4) d846 = true := rfl
private def d845_l4 : List DesubTree := d846 :: d845_tl
private theorem d845_l4_ok : checkDesubChildren certSigmaS10Tbl h844_st A0 1 T 4 d845_l4 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d847 : DesubTree := (DL 8)
private theorem d847_ok : checkDesubTree certSigmaS10Tbl h844_st (A0.setS 1 3) d847 = true := rfl
private def d845_l3 : List DesubTree := d847 :: d845_l4
private theorem d845_l3_ok : checkDesubChildren certSigmaS10Tbl h844_st A0 1 T 3 d845_l3 = true := checkDesubChildren_cons_of d847_ok d845_l4_ok
private def d848 : DesubTree := (DL 8)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl h844_st (A0.setS 1 2) d848 = true := rfl
private def d845_l2 : List DesubTree := d848 :: d845_l3
private theorem d845_l2_ok : checkDesubChildren certSigmaS10Tbl h844_st A0 1 T 2 d845_l2 = true := checkDesubChildren_cons_of d848_ok d845_l3_ok
private def d849 : DesubTree := (DL 8)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl h844_st (A0.setS 1 1) d849 = true := rfl
private def d845_l1 : List DesubTree := d849 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS10Tbl h844_st A0 1 T 1 d845_l1 = true := checkDesubChildren_cons_of d849_ok d845_l2_ok
private def d850_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d850_tl_ok : checkDesubChildren certSigmaS10Tbl h844_st (A0.setS 1 0) 0 F 4 d850_tl = true := rfl
private def d851 : DesubTree := (DG 0 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl h844_st ((A0.setS 1 0).setP 0 3) d851 = true := rfl
private def d850_l3 : List DesubTree := d851 :: d850_tl
private theorem d850_l3_ok : checkDesubChildren certSigmaS10Tbl h844_st (A0.setS 1 0) 0 F 3 d850_l3 = true := checkDesubChildren_cons_of d851_ok d850_tl_ok
private def d852 : DesubTree := (DG 0 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl h844_st ((A0.setS 1 0).setP 0 2) d852 = true := rfl
private def d850_l2 : List DesubTree := d852 :: d850_l3
private theorem d850_l2_ok : checkDesubChildren certSigmaS10Tbl h844_st (A0.setS 1 0) 0 F 2 d850_l2 = true := checkDesubChildren_cons_of d852_ok d850_l3_ok
private def d853 : DesubTree := (DR 0)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl h844_st ((A0.setS 1 0).setP 0 1) d853 = true := rfl
private def d850_l1 : List DesubTree := d853 :: d850_l2
private theorem d850_l1_ok : checkDesubChildren certSigmaS10Tbl h844_st (A0.setS 1 0) 0 F 1 d850_l1 = true := checkDesubChildren_cons_of d853_ok d850_l2_ok
private def d854 : DesubTree := (DR 0)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl h844_st ((A0.setS 1 0).setP 0 0) d854 = true := rfl
private def d850_l0 : List DesubTree := d854 :: d850_l1
private theorem d850_l0_ok : checkDesubChildren certSigmaS10Tbl h844_st (A0.setS 1 0) 0 F 0 d850_l0 = true := checkDesubChildren_cons_of d854_ok d850_l1_ok
private def d850 : DesubTree := BP 0 d850_l0
private theorem d850_ok : checkDesubTree certSigmaS10Tbl h844_st (A0.setS 1 0) d850 = true := checkDesubTree_branchP_of rfl d850_l0_ok
private def d845_l0 : List DesubTree := d850 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS10Tbl h844_st A0 1 T 0 d845_l0 = true := checkDesubChildren_cons_of d850_ok d845_l1_ok
private def d845 : DesubTree := BS 1 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS10Tbl h844_st A0 d845 = true := checkDesubTree_branchS_of rfl d845_l0_ok
private def h844 : HereWit := HD d845
private theorem h844_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F] h844 = true := checkHereWit_deadDesub_of (st' := h844_st) rfl d845_ok
private def t855 : ShortTree := PF
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,F] t855 = true := rfl
private def h857 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h857_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T] h857 = true := rfl
private def h859 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h859_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F] h859 = true := rfl
private def h861 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h861_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F] h861 = true := rfl
private def t862 : ShortTree := PF
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,F] t862 = true := rfl
private def h864 : HereWit := (HS (SW 2769 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h864_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T] h864 = true := rfl
private def h866 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h866_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,F] h866 = true := rfl
private def t867 : ShortTree := PF
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,F] t867 = true := rfl
private def h869_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [2] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T])] 7)
private def d870_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d870_tl_ok : checkDesubChildren certSigmaS10Tbl h869_st A0 1 T 1 d870_tl = true := rfl
private def d871_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d871_tl_ok : checkDesubChildren certSigmaS10Tbl h869_st (A0.setS 1 0) 0 F 4 d871_tl = true := rfl
private def d872 : DesubTree := (DG 0 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl h869_st ((A0.setS 1 0).setP 0 3) d872 = true := rfl
private def d871_l3 : List DesubTree := d872 :: d871_tl
private theorem d871_l3_ok : checkDesubChildren certSigmaS10Tbl h869_st (A0.setS 1 0) 0 F 3 d871_l3 = true := checkDesubChildren_cons_of d872_ok d871_tl_ok
private def d873 : DesubTree := (DG 0 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl h869_st ((A0.setS 1 0).setP 0 2) d873 = true := rfl
private def d871_l2 : List DesubTree := d873 :: d871_l3
private theorem d871_l2_ok : checkDesubChildren certSigmaS10Tbl h869_st (A0.setS 1 0) 0 F 2 d871_l2 = true := checkDesubChildren_cons_of d873_ok d871_l3_ok
private def d874 : DesubTree := (DR 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl h869_st ((A0.setS 1 0).setP 0 1) d874 = true := rfl
private def d871_l1 : List DesubTree := d874 :: d871_l2
private theorem d871_l1_ok : checkDesubChildren certSigmaS10Tbl h869_st (A0.setS 1 0) 0 F 1 d871_l1 = true := checkDesubChildren_cons_of d874_ok d871_l2_ok
private def d875 : DesubTree := (DR 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl h869_st ((A0.setS 1 0).setP 0 0) d875 = true := rfl
private def d871_l0 : List DesubTree := d875 :: d871_l1
private theorem d871_l0_ok : checkDesubChildren certSigmaS10Tbl h869_st (A0.setS 1 0) 0 F 0 d871_l0 = true := checkDesubChildren_cons_of d875_ok d871_l1_ok
private def d871 : DesubTree := BP 0 d871_l0
private theorem d871_ok : checkDesubTree certSigmaS10Tbl h869_st (A0.setS 1 0) d871 = true := checkDesubTree_branchP_of rfl d871_l0_ok
private def d870_l0 : List DesubTree := d871 :: d870_tl
private theorem d870_l0_ok : checkDesubChildren certSigmaS10Tbl h869_st A0 1 T 0 d870_l0 = true := checkDesubChildren_cons_of d871_ok d870_tl_ok
private def d870 : DesubTree := BS 1 d870_l0
private theorem d870_ok : checkDesubTree certSigmaS10Tbl h869_st A0 d870 = true := checkDesubTree_branchS_of rfl d870_l0_ok
private def h869 : HereWit := HD d870
private theorem h869_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,F,T] h869 = true := checkHereWit_deadDesub_of (st' := h869_st) rfl d870_ok
private def t876 : ShortTree := PF
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,F] t876 = true := rfl
private def h878 : HereWit := (DF 2)
private theorem h878_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,F,T,T] h878 = true := rfl
private def h880 : HereWit := (DF 2)
private theorem h880_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,F,T,T,F] h880 = true := rfl
private def h882 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h882_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,F,T,T,F,F] h882 = true := rfl
private def t883 : ShortTree := PF
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,T,F,F,F] t883 = true := rfl
private def t884 : ShortTree := (SL (HS (SW 2770 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,T,F,F,T] t884 = true := rfl
private def t881 : ShortTree := SN (some h882) t883 t884
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,T,F,F] t881 = true := checkShortTree_node_of h882_ok t883_ok t884_ok
private def t885 : ShortTree := PF
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,T,F,T] t885 = true := rfl
private def t879 : ShortTree := SN (some h880) t881 t885
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,T,F] t879 = true := checkShortTree_node_of h880_ok t881_ok t885_ok
private def t886 : ShortTree := PF
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,T,T] t886 = true := rfl
private def t877 : ShortTree := SN (some h878) t879 t886
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T,T] t877 = true := checkShortTree_node_of h878_ok t879_ok t886_ok
private def t868 : ShortTree := SN (some h869) t876 t877
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F,T] t868 = true := checkShortTree_node_of h869_ok t876_ok t877_ok
private def t865 : ShortTree := SN (some h866) t867 t868
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,F] t865 = true := checkShortTree_node_of h866_ok t867_ok t868_ok
private def h888 : HereWit := (DF 2)
private theorem h888_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,T] h888 = true := rfl
private def h890 : HereWit := (DF 2)
private theorem h890_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,T,F] h890 = true := rfl
private def h892_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T])] 7)
private def d893_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d893_tl_ok : checkDesubChildren certSigmaS10Tbl h892_st A0 1 T 1 d893_tl = true := rfl
private def d894_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d894_tl_ok : checkDesubChildren certSigmaS10Tbl h892_st (A0.setS 1 0) 0 F 4 d894_tl = true := rfl
private def d895 : DesubTree := (DG 0 0)
private theorem d895_ok : checkDesubTree certSigmaS10Tbl h892_st ((A0.setS 1 0).setP 0 3) d895 = true := rfl
private def d894_l3 : List DesubTree := d895 :: d894_tl
private theorem d894_l3_ok : checkDesubChildren certSigmaS10Tbl h892_st (A0.setS 1 0) 0 F 3 d894_l3 = true := checkDesubChildren_cons_of d895_ok d894_tl_ok
private def d896 : DesubTree := (DG 0 0)
private theorem d896_ok : checkDesubTree certSigmaS10Tbl h892_st ((A0.setS 1 0).setP 0 2) d896 = true := rfl
private def d894_l2 : List DesubTree := d896 :: d894_l3
private theorem d894_l2_ok : checkDesubChildren certSigmaS10Tbl h892_st (A0.setS 1 0) 0 F 2 d894_l2 = true := checkDesubChildren_cons_of d896_ok d894_l3_ok
private def d897 : DesubTree := (DR 0)
private theorem d897_ok : checkDesubTree certSigmaS10Tbl h892_st ((A0.setS 1 0).setP 0 1) d897 = true := rfl
private def d894_l1 : List DesubTree := d897 :: d894_l2
private theorem d894_l1_ok : checkDesubChildren certSigmaS10Tbl h892_st (A0.setS 1 0) 0 F 1 d894_l1 = true := checkDesubChildren_cons_of d897_ok d894_l2_ok
private def d898 : DesubTree := (DR 0)
private theorem d898_ok : checkDesubTree certSigmaS10Tbl h892_st ((A0.setS 1 0).setP 0 0) d898 = true := rfl
private def d894_l0 : List DesubTree := d898 :: d894_l1
private theorem d894_l0_ok : checkDesubChildren certSigmaS10Tbl h892_st (A0.setS 1 0) 0 F 0 d894_l0 = true := checkDesubChildren_cons_of d898_ok d894_l1_ok
private def d894 : DesubTree := BP 0 d894_l0
private theorem d894_ok : checkDesubTree certSigmaS10Tbl h892_st (A0.setS 1 0) d894 = true := checkDesubTree_branchP_of rfl d894_l0_ok
private def d893_l0 : List DesubTree := d894 :: d893_tl
private theorem d893_l0_ok : checkDesubChildren certSigmaS10Tbl h892_st A0 1 T 0 d893_l0 = true := checkDesubChildren_cons_of d894_ok d893_tl_ok
private def d893 : DesubTree := BS 1 d893_l0
private theorem d893_ok : checkDesubTree certSigmaS10Tbl h892_st A0 d893 = true := checkDesubTree_branchS_of rfl d893_l0_ok
private def h892 : HereWit := HD d893
private theorem h892_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,T,F,F] h892 = true := checkHereWit_deadDesub_of (st' := h892_st) rfl d893_ok
private def t899 : ShortTree := PF
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,F,F] t899 = true := rfl
private def h901 : HereWit := (DF 2)
private theorem h901_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,T,F,F,T] h901 = true := rfl
private def h903 : HereWit := (DF 2)
private theorem h903_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,F,T,T,F,F,T,F] h903 = true := rfl
private def t904 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t904 = true := rfl
private def t905 : ShortTree := PF
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t905 = true := rfl
private def t902 : ShortTree := SN (some h903) t904 t905
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,F,T,F] t902 = true := checkShortTree_node_of h903_ok t904_ok t905_ok
private def t906 : ShortTree := PF
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,F,T,T] t906 = true := rfl
private def t900 : ShortTree := SN (some h901) t902 t906
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,F,T] t900 = true := checkShortTree_node_of h901_ok t902_ok t906_ok
private def t891 : ShortTree := SN (some h892) t899 t900
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,F] t891 = true := checkShortTree_node_of h892_ok t899_ok t900_ok
private def t907 : ShortTree := PF
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F,T] t907 = true := rfl
private def t889 : ShortTree := SN (some h890) t891 t907
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,F] t889 = true := checkShortTree_node_of h890_ok t891_ok t907_ok
private def t908 : ShortTree := PF
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T,T] t908 = true := rfl
private def t887 : ShortTree := SN (some h888) t889 t908
private theorem t887_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T,T] t887 = true := checkShortTree_node_of h888_ok t889_ok t908_ok
private def t863 : ShortTree := SN (some h864) t865 t887
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F,T] t863 = true := checkShortTree_node_of h864_ok t865_ok t887_ok
private def t860 : ShortTree := SN (some h861) t862 t863
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,F] t860 = true := checkShortTree_node_of h861_ok t862_ok t863_ok
private def h910 : HereWit := (HS (SW 2771 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h910_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,T] h910 = true := rfl
private def t911 : ShortTree := PF
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,F] t911 = true := rfl
private def h913 : HereWit := (DF 2)
private theorem h913_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,T,T] h913 = true := rfl
private def h915 : HereWit := (DF 2)
private theorem h915_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,T,T,F] h915 = true := rfl
private def h917_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T])] 7)
private def d918_tl : List DesubTree := [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8)]
private theorem d918_tl_ok : checkDesubChildren certSigmaS10Tbl h917_st A0 1 T 5 d918_tl = true := rfl
private def d919 : DesubTree := (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])
private theorem d919_ok : checkDesubTree certSigmaS10Tbl h917_st (A0.setS 1 4) d919 = true := rfl
private def d918_l4 : List DesubTree := d919 :: d918_tl
private theorem d918_l4_ok : checkDesubChildren certSigmaS10Tbl h917_st A0 1 T 4 d918_l4 = true := checkDesubChildren_cons_of d919_ok d918_tl_ok
private def d920 : DesubTree := (DL 8)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl h917_st (A0.setS 1 3) d920 = true := rfl
private def d918_l3 : List DesubTree := d920 :: d918_l4
private theorem d918_l3_ok : checkDesubChildren certSigmaS10Tbl h917_st A0 1 T 3 d918_l3 = true := checkDesubChildren_cons_of d920_ok d918_l4_ok
private def d921 : DesubTree := (DL 8)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl h917_st (A0.setS 1 2) d921 = true := rfl
private def d918_l2 : List DesubTree := d921 :: d918_l3
private theorem d918_l2_ok : checkDesubChildren certSigmaS10Tbl h917_st A0 1 T 2 d918_l2 = true := checkDesubChildren_cons_of d921_ok d918_l3_ok
private def d922 : DesubTree := (DL 8)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl h917_st (A0.setS 1 1) d922 = true := rfl
private def d918_l1 : List DesubTree := d922 :: d918_l2
private theorem d918_l1_ok : checkDesubChildren certSigmaS10Tbl h917_st A0 1 T 1 d918_l1 = true := checkDesubChildren_cons_of d922_ok d918_l2_ok
private def d923 : DesubTree := (DL 8)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl h917_st (A0.setS 1 0) d923 = true := rfl
private def d918_l0 : List DesubTree := d923 :: d918_l1
private theorem d918_l0_ok : checkDesubChildren certSigmaS10Tbl h917_st A0 1 T 0 d918_l0 = true := checkDesubChildren_cons_of d923_ok d918_l1_ok
private def d918 : DesubTree := BS 1 d918_l0
private theorem d918_ok : checkDesubTree certSigmaS10Tbl h917_st A0 d918 = true := checkDesubTree_branchS_of rfl d918_l0_ok
private def h917 : HereWit := HD d918
private theorem h917_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,T,T,F,F] h917 = true := checkHereWit_deadDesub_of (st' := h917_st) rfl d918_ok
private def t924 : ShortTree := PF
private theorem t924_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,F,F] t924 = true := rfl
private def h926 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h926_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,T,T,F,F,T] h926 = true := rfl
private def h928 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h928_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,F,T,T,F,F,T,F] h928 = true := rfl
private def t929 : ShortTree := PF
private theorem t929_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,F,T,F,F] t929 = true := rfl
private def t930 : ShortTree := (SN (some (HS (SW 2772 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF (SL (DF 2)))
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,F,T,F,T] t930 = true := rfl
private def t927 : ShortTree := SN (some h928) t929 t930
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,F,T,F] t927 = true := checkShortTree_node_of h928_ok t929_ok t930_ok
private def t931 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2773 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF) PF)
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,F,T,T] t931 = true := rfl
private def t925 : ShortTree := SN (some h926) t927 t931
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,F,T] t925 = true := checkShortTree_node_of h926_ok t927_ok t931_ok
private def t916 : ShortTree := SN (some h917) t924 t925
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,F] t916 = true := checkShortTree_node_of h917_ok t924_ok t925_ok
private def t932 : ShortTree := PF
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F,T] t932 = true := rfl
private def t914 : ShortTree := SN (some h915) t916 t932
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,F] t914 = true := checkShortTree_node_of h915_ok t916_ok t932_ok
private def t933 : ShortTree := PF
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T,T] t933 = true := rfl
private def t912 : ShortTree := SN (some h913) t914 t933
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T,T] t912 = true := checkShortTree_node_of h913_ok t914_ok t933_ok
private def t909 : ShortTree := SN (some h910) t911 t912
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F,T] t909 = true := checkShortTree_node_of h910_ok t911_ok t912_ok
private def t858 : ShortTree := SN (some h859) t860 t909
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,F] t858 = true := checkShortTree_node_of h859_ok t860_ok t909_ok
private def h935 : HereWit := (DF 2)
private theorem h935_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T] h935 = true := rfl
private def h937 : HereWit := (DF 2)
private theorem h937_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T,F] h937 = true := rfl
private def h939 : HereWit := (HS (SW 2774 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h939_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T,F,F] h939 = true := rfl
private def t940 : ShortTree := PF
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,F] t940 = true := rfl
private def h942 : HereWit := (DF 2)
private theorem h942_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T,F,F,T] h942 = true := rfl
private def h944 : HereWit := (DF 2)
private theorem h944_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T,F,F,T,F] h944 = true := rfl
private def h946_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T])] 7)
private def d947_tl : List DesubTree := [(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8)]
private theorem d947_tl_ok : checkDesubChildren certSigmaS10Tbl h946_st A0 1 T 5 d947_tl = true := rfl
private def d948 : DesubTree := (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])
private theorem d948_ok : checkDesubTree certSigmaS10Tbl h946_st (A0.setS 1 4) d948 = true := rfl
private def d947_l4 : List DesubTree := d948 :: d947_tl
private theorem d947_l4_ok : checkDesubChildren certSigmaS10Tbl h946_st A0 1 T 4 d947_l4 = true := checkDesubChildren_cons_of d948_ok d947_tl_ok
private def d949 : DesubTree := (DL 8)
private theorem d949_ok : checkDesubTree certSigmaS10Tbl h946_st (A0.setS 1 3) d949 = true := rfl
private def d947_l3 : List DesubTree := d949 :: d947_l4
private theorem d947_l3_ok : checkDesubChildren certSigmaS10Tbl h946_st A0 1 T 3 d947_l3 = true := checkDesubChildren_cons_of d949_ok d947_l4_ok
private def d950 : DesubTree := (DL 8)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl h946_st (A0.setS 1 2) d950 = true := rfl
private def d947_l2 : List DesubTree := d950 :: d947_l3
private theorem d947_l2_ok : checkDesubChildren certSigmaS10Tbl h946_st A0 1 T 2 d947_l2 = true := checkDesubChildren_cons_of d950_ok d947_l3_ok
private def d951 : DesubTree := (DL 8)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl h946_st (A0.setS 1 1) d951 = true := rfl
private def d947_l1 : List DesubTree := d951 :: d947_l2
private theorem d947_l1_ok : checkDesubChildren certSigmaS10Tbl h946_st A0 1 T 1 d947_l1 = true := checkDesubChildren_cons_of d951_ok d947_l2_ok
private def d952 : DesubTree := (DL 8)
private theorem d952_ok : checkDesubTree certSigmaS10Tbl h946_st (A0.setS 1 0) d952 = true := rfl
private def d947_l0 : List DesubTree := d952 :: d947_l1
private theorem d947_l0_ok : checkDesubChildren certSigmaS10Tbl h946_st A0 1 T 0 d947_l0 = true := checkDesubChildren_cons_of d952_ok d947_l1_ok
private def d947 : DesubTree := BS 1 d947_l0
private theorem d947_ok : checkDesubTree certSigmaS10Tbl h946_st A0 d947 = true := checkDesubTree_branchS_of rfl d947_l0_ok
private def h946 : HereWit := HD d947
private theorem h946_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T,F,F,T,F,F] h946 = true := checkHereWit_deadDesub_of (st' := h946_st) rfl d947_ok
private def t953 : ShortTree := PF
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,F,F] t953 = true := rfl
private def h955 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h955_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T,F,F,T,F,F,T] h955 = true := rfl
private def h957 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h957_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,F,T,T,F,F,T,F,F,T,F] h957 = true := rfl
private def t958 : ShortTree := PF
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,F,T,F,F] t958 = true := rfl
private def t959 : ShortTree := (SL (HS (SW 2775 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,F,T,F,T] t959 = true := rfl
private def t956 : ShortTree := SN (some h957) t958 t959
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,F,T,F] t956 = true := checkShortTree_node_of h957_ok t958_ok t959_ok
private def t960 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,F,T,T] t960 = true := rfl
private def t954 : ShortTree := SN (some h955) t956 t960
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,F,T] t954 = true := checkShortTree_node_of h955_ok t956_ok t960_ok
private def t945 : ShortTree := SN (some h946) t953 t954
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,F] t945 = true := checkShortTree_node_of h946_ok t953_ok t954_ok
private def t961 : ShortTree := PF
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F,T] t961 = true := rfl
private def t943 : ShortTree := SN (some h944) t945 t961
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,F] t943 = true := checkShortTree_node_of h944_ok t945_ok t961_ok
private def t962 : ShortTree := PF
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T,T] t962 = true := rfl
private def t941 : ShortTree := SN (some h942) t943 t962
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F,T] t941 = true := checkShortTree_node_of h942_ok t943_ok t962_ok
private def t938 : ShortTree := SN (some h939) t940 t941
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,F] t938 = true := checkShortTree_node_of h939_ok t940_ok t941_ok
private def t963 : ShortTree := PF
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F,T] t963 = true := rfl
private def t936 : ShortTree := SN (some h937) t938 t963
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,F] t936 = true := checkShortTree_node_of h937_ok t938_ok t963_ok
private def t964 : ShortTree := PF
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T,T] t964 = true := rfl
private def t934 : ShortTree := SN (some h935) t936 t964
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T,T] t934 = true := checkShortTree_node_of h935_ok t936_ok t964_ok
private def t856 : ShortTree := SN (some h857) t858 t934
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F,T] t856 = true := checkShortTree_node_of h857_ok t858_ok t934_ok
private def t843 : ShortTree := SN (some h844) t855 t856
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,F] t843 = true := checkShortTree_node_of h844_ok t855_ok t856_ok
private def h966_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T]),(SF [1] [] [F,T,T] [T,F,T,T]),(SF [2] [] [F,T,T] [T,F,T,T])] 7)
private def d967_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d967_tl_ok : checkDesubChildren certSigmaS10Tbl h966_st A0 1 F 3 d967_tl = true := rfl
private def d968_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d968_tl_ok : checkDesubChildren certSigmaS10Tbl h966_st (A0.setP 1 2) 0 T 5 d968_tl = true := rfl
private def d969 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d969_ok : checkDesubTree certSigmaS10Tbl h966_st ((A0.setP 1 2).setS 0 4) d969 = true := rfl
private def d968_l4 : List DesubTree := d969 :: d968_tl
private theorem d968_l4_ok : checkDesubChildren certSigmaS10Tbl h966_st (A0.setP 1 2) 0 T 4 d968_l4 = true := checkDesubChildren_cons_of d969_ok d968_tl_ok
private def d970 : DesubTree := (DG 0 1)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl h966_st ((A0.setP 1 2).setS 0 3) d970 = true := rfl
private def d968_l3 : List DesubTree := d970 :: d968_l4
private theorem d968_l3_ok : checkDesubChildren certSigmaS10Tbl h966_st (A0.setP 1 2) 0 T 3 d968_l3 = true := checkDesubChildren_cons_of d970_ok d968_l4_ok
private def d971 : DesubTree := (DG 0 1)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl h966_st ((A0.setP 1 2).setS 0 2) d971 = true := rfl
private def d968_l2 : List DesubTree := d971 :: d968_l3
private theorem d968_l2_ok : checkDesubChildren certSigmaS10Tbl h966_st (A0.setP 1 2) 0 T 2 d968_l2 = true := checkDesubChildren_cons_of d971_ok d968_l3_ok
private def d972 : DesubTree := (DG 0 1)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl h966_st ((A0.setP 1 2).setS 0 1) d972 = true := rfl
private def d968_l1 : List DesubTree := d972 :: d968_l2
private theorem d968_l1_ok : checkDesubChildren certSigmaS10Tbl h966_st (A0.setP 1 2) 0 T 1 d968_l1 = true := checkDesubChildren_cons_of d972_ok d968_l2_ok
private def d973 : DesubTree := (DG 0 1)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl h966_st ((A0.setP 1 2).setS 0 0) d973 = true := rfl
private def d968_l0 : List DesubTree := d973 :: d968_l1
private theorem d968_l0_ok : checkDesubChildren certSigmaS10Tbl h966_st (A0.setP 1 2) 0 T 0 d968_l0 = true := checkDesubChildren_cons_of d973_ok d968_l1_ok
private def d968 : DesubTree := BS 0 d968_l0
private theorem d968_ok : checkDesubTree certSigmaS10Tbl h966_st (A0.setP 1 2) d968 = true := checkDesubTree_branchS_of rfl d968_l0_ok
private def d967_l2 : List DesubTree := d968 :: d967_tl
private theorem d967_l2_ok : checkDesubChildren certSigmaS10Tbl h966_st A0 1 F 2 d967_l2 = true := checkDesubChildren_cons_of d968_ok d967_tl_ok
private def d974 : DesubTree := (DR 3)
private theorem d974_ok : checkDesubTree certSigmaS10Tbl h966_st (A0.setP 1 1) d974 = true := rfl
private def d967_l1 : List DesubTree := d974 :: d967_l2
private theorem d967_l1_ok : checkDesubChildren certSigmaS10Tbl h966_st A0 1 F 1 d967_l1 = true := checkDesubChildren_cons_of d974_ok d967_l2_ok
private def d975 : DesubTree := (DR 3)
private theorem d975_ok : checkDesubTree certSigmaS10Tbl h966_st (A0.setP 1 0) d975 = true := rfl
private def d967_l0 : List DesubTree := d975 :: d967_l1
private theorem d967_l0_ok : checkDesubChildren certSigmaS10Tbl h966_st A0 1 F 0 d967_l0 = true := checkDesubChildren_cons_of d975_ok d967_l1_ok
private def d967 : DesubTree := BP 1 d967_l0
private theorem d967_ok : checkDesubTree certSigmaS10Tbl h966_st A0 d967 = true := checkDesubTree_branchP_of rfl d967_l0_ok
private def h966 : HereWit := HD d967
private theorem h966_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T] h966 = true := checkHereWit_deadDesub_of (st' := h966_st) rfl d967_ok
private def t976 : ShortTree := (PL 2 1)
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,F] t976 = true := rfl
private def h978 : HereWit := (DF 2)
private theorem h978_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T] h978 = true := rfl
private def h980 : HereWit := (DF 2)
private theorem h980_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F] h980 = true := rfl
private def h982 : HereWit := (HS (SW 2776 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h982_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F] h982 = true := rfl
private def t983 : ShortTree := PF
private theorem t983_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,F] t983 = true := rfl
private def h985 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h985_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T] h985 = true := rfl
private def h987 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h987_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,F] h987 = true := rfl
private def t988 : ShortTree := (PL 2 1)
private theorem t988_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,F] t988 = true := rfl
private def h990_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [2] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T])] 7)
private def d991_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d991_tl_ok : checkDesubChildren certSigmaS10Tbl h990_st A0 1 T 1 d991_tl = true := rfl
private def d992_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d992_tl_ok : checkDesubChildren certSigmaS10Tbl h990_st (A0.setS 1 0) 0 F 4 d992_tl = true := rfl
private def d993 : DesubTree := (DG 0 0)
private theorem d993_ok : checkDesubTree certSigmaS10Tbl h990_st ((A0.setS 1 0).setP 0 3) d993 = true := rfl
private def d992_l3 : List DesubTree := d993 :: d992_tl
private theorem d992_l3_ok : checkDesubChildren certSigmaS10Tbl h990_st (A0.setS 1 0) 0 F 3 d992_l3 = true := checkDesubChildren_cons_of d993_ok d992_tl_ok
private def d994 : DesubTree := (DG 0 0)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl h990_st ((A0.setS 1 0).setP 0 2) d994 = true := rfl
private def d992_l2 : List DesubTree := d994 :: d992_l3
private theorem d992_l2_ok : checkDesubChildren certSigmaS10Tbl h990_st (A0.setS 1 0) 0 F 2 d992_l2 = true := checkDesubChildren_cons_of d994_ok d992_l3_ok
private def d995 : DesubTree := (DR 0)
private theorem d995_ok : checkDesubTree certSigmaS10Tbl h990_st ((A0.setS 1 0).setP 0 1) d995 = true := rfl
private def d992_l1 : List DesubTree := d995 :: d992_l2
private theorem d992_l1_ok : checkDesubChildren certSigmaS10Tbl h990_st (A0.setS 1 0) 0 F 1 d992_l1 = true := checkDesubChildren_cons_of d995_ok d992_l2_ok
private def d996 : DesubTree := (DR 0)
private theorem d996_ok : checkDesubTree certSigmaS10Tbl h990_st ((A0.setS 1 0).setP 0 0) d996 = true := rfl
private def d992_l0 : List DesubTree := d996 :: d992_l1
private theorem d992_l0_ok : checkDesubChildren certSigmaS10Tbl h990_st (A0.setS 1 0) 0 F 0 d992_l0 = true := checkDesubChildren_cons_of d996_ok d992_l1_ok
private def d992 : DesubTree := BP 0 d992_l0
private theorem d992_ok : checkDesubTree certSigmaS10Tbl h990_st (A0.setS 1 0) d992 = true := checkDesubTree_branchP_of rfl d992_l0_ok
private def d991_l0 : List DesubTree := d992 :: d991_tl
private theorem d991_l0_ok : checkDesubChildren certSigmaS10Tbl h990_st A0 1 T 0 d991_l0 = true := checkDesubChildren_cons_of d992_ok d991_tl_ok
private def d991 : DesubTree := BS 1 d991_l0
private theorem d991_ok : checkDesubTree certSigmaS10Tbl h990_st A0 d991 = true := checkDesubTree_branchS_of rfl d991_l0_ok
private def h990 : HereWit := HD d991
private theorem h990_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,F,T] h990 = true := checkHereWit_deadDesub_of (st' := h990_st) rfl d991_ok
private def t997 : ShortTree := PF
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,F] t997 = true := rfl
private def h999 : HereWit := (DF 2)
private theorem h999_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,F,T,T] h999 = true := rfl
private def h1001 : HereWit := (DF 2)
private theorem h1001_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,F,T,T,F] h1001 = true := rfl
private def h1003 : HereWit := (HS (SW 2777 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h1003_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,F,T,T,F,F] h1003 = true := rfl
private def t1004 : ShortTree := PF
private theorem t1004_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,T,F,F,F] t1004 = true := rfl
private def t1005 : ShortTree := (SL (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)])))
private theorem t1005_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,T,F,F,T] t1005 = true := rfl
private def t1002 : ShortTree := SN (some h1003) t1004 t1005
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,T,F,F] t1002 = true := checkShortTree_node_of h1003_ok t1004_ok t1005_ok
private def t1006 : ShortTree := PF
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,T,F,T] t1006 = true := rfl
private def t1000 : ShortTree := SN (some h1001) t1002 t1006
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,T,F] t1000 = true := checkShortTree_node_of h1001_ok t1002_ok t1006_ok
private def t1007 : ShortTree := PF
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,T,T] t1007 = true := rfl
private def t998 : ShortTree := SN (some h999) t1000 t1007
private theorem t998_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T,T] t998 = true := checkShortTree_node_of h999_ok t1000_ok t1007_ok
private def t989 : ShortTree := SN (some h990) t997 t998
private theorem t989_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F,T] t989 = true := checkShortTree_node_of h990_ok t997_ok t998_ok
private def t986 : ShortTree := SN (some h987) t988 t989
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,F] t986 = true := checkShortTree_node_of h987_ok t988_ok t989_ok
private def h1009 : HereWit := (DF 2)
private theorem h1009_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,T] h1009 = true := rfl
private def h1011 : HereWit := (DF 2)
private theorem h1011_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,T,F] h1011 = true := rfl
private def h1013_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T])] 7)
private def d1014_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d1014_tl_ok : checkDesubChildren certSigmaS10Tbl h1013_st A0 1 T 1 d1014_tl = true := rfl
private def d1015_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1015_tl_ok : checkDesubChildren certSigmaS10Tbl h1013_st (A0.setS 1 0) 0 F 4 d1015_tl = true := rfl
private def d1016 : DesubTree := (DG 0 0)
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl h1013_st ((A0.setS 1 0).setP 0 3) d1016 = true := rfl
private def d1015_l3 : List DesubTree := d1016 :: d1015_tl
private theorem d1015_l3_ok : checkDesubChildren certSigmaS10Tbl h1013_st (A0.setS 1 0) 0 F 3 d1015_l3 = true := checkDesubChildren_cons_of d1016_ok d1015_tl_ok
private def d1017 : DesubTree := (DG 0 0)
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl h1013_st ((A0.setS 1 0).setP 0 2) d1017 = true := rfl
private def d1015_l2 : List DesubTree := d1017 :: d1015_l3
private theorem d1015_l2_ok : checkDesubChildren certSigmaS10Tbl h1013_st (A0.setS 1 0) 0 F 2 d1015_l2 = true := checkDesubChildren_cons_of d1017_ok d1015_l3_ok
private def d1018 : DesubTree := (DR 0)
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl h1013_st ((A0.setS 1 0).setP 0 1) d1018 = true := rfl
private def d1015_l1 : List DesubTree := d1018 :: d1015_l2
private theorem d1015_l1_ok : checkDesubChildren certSigmaS10Tbl h1013_st (A0.setS 1 0) 0 F 1 d1015_l1 = true := checkDesubChildren_cons_of d1018_ok d1015_l2_ok
private def d1019 : DesubTree := (DR 0)
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl h1013_st ((A0.setS 1 0).setP 0 0) d1019 = true := rfl
private def d1015_l0 : List DesubTree := d1019 :: d1015_l1
private theorem d1015_l0_ok : checkDesubChildren certSigmaS10Tbl h1013_st (A0.setS 1 0) 0 F 0 d1015_l0 = true := checkDesubChildren_cons_of d1019_ok d1015_l1_ok
private def d1015 : DesubTree := BP 0 d1015_l0
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl h1013_st (A0.setS 1 0) d1015 = true := checkDesubTree_branchP_of rfl d1015_l0_ok
private def d1014_l0 : List DesubTree := d1015 :: d1014_tl
private theorem d1014_l0_ok : checkDesubChildren certSigmaS10Tbl h1013_st A0 1 T 0 d1014_l0 = true := checkDesubChildren_cons_of d1015_ok d1014_tl_ok
private def d1014 : DesubTree := BS 1 d1014_l0
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl h1013_st A0 d1014 = true := checkDesubTree_branchS_of rfl d1014_l0_ok
private def h1013 : HereWit := HD d1014
private theorem h1013_ok : checkHereWit certSigmaS10Tbl st_2768 3 [F,T,T,F,F,T,T,F,F] h1013 = true := checkHereWit_deadDesub_of (st' := h1013_st) rfl d1014_ok
private def t1020 : ShortTree := PF
private theorem t1020_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,T,F,F,F] t1020 = true := rfl
private def t1021 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2778 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF) PF)
private theorem t1021_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,T,F,F,T] t1021 = true := rfl
private def t1012 : ShortTree := SN (some h1013) t1020 t1021
private theorem t1012_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,T,F,F] t1012 = true := checkShortTree_node_of h1013_ok t1020_ok t1021_ok
private def t1022 : ShortTree := PF
private theorem t1022_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,T,F,T] t1022 = true := rfl
private def t1010 : ShortTree := SN (some h1011) t1012 t1022
private theorem t1010_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,T,F] t1010 = true := checkShortTree_node_of h1011_ok t1012_ok t1022_ok
private def t1023 : ShortTree := PF
private theorem t1023_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,T,T] t1023 = true := rfl
private def t1008 : ShortTree := SN (some h1009) t1010 t1023
private theorem t1008_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T,T] t1008 = true := checkShortTree_node_of h1009_ok t1010_ok t1023_ok
private def t984 : ShortTree := SN (some h985) t986 t1008
private theorem t984_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F,T] t984 = true := checkShortTree_node_of h985_ok t986_ok t1008_ok
private def t981 : ShortTree := SN (some h982) t983 t984
private theorem t981_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,F] t981 = true := checkShortTree_node_of h982_ok t983_ok t984_ok
private def t1024 : ShortTree := PF
private theorem t1024_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F,T] t1024 = true := rfl
private def t979 : ShortTree := SN (some h980) t981 t1024
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,F] t979 = true := checkShortTree_node_of h980_ok t981_ok t1024_ok
private def t1025 : ShortTree := PF
private theorem t1025_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T,T] t1025 = true := rfl
private def t977 : ShortTree := SN (some h978) t979 t1025
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T,T] t977 = true := checkShortTree_node_of h978_ok t979_ok t1025_ok
private def t965 : ShortTree := SN (some h966) t976 t977
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F,T] t965 = true := checkShortTree_node_of h966_ok t976_ok t977_ok
private def t841 : ShortTree := SN (some h842) t843 t965
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [F] t841 = true := checkShortTree_node_of h842_ok t843_ok t965_ok
private def h1027 : HereWit := (DF 2)
private theorem h1027_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T] h1027 = true := rfl
private def h1029 : HereWit := (DF 2)
private theorem h1029_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F] h1029 = true := rfl
private def h1031_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T]] [] [T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [2] [] [T,F,F,T] [T,T,F,F,T])] 7)
private def d1032_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d1032_tl_ok : checkDesubChildren certSigmaS10Tbl h1031_st A0 1 F 3 d1032_tl = true := rfl
private def d1033_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d1033_tl_ok : checkDesubChildren certSigmaS10Tbl h1031_st (A0.setP 1 2) 0 T 5 d1033_tl = true := rfl
private def d1034 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d1034_ok : checkDesubTree certSigmaS10Tbl h1031_st ((A0.setP 1 2).setS 0 4) d1034 = true := rfl
private def d1033_l4 : List DesubTree := d1034 :: d1033_tl
private theorem d1033_l4_ok : checkDesubChildren certSigmaS10Tbl h1031_st (A0.setP 1 2) 0 T 4 d1033_l4 = true := checkDesubChildren_cons_of d1034_ok d1033_tl_ok
private def d1035 : DesubTree := (DG 0 1)
private theorem d1035_ok : checkDesubTree certSigmaS10Tbl h1031_st ((A0.setP 1 2).setS 0 3) d1035 = true := rfl
private def d1033_l3 : List DesubTree := d1035 :: d1033_l4
private theorem d1033_l3_ok : checkDesubChildren certSigmaS10Tbl h1031_st (A0.setP 1 2) 0 T 3 d1033_l3 = true := checkDesubChildren_cons_of d1035_ok d1033_l4_ok
private def d1036 : DesubTree := (DG 0 1)
private theorem d1036_ok : checkDesubTree certSigmaS10Tbl h1031_st ((A0.setP 1 2).setS 0 2) d1036 = true := rfl
private def d1033_l2 : List DesubTree := d1036 :: d1033_l3
private theorem d1033_l2_ok : checkDesubChildren certSigmaS10Tbl h1031_st (A0.setP 1 2) 0 T 2 d1033_l2 = true := checkDesubChildren_cons_of d1036_ok d1033_l3_ok
private def d1037 : DesubTree := (DG 0 1)
private theorem d1037_ok : checkDesubTree certSigmaS10Tbl h1031_st ((A0.setP 1 2).setS 0 1) d1037 = true := rfl
private def d1033_l1 : List DesubTree := d1037 :: d1033_l2
private theorem d1033_l1_ok : checkDesubChildren certSigmaS10Tbl h1031_st (A0.setP 1 2) 0 T 1 d1033_l1 = true := checkDesubChildren_cons_of d1037_ok d1033_l2_ok
private def d1038 : DesubTree := (DG 0 1)
private theorem d1038_ok : checkDesubTree certSigmaS10Tbl h1031_st ((A0.setP 1 2).setS 0 0) d1038 = true := rfl
private def d1033_l0 : List DesubTree := d1038 :: d1033_l1
private theorem d1033_l0_ok : checkDesubChildren certSigmaS10Tbl h1031_st (A0.setP 1 2) 0 T 0 d1033_l0 = true := checkDesubChildren_cons_of d1038_ok d1033_l1_ok
private def d1033 : DesubTree := BS 0 d1033_l0
private theorem d1033_ok : checkDesubTree certSigmaS10Tbl h1031_st (A0.setP 1 2) d1033 = true := checkDesubTree_branchS_of rfl d1033_l0_ok
private def d1032_l2 : List DesubTree := d1033 :: d1032_tl
private theorem d1032_l2_ok : checkDesubChildren certSigmaS10Tbl h1031_st A0 1 F 2 d1032_l2 = true := checkDesubChildren_cons_of d1033_ok d1032_tl_ok
private def d1039 : DesubTree := (DR 3)
private theorem d1039_ok : checkDesubTree certSigmaS10Tbl h1031_st (A0.setP 1 1) d1039 = true := rfl
private def d1032_l1 : List DesubTree := d1039 :: d1032_l2
private theorem d1032_l1_ok : checkDesubChildren certSigmaS10Tbl h1031_st A0 1 F 1 d1032_l1 = true := checkDesubChildren_cons_of d1039_ok d1032_l2_ok
private def d1040 : DesubTree := (DR 3)
private theorem d1040_ok : checkDesubTree certSigmaS10Tbl h1031_st (A0.setP 1 0) d1040 = true := rfl
private def d1032_l0 : List DesubTree := d1040 :: d1032_l1
private theorem d1032_l0_ok : checkDesubChildren certSigmaS10Tbl h1031_st A0 1 F 0 d1032_l0 = true := checkDesubChildren_cons_of d1040_ok d1032_l1_ok
private def d1032 : DesubTree := BP 1 d1032_l0
private theorem d1032_ok : checkDesubTree certSigmaS10Tbl h1031_st A0 d1032 = true := checkDesubTree_branchP_of rfl d1032_l0_ok
private def h1031 : HereWit := HD d1032
private theorem h1031_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F] h1031 = true := checkHereWit_deadDesub_of (st' := h1031_st) rfl d1032_ok
private def t1041 : ShortTree := PF
private theorem t1041_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,F] t1041 = true := rfl
private def h1043 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1043_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T] h1043 = true := rfl
private def h1045 : HereWit := (HS (SW 2779 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h1045_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F] h1045 = true := rfl
private def h1047 : HereWit := (HS (SW 2780 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h1047_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,F] h1047 = true := rfl
private def t1048 : ShortTree := PF
private theorem t1048_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,F] t1048 = true := rfl
private def h1050 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1050_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,F,T] h1050 = true := rfl
private def h1052 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1052_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,F,T,F] h1052 = true := rfl
private def t1053 : ShortTree := PF
private theorem t1053_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,F,F] t1053 = true := rfl
private def h1055_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T])] 7)
private def d1056_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d1056_tl_ok : checkDesubChildren certSigmaS10Tbl h1055_st A0 1 T 1 d1056_tl = true := rfl
private def d1057_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1057_tl_ok : checkDesubChildren certSigmaS10Tbl h1055_st (A0.setS 1 0) 0 F 4 d1057_tl = true := rfl
private def d1058 : DesubTree := (DG 0 0)
private theorem d1058_ok : checkDesubTree certSigmaS10Tbl h1055_st ((A0.setS 1 0).setP 0 3) d1058 = true := rfl
private def d1057_l3 : List DesubTree := d1058 :: d1057_tl
private theorem d1057_l3_ok : checkDesubChildren certSigmaS10Tbl h1055_st (A0.setS 1 0) 0 F 3 d1057_l3 = true := checkDesubChildren_cons_of d1058_ok d1057_tl_ok
private def d1059 : DesubTree := (DG 0 0)
private theorem d1059_ok : checkDesubTree certSigmaS10Tbl h1055_st ((A0.setS 1 0).setP 0 2) d1059 = true := rfl
private def d1057_l2 : List DesubTree := d1059 :: d1057_l3
private theorem d1057_l2_ok : checkDesubChildren certSigmaS10Tbl h1055_st (A0.setS 1 0) 0 F 2 d1057_l2 = true := checkDesubChildren_cons_of d1059_ok d1057_l3_ok
private def d1060 : DesubTree := (DR 0)
private theorem d1060_ok : checkDesubTree certSigmaS10Tbl h1055_st ((A0.setS 1 0).setP 0 1) d1060 = true := rfl
private def d1057_l1 : List DesubTree := d1060 :: d1057_l2
private theorem d1057_l1_ok : checkDesubChildren certSigmaS10Tbl h1055_st (A0.setS 1 0) 0 F 1 d1057_l1 = true := checkDesubChildren_cons_of d1060_ok d1057_l2_ok
private def d1061 : DesubTree := (DR 0)
private theorem d1061_ok : checkDesubTree certSigmaS10Tbl h1055_st ((A0.setS 1 0).setP 0 0) d1061 = true := rfl
private def d1057_l0 : List DesubTree := d1061 :: d1057_l1
private theorem d1057_l0_ok : checkDesubChildren certSigmaS10Tbl h1055_st (A0.setS 1 0) 0 F 0 d1057_l0 = true := checkDesubChildren_cons_of d1061_ok d1057_l1_ok
private def d1057 : DesubTree := BP 0 d1057_l0
private theorem d1057_ok : checkDesubTree certSigmaS10Tbl h1055_st (A0.setS 1 0) d1057 = true := checkDesubTree_branchP_of rfl d1057_l0_ok
private def d1056_l0 : List DesubTree := d1057 :: d1056_tl
private theorem d1056_l0_ok : checkDesubChildren certSigmaS10Tbl h1055_st A0 1 T 0 d1056_l0 = true := checkDesubChildren_cons_of d1057_ok d1056_tl_ok
private def d1056 : DesubTree := BS 1 d1056_l0
private theorem d1056_ok : checkDesubTree certSigmaS10Tbl h1055_st A0 d1056 = true := checkDesubTree_branchS_of rfl d1056_l0_ok
private def h1055 : HereWit := HD d1056
private theorem h1055_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,F,T,F,T] h1055 = true := checkHereWit_deadDesub_of (st' := h1055_st) rfl d1056_ok
private def t1062 : ShortTree := PF
private theorem t1062_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,F,T,F] t1062 = true := rfl
private def t1063 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2781 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) PF) PF)
private theorem t1063_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,F,T,T] t1063 = true := rfl
private def t1054 : ShortTree := SN (some h1055) t1062 t1063
private theorem t1054_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,F,T] t1054 = true := checkShortTree_node_of h1055_ok t1062_ok t1063_ok
private def t1051 : ShortTree := SN (some h1052) t1053 t1054
private theorem t1051_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,F] t1051 = true := checkShortTree_node_of h1052_ok t1053_ok t1054_ok
private def h1065 : HereWit := (DF 2)
private theorem h1065_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,F,T,T] h1065 = true := rfl
private def h1067 : HereWit := (DF 2)
private theorem h1067_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,F,T,T,F] h1067 = true := rfl
private def h1069_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T])] 7)
private def d1070_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d1070_tl_ok : checkDesubChildren certSigmaS10Tbl h1069_st A0 1 T 1 d1070_tl = true := rfl
private def d1071_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1071_tl_ok : checkDesubChildren certSigmaS10Tbl h1069_st (A0.setS 1 0) 0 F 4 d1071_tl = true := rfl
private def d1072 : DesubTree := (DG 0 0)
private theorem d1072_ok : checkDesubTree certSigmaS10Tbl h1069_st ((A0.setS 1 0).setP 0 3) d1072 = true := rfl
private def d1071_l3 : List DesubTree := d1072 :: d1071_tl
private theorem d1071_l3_ok : checkDesubChildren certSigmaS10Tbl h1069_st (A0.setS 1 0) 0 F 3 d1071_l3 = true := checkDesubChildren_cons_of d1072_ok d1071_tl_ok
private def d1073 : DesubTree := (DG 0 0)
private theorem d1073_ok : checkDesubTree certSigmaS10Tbl h1069_st ((A0.setS 1 0).setP 0 2) d1073 = true := rfl
private def d1071_l2 : List DesubTree := d1073 :: d1071_l3
private theorem d1071_l2_ok : checkDesubChildren certSigmaS10Tbl h1069_st (A0.setS 1 0) 0 F 2 d1071_l2 = true := checkDesubChildren_cons_of d1073_ok d1071_l3_ok
private def d1074 : DesubTree := (DR 0)
private theorem d1074_ok : checkDesubTree certSigmaS10Tbl h1069_st ((A0.setS 1 0).setP 0 1) d1074 = true := rfl
private def d1071_l1 : List DesubTree := d1074 :: d1071_l2
private theorem d1071_l1_ok : checkDesubChildren certSigmaS10Tbl h1069_st (A0.setS 1 0) 0 F 1 d1071_l1 = true := checkDesubChildren_cons_of d1074_ok d1071_l2_ok
private def d1075 : DesubTree := (DR 0)
private theorem d1075_ok : checkDesubTree certSigmaS10Tbl h1069_st ((A0.setS 1 0).setP 0 0) d1075 = true := rfl
private def d1071_l0 : List DesubTree := d1075 :: d1071_l1
private theorem d1071_l0_ok : checkDesubChildren certSigmaS10Tbl h1069_st (A0.setS 1 0) 0 F 0 d1071_l0 = true := checkDesubChildren_cons_of d1075_ok d1071_l1_ok
private def d1071 : DesubTree := BP 0 d1071_l0
private theorem d1071_ok : checkDesubTree certSigmaS10Tbl h1069_st (A0.setS 1 0) d1071 = true := checkDesubTree_branchP_of rfl d1071_l0_ok
private def d1070_l0 : List DesubTree := d1071 :: d1070_tl
private theorem d1070_l0_ok : checkDesubChildren certSigmaS10Tbl h1069_st A0 1 T 0 d1070_l0 = true := checkDesubChildren_cons_of d1071_ok d1070_tl_ok
private def d1070 : DesubTree := BS 1 d1070_l0
private theorem d1070_ok : checkDesubTree certSigmaS10Tbl h1069_st A0 d1070 = true := checkDesubTree_branchS_of rfl d1070_l0_ok
private def h1069 : HereWit := HD d1070
private theorem h1069_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,F,T,T,F,F] h1069 = true := checkHereWit_deadDesub_of (st' := h1069_st) rfl d1070_ok
private def t1076 : ShortTree := PF
private theorem t1076_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,T,F,F,F] t1076 = true := rfl
private def t1077 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t1077_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,T,F,F,T] t1077 = true := rfl
private def t1068 : ShortTree := SN (some h1069) t1076 t1077
private theorem t1068_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,T,F,F] t1068 = true := checkShortTree_node_of h1069_ok t1076_ok t1077_ok
private def t1078 : ShortTree := PF
private theorem t1078_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,T,F,T] t1078 = true := rfl
private def t1066 : ShortTree := SN (some h1067) t1068 t1078
private theorem t1066_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,T,F] t1066 = true := checkShortTree_node_of h1067_ok t1068_ok t1078_ok
private def t1079 : ShortTree := PF
private theorem t1079_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,T,T] t1079 = true := rfl
private def t1064 : ShortTree := SN (some h1065) t1066 t1079
private theorem t1064_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T,T] t1064 = true := checkShortTree_node_of h1065_ok t1066_ok t1079_ok
private def t1049 : ShortTree := SN (some h1050) t1051 t1064
private theorem t1049_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F,T] t1049 = true := checkShortTree_node_of h1050_ok t1051_ok t1064_ok
private def t1046 : ShortTree := SN (some h1047) t1048 t1049
private theorem t1046_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,F] t1046 = true := checkShortTree_node_of h1047_ok t1048_ok t1049_ok
private def h1081_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [2] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T])] 7)
private def d1082_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d1082_tl_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 1 T 1 d1082_tl = true := rfl
private def d1083_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1083_tl_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 1 0) 0 F 4 d1083_tl = true := rfl
private def d1084 : DesubTree := (DG 0 0)
private theorem d1084_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 1 0).setP 0 3) d1084 = true := rfl
private def d1083_l3 : List DesubTree := d1084 :: d1083_tl
private theorem d1083_l3_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 1 0) 0 F 3 d1083_l3 = true := checkDesubChildren_cons_of d1084_ok d1083_tl_ok
private def d1085 : DesubTree := (DG 0 0)
private theorem d1085_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 1 0).setP 0 2) d1085 = true := rfl
private def d1083_l2 : List DesubTree := d1085 :: d1083_l3
private theorem d1083_l2_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 1 0) 0 F 2 d1083_l2 = true := checkDesubChildren_cons_of d1085_ok d1083_l3_ok
private def d1086 : DesubTree := (DR 0)
private theorem d1086_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 1 0).setP 0 1) d1086 = true := rfl
private def d1083_l1 : List DesubTree := d1086 :: d1083_l2
private theorem d1083_l1_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 1 0) 0 F 1 d1083_l1 = true := checkDesubChildren_cons_of d1086_ok d1083_l2_ok
private def d1087 : DesubTree := (DR 0)
private theorem d1087_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 1 0).setP 0 0) d1087 = true := rfl
private def d1083_l0 : List DesubTree := d1087 :: d1083_l1
private theorem d1083_l0_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 1 0) 0 F 0 d1083_l0 = true := checkDesubChildren_cons_of d1087_ok d1083_l1_ok
private def d1083 : DesubTree := BP 0 d1083_l0
private theorem d1083_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 1 0) d1083 = true := checkDesubTree_branchP_of rfl d1083_l0_ok
private def d1082_l0 : List DesubTree := d1083 :: d1082_tl
private theorem d1082_l0_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 1 T 0 d1082_l0 = true := checkDesubChildren_cons_of d1083_ok d1082_tl_ok
private def d1082 : DesubTree := BS 1 d1082_l0
private theorem d1082_ok : checkDesubTree certSigmaS10Tbl h1081_st A0 d1082 = true := checkDesubTree_branchS_of rfl d1082_l0_ok
private def h1081 : HereWit := HD d1082
private theorem h1081_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,T] h1081 = true := checkHereWit_deadDesub_of (st' := h1081_st) rfl d1082_ok
private def t1088 : ShortTree := PF
private theorem t1088_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,F] t1088 = true := rfl
private def h1090 : HereWit := (DF 2)
private theorem h1090_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,T,T] h1090 = true := rfl
private def h1092 : HereWit := (DF 2)
private theorem h1092_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,T,T,F] h1092 = true := rfl
private def h1094 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h1094_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,T,T,F,F] h1094 = true := rfl
private def t1095 : ShortTree := PF
private theorem t1095_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,F,F,F] t1095 = true := rfl
private def h1097 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1097_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,F,T,T,F,F,T] h1097 = true := rfl
private def t1098 : ShortTree := (PL 2 1)
private theorem t1098_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,F,F,T,F] t1098 = true := rfl
private def t1099 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t1099_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,F,F,T,T] t1099 = true := rfl
private def t1096 : ShortTree := SN (some h1097) t1098 t1099
private theorem t1096_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,F,F,T] t1096 = true := checkShortTree_node_of h1097_ok t1098_ok t1099_ok
private def t1093 : ShortTree := SN (some h1094) t1095 t1096
private theorem t1093_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,F,F] t1093 = true := checkShortTree_node_of h1094_ok t1095_ok t1096_ok
private def t1100 : ShortTree := PF
private theorem t1100_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,F,T] t1100 = true := rfl
private def t1091 : ShortTree := SN (some h1092) t1093 t1100
private theorem t1091_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,F] t1091 = true := checkShortTree_node_of h1092_ok t1093_ok t1100_ok
private def t1101 : ShortTree := PF
private theorem t1101_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T,T] t1101 = true := rfl
private def t1089 : ShortTree := SN (some h1090) t1091 t1101
private theorem t1089_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T,T] t1089 = true := checkShortTree_node_of h1090_ok t1091_ok t1101_ok
private def t1080 : ShortTree := SN (some h1081) t1088 t1089
private theorem t1080_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F,T] t1080 = true := checkShortTree_node_of h1081_ok t1088_ok t1089_ok
private def t1044 : ShortTree := SN (some h1045) t1046 t1080
private theorem t1044_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,F] t1044 = true := checkShortTree_node_of h1045_ok t1046_ok t1080_ok
private def h1103 : HereWit := (DF 2)
private theorem h1103_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,T] h1103 = true := rfl
private def h1105 : HereWit := (DF 2)
private theorem h1105_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,T,F] h1105 = true := rfl
private def h1107_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T])] 7)
private def d1108_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d1108_tl_ok : checkDesubChildren certSigmaS10Tbl h1107_st A0 1 T 1 d1108_tl = true := rfl
private def d1109_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 2 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1109_tl_ok : checkDesubChildren certSigmaS10Tbl h1107_st (A0.setS 1 0) 0 F 4 d1109_tl = true := rfl
private def d1110 : DesubTree := (DG 0 0)
private theorem d1110_ok : checkDesubTree certSigmaS10Tbl h1107_st ((A0.setS 1 0).setP 0 3) d1110 = true := rfl
private def d1109_l3 : List DesubTree := d1110 :: d1109_tl
private theorem d1109_l3_ok : checkDesubChildren certSigmaS10Tbl h1107_st (A0.setS 1 0) 0 F 3 d1109_l3 = true := checkDesubChildren_cons_of d1110_ok d1109_tl_ok
private def d1111 : DesubTree := (DG 0 0)
private theorem d1111_ok : checkDesubTree certSigmaS10Tbl h1107_st ((A0.setS 1 0).setP 0 2) d1111 = true := rfl
private def d1109_l2 : List DesubTree := d1111 :: d1109_l3
private theorem d1109_l2_ok : checkDesubChildren certSigmaS10Tbl h1107_st (A0.setS 1 0) 0 F 2 d1109_l2 = true := checkDesubChildren_cons_of d1111_ok d1109_l3_ok
private def d1112 : DesubTree := (DR 0)
private theorem d1112_ok : checkDesubTree certSigmaS10Tbl h1107_st ((A0.setS 1 0).setP 0 1) d1112 = true := rfl
private def d1109_l1 : List DesubTree := d1112 :: d1109_l2
private theorem d1109_l1_ok : checkDesubChildren certSigmaS10Tbl h1107_st (A0.setS 1 0) 0 F 1 d1109_l1 = true := checkDesubChildren_cons_of d1112_ok d1109_l2_ok
private def d1113 : DesubTree := (DR 0)
private theorem d1113_ok : checkDesubTree certSigmaS10Tbl h1107_st ((A0.setS 1 0).setP 0 0) d1113 = true := rfl
private def d1109_l0 : List DesubTree := d1113 :: d1109_l1
private theorem d1109_l0_ok : checkDesubChildren certSigmaS10Tbl h1107_st (A0.setS 1 0) 0 F 0 d1109_l0 = true := checkDesubChildren_cons_of d1113_ok d1109_l1_ok
private def d1109 : DesubTree := BP 0 d1109_l0
private theorem d1109_ok : checkDesubTree certSigmaS10Tbl h1107_st (A0.setS 1 0) d1109 = true := checkDesubTree_branchP_of rfl d1109_l0_ok
private def d1108_l0 : List DesubTree := d1109 :: d1108_tl
private theorem d1108_l0_ok : checkDesubChildren certSigmaS10Tbl h1107_st A0 1 T 0 d1108_l0 = true := checkDesubChildren_cons_of d1109_ok d1108_tl_ok
private def d1108 : DesubTree := BS 1 d1108_l0
private theorem d1108_ok : checkDesubTree certSigmaS10Tbl h1107_st A0 d1108 = true := checkDesubTree_branchS_of rfl d1108_l0_ok
private def h1107 : HereWit := HD d1108
private theorem h1107_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,T,F,F] h1107 = true := checkHereWit_deadDesub_of (st' := h1107_st) rfl d1108_ok
private def t1114 : ShortTree := PF
private theorem t1114_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,F] t1114 = true := rfl
private def h1116 : HereWit := (DF 2)
private theorem h1116_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,T,F,F,T] h1116 = true := rfl
private def h1118 : HereWit := (DF 2)
private theorem h1118_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,T,F,F,T,F] h1118 = true := rfl
private def h1120 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 5 0),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h1120_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,T,F,F,T,F,F] h1120 = true := rfl
private def t1121 : ShortTree := PF
private theorem t1121_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,F,F,F] t1121 = true := rfl
private def h1123 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h1123_ok : checkHereWit certSigmaS10Tbl st_2768 3 [T,F,F,T,T,F,F,T,F,F,T] h1123 = true := rfl
private def t1124 : ShortTree := (SL (HS (SW 2782 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t1124_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t1124 = true := rfl
private def t1125 : ShortTree := (SL (DF 2))
private theorem t1125_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t1125 = true := rfl
private def t1122 : ShortTree := SN (some h1123) t1124 t1125
private theorem t1122_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,F,F,T] t1122 = true := checkShortTree_node_of h1123_ok t1124_ok t1125_ok
private def t1119 : ShortTree := SN (some h1120) t1121 t1122
private theorem t1119_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,F,F] t1119 = true := checkShortTree_node_of h1120_ok t1121_ok t1122_ok
private def t1126 : ShortTree := PF
private theorem t1126_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,F,T] t1126 = true := rfl
private def t1117 : ShortTree := SN (some h1118) t1119 t1126
private theorem t1117_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,F] t1117 = true := checkShortTree_node_of h1118_ok t1119_ok t1126_ok
private def t1127 : ShortTree := PF
private theorem t1127_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T,T] t1127 = true := rfl
private def t1115 : ShortTree := SN (some h1116) t1117 t1127
private theorem t1115_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F,T] t1115 = true := checkShortTree_node_of h1116_ok t1117_ok t1127_ok
private def t1106 : ShortTree := SN (some h1107) t1114 t1115
private theorem t1106_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,F] t1106 = true := checkShortTree_node_of h1107_ok t1114_ok t1115_ok
private def t1128 : ShortTree := PF
private theorem t1128_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F,T] t1128 = true := rfl
private def t1104 : ShortTree := SN (some h1105) t1106 t1128
private theorem t1104_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,F] t1104 = true := checkShortTree_node_of h1105_ok t1106_ok t1128_ok
private def t1129 : ShortTree := PF
private theorem t1129_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T,T] t1129 = true := rfl
private def t1102 : ShortTree := SN (some h1103) t1104 t1129
private theorem t1102_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T,T] t1102 = true := checkShortTree_node_of h1103_ok t1104_ok t1129_ok
private def t1042 : ShortTree := SN (some h1043) t1044 t1102
private theorem t1042_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F,T] t1042 = true := checkShortTree_node_of h1043_ok t1044_ok t1102_ok
private def t1030 : ShortTree := SN (some h1031) t1041 t1042
private theorem t1030_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,F] t1030 = true := checkShortTree_node_of h1031_ok t1041_ok t1042_ok
private def t1130 : ShortTree := (PL 2 1)
private theorem t1130_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F,T] t1130 = true := rfl
private def t1028 : ShortTree := SN (some h1029) t1030 t1130
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,F] t1028 = true := checkShortTree_node_of h1029_ok t1030_ok t1130_ok
private def t1131 : ShortTree := (PL 2 1)
private theorem t1131_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T,T] t1131 = true := rfl
private def t1026 : ShortTree := SN (some h1027) t1028 t1131
private theorem t1026_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [T] t1026 = true := checkShortTree_node_of h1027_ok t1028_ok t1131_ok
private def t840 : ShortTree := SN none t841 t1026
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_2768 3 T [] t840 = true := checkShortTree_node_of rfl t841_ok t1026_ok
private theorem st_2768_ok : ∃ st mv, certSigmaS10Tbl.get 2768 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2768) (mv := MF 3 T (LS (SW 3514 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t840) rfl (checkSigmaMove_freeze_of rfl rfl t840_ok)

private def sl8 : List SigmaMove := [
  (MF 2 T (LS (SW 3515 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2769 sl8 = true := rfl

theorem sigmaS10P31_ok :
    ∀ i, 2727 ≤ i → i < 2770 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2748
  · 
    by_cases h1 : i < 2737
    · 
      by_cases h2 : i < 2732
      · 
        by_cases h3 : i < 2729
        · 
          by_cases h4 : i < 2728
          · exact (by omega : 2727 = i) ▸ st_2727_ok
          · exact (by omega : 2728 = i) ▸ st_2728_ok
        · 
          by_cases h5 : i < 2730
          · exact (by omega : 2729 = i) ▸ st_2729_ok
          · 
            by_cases h6 : i < 2731
            · exact (by omega : 2730 = i) ▸ st_2730_ok
            · exact (by omega : 2731 = i) ▸ st_2731_ok
      · 
        by_cases h7 : i < 2734
        · 
          by_cases h8 : i < 2733
          · exact (by omega : 2732 = i) ▸ st_2732_ok
          · exact (by omega : 2733 = i) ▸ st_2733_ok
        · 
          by_cases h9 : i < 2735
          · exact (by omega : 2734 = i) ▸ st_2734_ok
          · 
            by_cases h10 : i < 2736
            · exact (by omega : 2735 = i) ▸ st_2735_ok
            · exact (by omega : 2736 = i) ▸ st_2736_ok
    · 
      by_cases h11 : i < 2743
      · 
        by_cases h12 : i < 2739
        · 
          by_cases h13 : i < 2738
          · exact (by omega : 2737 = i) ▸ st_2737_ok
          · exact (by omega : 2738 = i) ▸ st_2738_ok
        · 
          by_cases h14 : i < 2740
          · exact (by omega : 2739 = i) ▸ st_2739_ok
          · 
            by_cases h15 : i < 2741
            · exact (by omega : 2740 = i) ▸ st_2740_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2743; omega)
      · 
        by_cases h16 : i < 2745
        · 
          by_cases h17 : i < 2744
          · exact (by omega : 2743 = i) ▸ st_2743_ok
          · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2745; omega)
        · 
          by_cases h18 : i < 2746
          · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2746; omega)
          · 
            by_cases h19 : i < 2747
            · exact (by omega : 2746 = i) ▸ st_2746_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2748; omega)
  · 
    by_cases h20 : i < 2758
    · 
      by_cases h21 : i < 2753
      · 
        by_cases h22 : i < 2750
        · 
          by_cases h23 : i < 2749
          · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2749; omega)
          · exact (by omega : 2749 = i) ▸ st_2749_ok
        · 
          by_cases h24 : i < 2751
          · exact (by omega : 2750 = i) ▸ st_2750_ok
          · 
            by_cases h25 : i < 2752
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2752; omega)
            · exact (by omega : 2752 = i) ▸ st_2752_ok
      · 
        by_cases h26 : i < 2755
        · 
          by_cases h27 : i < 2754
          · exact (by omega : 2753 = i) ▸ st_2753_ok
          · exact (by omega : 2754 = i) ▸ st_2754_ok
        · 
          by_cases h28 : i < 2756
          · exact (by omega : 2755 = i) ▸ st_2755_ok
          · 
            by_cases h29 : i < 2757
            · exact (by omega : 2756 = i) ▸ st_2756_ok
            · exact (by omega : 2757 = i) ▸ st_2757_ok
    · 
      by_cases h30 : i < 2763
      · 
        by_cases h31 : i < 2760
        · 
          by_cases h32 : i < 2759
          · exact (by omega : 2758 = i) ▸ st_2758_ok
          · exact (by omega : 2759 = i) ▸ st_2759_ok
        · 
          by_cases h33 : i < 2761
          · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2761; omega)
          · 
            by_cases h34 : i < 2762
            · exact (by omega : 2761 = i) ▸ st_2761_ok
            · exact (by omega : 2762 = i) ▸ st_2762_ok
      · 
        by_cases h35 : i < 2766
        · 
          by_cases h36 : i < 2764
          · exact (by omega : 2763 = i) ▸ st_2763_ok
          · 
            by_cases h37 : i < 2765
            · exact (by omega : 2764 = i) ▸ st_2764_ok
            · exact (by omega : 2765 = i) ▸ st_2765_ok
        · 
          by_cases h38 : i < 2768
          · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2768; omega)
          · 
            by_cases h39 : i < 2769
            · exact (by omega : 2768 = i) ▸ st_2768_ok
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2770; omega)

end SigmaS10P31

end XYXAvoid
