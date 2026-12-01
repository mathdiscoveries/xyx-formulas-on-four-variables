/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanNarHelpers
public import XYXAvoid.MaxLeanNarTbl

import Mathlib.Tactic

/-!
# Shared Narayana Library Verification Part 17 (states 8500..8999)
-/

@[expose] public section

namespace XYXAvoid

section NarP17

private abbrev A0 : HalfAsg := {}
private abbrev NF := NFrag.mk
private abbrev SW := SubWit.mk
private abbrev DL := NarDesubTree.deadLcov
private abbrev DR := NarDesubTree.deadRcov
private abbrev DG := NarDesubTree.deadGap
private abbrev BS := NarDesubTree.branchS
private abbrev BP := NarDesubTree.branchP
private abbrev DN := NarDesubTree.done
private abbrev DF := NarBranch.deadFrag
private abbrev SB := NarBranch.sub
private abbrev TR := NarBranch.tree
private abbrev FR := NarTree.freeze
private abbrev D := NarTree.desub

private def sl0 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 288 0 1 0 0 [0,2,4])) (DG 6 0))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1118 2 1 0 0 [5,8,7,3,4])) (DG 8 0))) (DG 4 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DG 4 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 5) (SB (SW 1860 0 1 0 0 [0,5,1,2,3,6,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 211 2 0 0 0 [5,6])) (DR 5))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1117 0 2 0 0 [0,1,5,6,8])) (DR 5))) (DG 3 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DR 3)) (BP 2 (DN (SW 50 1 0 0 0 [0,1])) (DR 3))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (SB (SW 176 1 0 0 0 [6,4,3])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8526 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 8500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 288 0 1 0 0 [0,1,5])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4455 1 2 0 0 [3,5,6,4,8,0,1])) (DG 8 0))) (DG 5 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (SB (SW 1862 1 2 0 0 [0,0,3,5,1,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl1_ok : checkNarSlice certNarTbl 8503 sl1 = true := rfl

private def st_8504 : NState := [(NF [0] [] [0] [] 5 4),(NF [0,1,0] [[2,0],[0]] [] [] 1 7),(NF [1] [] [0] [] 5 7),(NF [1,0,1] [[0],[2,0]] [] [] 7 7),(NF [1,1] [[2,0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2] [] [0] [] 5 7),(NF [2,0,2] [[0],[2,0]] [] [] 1 7),(NF [2,1,2] [[0],[0]] [] [] 1 7)]
private def t2 : NarTree := (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 1 2 0 0 [2,4,5,8])) (DG 5 1)) (BP 2 (DN (SW 661 1 0 0 0 [2,4,3,1])) (DG 5 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,8])) (DG 7 0)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,3,4])) (DG 7 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 1 2 0 0 [2,4,5,8])) (DG 5 1)) (BP 2 (DN (SW 5467 1 0 2 0 [2,4,3,5,1,6,8,7])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,8])) (DN (SW 764 1 2 0 0 [2,4,5,8]))) (BP 2 (DN (SW 8635 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 3254 0 1 2 0 [0,1,4,5,6,7])))) (DG 4 0))) (DR 0)))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 641 1 2 0 0 [0,3,4,6])) (DG 4 1)) (BP 2 (DN (SW 1422 1 2 0 0 [0,3,4,5,7,6])) (DG 4 1))) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [3,7])) (DN (SW 746 1 2 0 0 [0,2,4,6]))) (BP 2 (DN (SW 1098 1 2 0 0 [0,2,3,4,6])) (DG 6 0))) (DG 2 0))))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 132 1 0 0 0 [0,0,3])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0))
private theorem t2_ok : checkNarTree certNarTbl st_8504 6 t2 = true := rfl
private def t1 : NarTree := FR 2 t2 (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 50 1 0 0 0 [7,4])) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 175 1 0 0 0 [5,0,3])) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))) (DF 5) (SB (SW 1549 1 0 0 0 [7,5,4,3,6,1])) (DF 5)
private theorem t1_ok : checkNarTree certNarTbl st_8504 2 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 1 t1 (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 1492 2 0 0 0 [3,4,6,5,2,1])) (DR 3))) (DR 0)))) (DF 0) (TR (D (BS 2 (DL 0) (BP 2 (DN (SW 49 2 0 0 0 [0,2])) (DR 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 0 (D (BS 0 (DL 2) (BP 0 (DN (SW 203 0 0 0 0 [3,0,2,1])) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 3))) (DF 1) (DF 4) (DF 1)
private theorem t0_ok : checkNarTree certNarTbl st_8504 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_8504_ok : ∃ st tr, certNarTbl.get 8504 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8504) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def st_8505 : NState := [(NF [0] [] [0] [] 5 5),(NF [0,0] [[2,0]] [] [] 7 7),(NF [0,1,0] [[0],[0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 7 7),(NF [1] [] [0] [] 5 5),(NF [1,0,1] [[0],[0]] [] [] 1 7),(NF [1,2,1] [[0],[0]] [] [] 1 7),(NF [2] [] [0] [] 5 7),(NF [2,0,2] [[0],[0]] [] [] 1 7)]
private def t5 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DN (SW 662 0 1 0 0 [0,1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 662 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 5468 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,8])) (DN (SW 764 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8632 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8636 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8637 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5934 0 1 2 0 [0,1,2,3,4,5,6,8])))))) (DG 1 0)))) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 50 0 0 0 0 [7,1])) (DG 6 0))) (DG 1 0))))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 641 0 1 0 0 [7,1,2,6])) (DG 2 1)) (BP 1 (DN (SW 1422 0 1 0 0 [0,1,2,4,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [1,5])) (DN (SW 746 0 1 0 0 [7,3,2,6]))) (BP 1 (DN (SW 1098 0 1 0 0 [7,3,1,2,6])) (DG 6 0))) (DG 1 0))))) (DF 3))
private theorem t5_ok : checkNarTree certNarTbl st_8505 3 t5 = true := rfl
private def t4 : NarTree := FR 0 t5 (DF 0) (SB (SW 1861 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1091 1 2 0 0 [0,3,4,1,6])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,3])) (DR 0))))) (DF 1))) (DF 0) (DF 1) (DF 0)
private theorem t4_ok : checkNarTree certNarTbl st_8505 2 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private def t3 : NarTree := FR 1 t4 (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 1862 0 2 0 0 [4,4,2,3,5,5,7])) (DF 2) (SB (SW 1547 0 2 0 0 [4,2,1,3,5,7])) (DF 2)
private theorem t3_ok : checkNarTree certNarTbl st_8505 0 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private theorem st_8505_ok : ∃ st tr, certNarTbl.get 8505 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8505) (tr := t3) rfl (checkNarRoot_of rfl t3_ok)

private def sl2 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 5926 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4456 0 2 1 0 [0,1,3,2,8,4,6])) (DG 8 0))))) (DG 1 0)))) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 50 0 0 0 0 [7,1])) (DG 6 0))) (DG 1 0))))) (DF 3) (DF 8) (DF 3)) (DF 0) (SB (SW 176 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 2 0 0 0 [1,6])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 1862 0 2 0 0 [4,4,2,3,5,5,6])) (DF 2) (SB (SW 1547 0 2 0 0 [4,2,1,3,5,6])) (DF 2))
]
private theorem sl2_ok : checkNarSlice certNarTbl 8506 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 7 0)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 8 0)) (BP 2 (DN (SW 5927 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 5931 0 2 1 0 [0,1,3,2,8,7,4,5])) (DG 8 0))))) (DG 1 0)))) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 50 0 0 0 0 [4,1])) (DG 6 0))) (DG 1 0))))) (DF 2) (SB (SW 1866 0 2 0 0 [4,2,1,3,5,6,7])) (DF 2)) (DF 0) (SB (SW 176 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 2 0 0 0 [1,6])) (DR 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 2 (DL 0) (BP 2 (DN (SW 49 2 0 0 0 [0,2])) (DR 0))))) (DF 0))) (DF 0) (DF 1) (DF 0)) (DF 3) (SB (SW 176 0 0 0 0 [6,3,1])) (DF 3) (DF 3) (SB (SW 1862 0 1 0 0 [6,6,3,2,7,7,5])) (DF 3) (DF 8) (DF 3))
]
private theorem sl3_ok : checkNarSlice certNarTbl 8507 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,8])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1213 0 1 0 0 [0,3,1,2,6,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 0 0 0 0 [1,3])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 855 0 2 0 0 [0,2,1,4,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 50 2 0 0 0 [4,6])) (DR 4))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3))) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 1842 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (SB (SW 1842 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 1) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 8508 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 3255 0 1 2 0 [0,1,2,3,5,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 50 0 0 0 0 [7,1])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 8) (DF 3)) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 1862 0 2 0 0 [4,4,2,3,5,5,6])) (DF 2) (DF 5) (DF 2))
]
private theorem sl5_ok : checkNarSlice certNarTbl 8509 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 8633 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4460 0 2 1 0 [0,1,3,2,8,4,6])))))) (DG 1 0)))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 50 0 0 0 0 [7,1])) (DG 6 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,7])) (DF 2)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 5928 0 1 2 0 [0,1,2,3,4,5,6,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4460 0 2 1 0 [0,1,3,2,7,4,6])))))) (DG 1 0)))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 50 0 0 0 0 [7,1])) (DG 6 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,6])) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 8510 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DG 8 0))) (BS 2 (DG 8 1) (BP 2 (DG 3 1) (DG 8 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 8634 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 8 1) (BP 2 (DG 3 1) (DN (SW 5933 0 2 1 0 [0,1,3,2,6,7,8,4])))))) (DG 1 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,6])) (DF 2)) (SB (SW 1862 0 1 0 0 [6,6,3,2,7,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 5929 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DN (SW 4461 0 2 1 0 [0,1,3,2,8,7,4])))))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,5])) (DF 2)) (SB (SW 1862 0 1 0 0 [6,6,3,2,7,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 8512 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 1118 0 1 0 0 [0,1,2,4,5])))) (DG 5 0))) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 0 0 0 0 [1,3])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 852 0 2 0 0 [0,2,1,3,4])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 1843 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 4455 0 1 2 0 [0,1,2,3,5,7,8])))) (DG 5 0))) (DG 1 0)))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 50 0 0 0 0 [7,1])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 8514 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 3256 0 1 2 0 [0,1,2,3,5,8])))) (DG 5 0))) (DG 1 0)))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 50 0 0 0 0 [7,1])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 8516 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 3 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 3 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 763 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 5930 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1866 0 1 0 0 [7,3,1,2,4,6,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 132 0 0 0 0 [0,7,1])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 50 0 0 0 0 [4,1])) (DG 3 1))) (DG 1 0)))) (DF 3) (SB (SW 175 0 0 0 0 [4,5,1])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 8) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0)))) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,3])) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 8517 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8638 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 425 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 5932 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))))) (DG 1 0)))) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 50 0 0 0 0 [4,1])) (DG 3 1))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1125 0 1 0 0 [7,3,1,2,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 425 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4459 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1))))) (DG 1 0)))) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 50 0 0 0 0 [4,1])) (DG 3 1))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1125 0 1 0 0 [7,3,1,2,4])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 8518 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 661 1 2 0 0 [4,5,6,8])) (DG 3 1)) (BP 2 (DN (SW 2521 0 1 2 0 [0,1,2,7,8])) (DG 3 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 763 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1865 0 1 0 0 [7,3,1,2,8,6,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 132 0 0 0 0 [0,7,1])) (DG 2 1)) (DL 8)) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 66 0 0 0 0 [1,2])) (DG 3 1))) (DG 1 0)))) (DF 3) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DN (SW 66 0 0 0 0 [1,2])) (DG 1 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 175 1 0 0 0 [0,4,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 1) (DF 1) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 8521 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2020 1 0 2 0 [5,6,3]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 466 0 2 0 0 [1,3,7]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (SB (SW 71 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (SB (SW 49 0 0 0 0 [7,1])) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 1 0 2 0 [5,6,3])) (DG 6 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 466 0 2 0 0 [1,3,7])) (DN (SW 469 0 2 0 0 [1,3,8]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (SB (SW 49 0 0 0 0 [7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 8522 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8428 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4417 0 1 2 0 [0,1,2,3,4,5,7])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4417 0 2 1 0 [0,1,3,2,7,8,4])) (DN (SW 3223 0 1 2 0 [0,1,2,3,4,7])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 160 0 0 0 0 [7,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 188 0 0 0 0 [0,7,3,1])) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8429 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3221 0 2 1 0 [0,1,3,2,7,4])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 337 0 2 0 0 [4,2,3])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 8524 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 178 0 0 0 0 [0,7,3])) (DG 2 1))) (DG 3 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 178 0 0 0 0 [0,4,2])) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DG 8 0)) (BP 2 (DG 5 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1402 1 2 0 0 [2,0,3,4,1,7])) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DG 7 0)) (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])))))))) (DF 0)) (DF 8) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 6) (DF 2)) (DF 4) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl15_ok : checkNarSlice certNarTbl 8526 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 2 0 0 0 [1,1,7])) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])) (DN (SW 1526 1 2 0 0 [0,3,4,1,6,7])))))))) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 4) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl16_ok : checkNarSlice certNarTbl 8528 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8401 1 2 0 0 [3,5,4,6,8,7,0,1,2]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [0,6,2,1,3,7,4,5]))) (SB (SW 1705 2 0 0 0 [4,5,7,6,3,2,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1405 2 1 0 0 [5,1,6,7,0,4])) (DF 0) (SB (SW 1743 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 8529 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5826 1 2 0 0 [3,5,4,7,8,6,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0))))))) (SB (SW 1707 2 0 0 0 [4,6,7,5,3,2,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1403 1 2 0 0 [2,0,4,1,5,7])) (DF 0) (SB (SW 1743 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 899 2 1 0 0 [1,7,2,0,3])) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7]))) (DL 1)))))) (DF 0)) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl18_ok : checkNarSlice certNarTbl 8530 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 5826 2 1 0 0 [6,8,7,5,4,3,2,1]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [0,6,2,1,7,7,3,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1405 2 1 0 0 [5,1,6,7,0,4])) (DF 0) (SB (SW 1743 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1))
]
private theorem sl19_ok : checkNarSlice certNarTbl 8532 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 8401 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8401 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 8407 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))))))))) (SB (SW 1591 0 2 0 0 [0,3,1,2,4,6,7])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,6,7,0,4])) (DF 0) (SB (SW 1744 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 8533 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5826 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 8402 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 8408 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))))))))) (SB (SW 1591 0 2 0 0 [0,3,1,2,4,5,6])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (SB (SW 1744 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 8534 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1185 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])) (DN (SW 1526 1 2 0 0 [0,3,4,1,6,7]))) (DL 1)))))) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (DL 6) (BP 1 (DG 1 1) (DN (SW 207 1 0 0 0 [3,6,4,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (TR (D (BS 1 (DL 4) (BP 1 (DR 0) (DN (SW 207 1 0 0 0 [0,4,2,3])))))) (DF 0)))) (DF 4) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl22_ok : checkNarSlice certNarTbl 8535 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,3])) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])) (DN (SW 1526 1 2 0 0 [0,3,4,1,6,7])))) (BS 2 (DG 4 0) (BP 2 (DN (SW 1526 2 1 0 0 [1,7,6,0,4,3])) (DN (SW 1530 1 2 0 0 [0,3,4,1,6,7])))))))) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl23_ok : checkNarSlice certNarTbl 8536 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 4779 0 2 1 0 [0,2,1,6,7,8,4,5]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8401 2 0 1 0 [6,7,8,0,2,1,3,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8401 2 1 0 0 [6,8,7,3,5,4,0,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8407 2 0 1 0 [6,7,8,0,2,1,3,5,4]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1780 2 0 0 0 [5,4,6,0,3,2,1])) (DF 1) (SB (SW 1729 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1780 2 1 0 0 [5,1,7,0,0,4,3])) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 8537 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,3])) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1526 2 1 0 0 [1,7,6,0,4,3]))) (DL 1)))))) (DF 0)) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl25_ok : checkNarSlice certNarTbl 8538 sl25 = true := rfl

private def st_8539 : NState := [(NF [0] [] [0] [] 6 1),(NF [0,1,0] [[0],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0] [0] 6 2),(NF [1,1] [[0,1,0]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,1,2] [[0],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t8 : NarTree := (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,3])) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])) (DN (SW 1526 1 2 0 0 [0,3,4,1,6,7]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1526 2 1 0 0 [1,7,6,0,4,3])) (DN (SW 1530 1 2 0 0 [0,3,4,1,6,7]))) (DL 1)))))) (DF 0))
private theorem t8_ok : checkNarTree certNarTbl st_8539 6 t8 = true := rfl
private def t7 : NarTree := FR 2 t8 (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 207 1 0 0 0 [3,6,4,5])) (DN (SW 53 1 0 0 0 [3,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (TR (D (BS 1 (DL 4) (BP 1 (DN (SW 207 1 0 0 0 [0,4,2,3])) (DN (SW 53 1 0 0 0 [0,3])))))) (DF 0)))
private theorem t7_ok : checkNarTree certNarTbl st_8539 2 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private def t6 : NarTree := FR 1 t7 (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)
private theorem t6_ok : checkNarTree certNarTbl st_8539 0 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private theorem st_8539_ok : ∃ st tr, certNarTbl.get 8539 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8539) (tr := t6) rfl (checkNarRoot_of rfl t6_ok)

private def sl26 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 2089 2 0 1 0 [6,7,1]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2020 0 1 2 0 [1,2,5]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2020 1 0 2 0 [4,5,2]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3363 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 980 2 0 0 0 [4,5,0,3,2])) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 980 2 1 0 0 [1,6,0,0,4])) (DF 0) (DF 2) (DF 0)) (SB (SW 1149 0 1 0 0 [0,6,2,1,7,5])) (DF 2) (DF 2) (SB (SW 1090 0 1 0 0 [6,2,1,7,4])) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8401 1 2 0 0 [3,5,4,6,8,7,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [0,6,2,1,7,4,5]))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1729 0 2 0 0 [0,3,1,2,4,6,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,4,1,7])) (DF 0) (SB (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 8540 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3563 1 2 0 0 [3,5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5826 1 2 0 0 [3,5,4,7,8,6,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1729 0 2 0 0 [0,3,1,2,4,5,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,4,1,6])) (DF 0) (SB (SW 1571 1 2 0 0 [0,3,4,1,6,5])) (DF 0)) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8))
]
private theorem sl27_ok : checkNarSlice certNarTbl 8542 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 8401 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8401 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 8407 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,6,7,0,4])) (DF 0) (SB (SW 1570 1 2 0 0 [0,3,4,1,7,6])) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 8543 sl28 = true := rfl

private def st_8544 : NState := [(NF [0] [] [0] [] 6 1),(NF [0,1,0] [[0,1],[0]] [] [] 7 5),(NF [0,2,0] [[0,1],[0]] [] [] 7 5),(NF [1] [] [0,1] [] 6 1),(NF [1,0,1] [[0],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,0,2] [[0],[0,1]] [] [] 6 5),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 5)]
private def t11 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 6608 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8401 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6506 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8401 2 1 0 0 [6,8,7,3,5,4,0,2,1])) (DN (SW 6615 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8407 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1594 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0)))))))
private theorem t11_ok : checkNarTree certNarTbl st_8544 3 t11 = true := rfl
private def t10 : NarTree := FR 1 t11 (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 53 2 0 0 0 [5,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))
private theorem t10_ok : checkNarTree certNarTbl st_8544 1 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private def t9 : NarTree := FR 0 t10 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,4,1,7])) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t9_ok : checkNarTree certNarTbl st_8544 0 t9 = true := checkNarTree_freeze_fast_of rfl t10_ok rfl
private theorem st_8544_ok : ∃ st tr, certNarTbl.get 8544 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8544) (tr := t9) rfl (checkNarRoot_of rfl t9_ok)

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8)) (SB (SW 1630 0 2 0 0 [4,0,2,1,3,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (BP 2 (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (SB (SW 1184 0 2 0 0 [4,0,1,3,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4407 0 1 2 0 [0,1,2,3,5,7,8])) (DN (SW 4408 0 1 2 0 [0,1,2,3,5,7,8]))) (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 6) (DF 6) (DF 6) (DF 3) (SB (SW 1402 0 1 0 0 [0,6,1,2,7,5])) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])))))))) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 8545 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))))) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8)) (SB (SW 1631 0 2 0 0 [4,0,2,1,3,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))))) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5]))))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))))))))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 8548 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,7,1,3]))))))))) (SB (SW 1185 0 2 0 0 [4,0,1,3,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])))))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,6,1,3]))))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))))))) (SB (SW 1634 0 1 0 0 [6,0,1,2,7,3,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 8551 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 8 0)) (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 8) (DF 5) (DF 8) (DF 6)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))))))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 8554 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5]))))))))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (BP 2 (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4408 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8]))))))))) (DF 4) (DF 4) (DF 4) (DF 2) (SB (SW 160 2 0 0 0 [5,5,7])) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7])))))))) (DF 4)) (DF 6) (DF 8) (DF 6) (DF 3) (DF 8) (DF 3) (DF 8) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 8558 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4408 0 2 1 0 [0,1,3,2,8,5,6]))) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 2) (SB (SW 899 2 0 0 0 [5,7,0,4,1])) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)))))) (DF 4)) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))))) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,7,4,5]))))))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 8560 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1106 0 1 0 0 [0,1,3,4,7]))))))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 6) (DF 2) (DF 6) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 8562 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4408 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 53 1 0 0 0 [4,6]))))))))) (DF 4) (DF 4) (DF 4) (DF 2) (SB (SW 1185 0 2 0 0 [4,0,1,3,5,7])) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (DN (SW 207 0 0 0 0 [0,5,1,3])))))))) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 8563 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 5825 0 2 1 0 [0,1,3,2,6,7,8,5]))) (DG 3 0))))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,7,4,5])))))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 207 0 0 0 0 [0,6,1,3])) (DN (SW 207 0 0 0 0 [0,6,1,3]))))))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))))))) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 53 1 0 0 0 [3,6]))))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3))
]
private theorem sl37_ok : checkNarSlice certNarTbl 8564 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 8 1) (BP 2 (DR 6) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))))))) (SB (SW 1184 0 1 0 0 [6,0,1,2,7,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 1)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 1))))))) (DF 7) (DF 6) (DF 8) (DF 6) (DF 7) (DF 6) (DF 6) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 8) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 4) (DF 2) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 8566 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5]))) (DG 5 0))))))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 4) (DF 2) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DN (SW 53 1 0 0 0 [3,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 4) (DF 2) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0))))) (DF 8) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 8) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 8)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 8569 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,7,1,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (DN (SW 207 0 0 0 0 [0,5,1,3]))))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5]))) (DG 2 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,6,1,3]))) (DG 2 0))))))) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 8573 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (SB (SW 1215 0 1 0 0 [6,1,2,3,7,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 8) (DF 7) (DF 7) (DF 8) (DF 7) (DF 8) (DF 7) (DF 8)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 8)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 8) (DF 5) (DF 8) (DF 6)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 8575 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1106 0 1 0 0 [0,1,3,4,7]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 8579 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (DN (SW 207 0 0 0 0 [0,5,1,3])))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 8582 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))) (DG 2 0))))) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 53 1 0 0 0 [3,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 8 1) (BP 2 (DR 6) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DG 6 0)) (BP 2 (DR 4) (DN (SW 207 0 0 0 0 [0,3,1,2]))))))))) (SB (SW 1185 0 1 0 0 [6,0,1,2,7,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 8583 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)))))) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 53 2 0 0 0 [4,6]))) (DL 4))))) (DF 4) (DF 4) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (DN (SW 207 0 0 0 0 [0,3,1,2])))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DG 4 0) (DG 5 0)) (BP 2 (DG 4 0) (DN (SW 207 0 0 0 0 [0,3,1,2]))))))))) (DF 8) (DF 7) (DF 7) (DF 7) (DF 7) (DF 8) (DF 7) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 8585 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DG 4 0) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4))))))) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 8)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2]))))))))) (DF 7) (DF 8) (DF 7) (DF 6) (DF 8) (DF 6) (DF 8) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 8587 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4))))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2])) (DN (SW 1106 0 2 0 0 [0,1,2,4,3]))))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 8) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 8589 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2])) (DN (SW 1106 0 2 0 0 [0,1,2,4,3]))) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2]))) (DL 3))))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 8591 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1663 1 2 0 0 [0,2,3,1,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 8) (DF 2) (DF 8) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5]))) (SB (SW 1207 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1207 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 8593 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))))))) (SB (SW 1207 0 2 0 0 [3,1,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1207 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,7,8]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,7,7,3,5]))) (SB (SW 1207 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1215 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8))
]
private theorem sl50_ok : checkNarSlice certNarTbl 8595 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 8402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))))))))) (SB (SW 1208 0 2 0 0 [3,1,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1208 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,7,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5]))))))))) (SB (SW 1208 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl51_ok : checkNarSlice certNarTbl 8598 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (DL 6) (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1216 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8385 1 0 2 0 [3,5,4,6,0,1,2,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8405 0 2 1 0 [0,2,1,8,7,3,4,6,5])) (DN (SW 8406 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 6) (DF 8) (DF 6) (DF 2) (DF 8) (DF 2) (DF 8) (DF 6)) (SB (SW 1424 1 2 0 0 [0,2,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 3))
]
private theorem sl52_ok : checkNarSlice certNarTbl 8600 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8]))))))))) (SB (SW 1424 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 2) (DF 8) (DF 2) (DF 8) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 4) (DF 1) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8405 0 2 1 0 [0,2,1,8,7,3,4,6,5]))) (DG 2 0))))))) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)) (SB (SW 1321 2 1 0 0 [1,7,0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 3))
]
private theorem sl53_ok : checkNarSlice certNarTbl 8602 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4]))) (DG 2 0))))))) (SB (SW 1290 2 1 0 0 [5,1,7,6,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 4) (DF 1) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [7,7,5,3,0,6,1,2]))) (SB (SW 1705 2 1 0 0 [1,5,6,7,0,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8385 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0))))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (SB (SW 1290 2 1 0 0 [4,1,7,6,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8))
]
private theorem sl54_ok : checkNarSlice certNarTbl 8604 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8385 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8405 0 2 1 0 [0,2,1,8,7,3,4,6,5])) (DN (SW 8406 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 207 1 0 0 0 [3,7,5,6])) (DN (SW 53 1 0 0 0 [3,6]))))))))) (SB (SW 1425 1 2 0 0 [0,2,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (DL 6) (BP 1 (DN (SW 207 1 0 0 0 [3,6,4,5])) (DN (SW 53 1 0 0 0 [3,5]))))))))) (SB (SW 1425 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 4) (DF 1) (DF 4) (DF 3))
]
private theorem sl55_ok : checkNarSlice certNarTbl 8607 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DN (SW 8408 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [7,7,5,3,0,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5]))))))))) (SB (SW 1591 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8385 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8406 0 2 1 0 [0,2,1,5,6,8,7,4,3]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (DL 6) (BP 1 (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4])) (DN (SW 179 1 0 0 0 [6,3,4]))))))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (SB (SW 1430 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 8609 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 8) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8)) (SB (SW 1292 1 2 0 0 [2,0,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4093 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [0,6,2,1,7,4,5]))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1743 0 2 0 0 [0,3,1,2,4,6,7]))) (SB (SW 1319 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4093 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1743 0 2 0 0 [0,3,1,2,4,5,6]))) (SB (SW 1319 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8))
]
private theorem sl57_ok : checkNarSlice certNarTbl 8611 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8385 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 207 1 0 0 0 [3,7,5,6]))) (DG 1 0))))))) (SB (SW 1291 1 2 0 0 [2,0,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 8401 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,6,7]))) (SB (SW 1318 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 8614 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 8402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,5,6]))) (SB (SW 1318 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [0,6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5]))) (DG 1 0))))))) (SB (SW 1318 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4))
]
private theorem sl59_ok : checkNarSlice certNarTbl 8616 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)) (SB (SW 1320 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 8618 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 8401 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8401 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 8407 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1744 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 53 2 0 0 0 [5,7]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (SB (SW 1440 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 8619 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 8402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8403 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8408 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1520 0 2 0 0 [0,3,1,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 1 0))))) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)))) (SB (SW 1440 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 8620 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8385 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8405 0 2 1 0 [0,2,1,8,7,3,4,6,5])) (DN (SW 8406 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 207 1 0 0 0 [3,7,5,6])) (DN (SW 53 1 0 0 0 [3,6]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1520 0 2 0 0 [0,3,1,4,6,5])) (DN (SW 179 2 0 0 0 [4,6,5]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (SB (SW 1691 1 2 0 0 [0,2,3,4,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4411 1 2 0 0 [3,4,5,6,8,7,2])) (DG 7 0)) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 410 2 0 0 0 [6,7,0]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 8621 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3218 1 2 0 0 [4,6,5,8,7,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [4,5,1])) (DN (SW 404 1 0 0 0 [4,5,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [8,7,1])) (DN (SW 407 0 1 0 0 [0,2,4]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2896 0 2 1 0 [0,3,7,8,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [4,5,1])) (DN (SW 404 1 0 0 0 [4,5,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 280 0 2 0 0 [0,3,7])) (DN (SW 407 0 1 0 0 [0,2,4]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 8623 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3218 1 2 0 0 [3,5,4,8,7,2])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [3,4,1])) (DN (SW 404 1 0 0 0 [3,4,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 407 0 1 0 0 [0,2,3]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4411 1 2 0 0 [3,4,5,6,8,7,2])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 410 2 0 0 0 [6,7,0]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 407 0 1 0 0 [0,2,3]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 8625 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3217 1 2 0 0 [3,5,4,6,7,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 1 2 0 0 [5,4,8,7,1,2])) (DN (SW 407 0 2 0 0 [0,2,6]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 30 2 0 0 0 [1,5])) (DF 0) (DF 0) (SB (SW 30 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3218 1 2 0 0 [3,5,4,8,6,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 1 2 0 0 [5,4,7,6,1,2])) (DN (SW 408 0 2 0 0 [0,2,8]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 46 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3218 2 1 0 0 [6,8,7,4,3,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 1 2 0 0 [5,3,8,7,1,2])) (DN (SW 407 0 2 0 0 [0,2,6]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 2 0 0 0 [1,5])) (DF 0) (DF 0) (SB (SW 30 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl66_ok : checkNarSlice certNarTbl 8627 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3217 2 1 0 0 [6,8,7,3,4,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 1 2 0 0 [3,5,4,8,7,1,2])) (DN (SW 407 0 2 0 0 [0,2,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 407 0 1 0 0 [0,1,3])) (DN (SW 407 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 30 2 0 0 0 [1,5])) (DF 0) (DF 0) (SB (SW 30 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3218 1 2 0 0 [3,5,4,8,6,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 1 2 0 0 [3,5,4,7,6,1,2])) (DN (SW 408 0 2 0 0 [0,2,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 407 0 1 0 0 [0,1,3])) (DN (SW 407 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl67_ok : checkNarSlice certNarTbl 8630 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8428 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4417 0 1 2 0 [0,1,2,3,4,5,7])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4417 0 2 1 0 [0,1,3,2,7,8,4])) (DN (SW 3223 0 1 2 0 [0,1,2,3,4,7]))))))))) (DF 3) (SB (SW 1098 0 1 0 0 [7,3,1,2,6])) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3)) (DF 2) (SB (SW 1508 0 2 0 0 [4,2,1,3,5,7])) (DF 2) (DF 2) (SB (SW 1862 0 2 0 0 [4,4,2,3,5,5,7])) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4417 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,7])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 178 0 0 0 0 [0,7,3])) (DN (SW 178 0 0 0 0 [0,7,3])))))))) (DF 3)) (DF 2) (SB (SW 1099 0 2 0 0 [4,2,1,3,7])) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 8632 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4417 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1)))))))) (DF 2) (SB (SW 1099 0 2 0 0 [4,2,1,3,6])) (DF 2) (DF 2) (DF 8) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 6) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 178 0 0 0 0 [0,6,3])) (DN (SW 178 0 0 0 0 [0,6,3]))))))) (DF 2) (SB (SW 171 0 0 0 0 [5,4,1])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2))) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8429 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3221 0 2 1 0 [0,1,3,2,7,4]))))))))) (TR (D (BS 0 (DL 7) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1101 0 2 0 0 [4,2,1,3,5])) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 8634 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4416 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4420 0 2 1 0 [0,1,3,2,7,4,5])) (DG 3 1)))))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1509 0 2 0 0 [4,2,1,3,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4416 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3222 0 2 1 0 [0,1,3,2,6,8])) (DG 3 1)))))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 6)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,7])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 178 0 0 0 0 [0,7,3])) (DG 2 1))))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 178 0 0 0 0 [0,4,2])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 8636 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1319 1 2 0 0 [0,3,4,1,6,7])) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1119 0 1 0 0 [0,6,7,4,5]))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1119 0 2 0 0 [0,3,4,7,6]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 5839 0 2 1 0 [0,2,1,6,8,7,4,5]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5839 0 2 1 0 [0,2,1,6,8,7,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4410 1 2 0 0 [3,5,6,4,8,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl71_ok : checkNarSlice certNarTbl 8639 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3380 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5827 1 2 0 0 [3,5,4,7,8,6,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1559 0 2 0 0 [3,1,2,4,5,6]))) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5827 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1560 0 2 0 0 [3,1,2,4,5,6]))) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 5827 2 1 0 0 [6,8,7,5,4,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1559 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,6,7,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl72_ok : checkNarSlice certNarTbl 8643 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4127 0 2 1 0 [0,2,1,5,6,8,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4410 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1320 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4410 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3565 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5827 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (SB (SW 1560 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl73_ok : checkNarSlice certNarTbl 8646 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 2 0 0 [0,1,3,6,7]))) (DG 3 0)) (DG 4 0))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1780 2 0 0 0 [4,5,6,0,0,3,1])) (DF 2)) (DF 6) (DF 3) (DF 8) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [0,0,6,3]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1091 0 1 0 0 [0,1,2,3,4]))) (DG 5 0)) (DR 3))) (DR 0)))) (DF 6) (DF 5) (DF 8) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 49 1 0 0 0 [3,5])) (DR 3))) (DR 0)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 49 0 0 0 0 [0,2]))) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5]))) (DG 3 0)) (DR 1)))) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 8649 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,8])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4413 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,8])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1545 1 2 0 0 [0,3,2,4,1,6])) (DN (SW 179 2 0 0 0 [1,6,5])))) (BS 2 (DL 1) (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DN (SW 179 1 0 0 0 [0,3,2])))))))) (DF 0)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8218 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5739 0 2 1 0 [0,1,3,2,6,7,8,5])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 54 2 0 0 0 [4,5])))) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 54 2 0 0 0 [4,5])))))))) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1780 1 0 0 0 [7,4,5,0,0,2,1]))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,4,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 8651 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [0,0,7,3]))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,4,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (SB (SW 1780 1 0 0 0 [7,4,5,0,0,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,4,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [0,0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,4,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 8654 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 8 0)))) (DG 2 0)) (DR 0)))) (DF 7) (DF 8) (DF 7) (DF 6) (DF 8) (DF 6) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,6]))) (DG 2 0)) (DR 0))))) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DG 8 0)) (BP 2 (DG 6 1) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))) (DG 2 0)) (DR 0)))) (DF 8) (DF 6) (DF 6) (DF 7) (DF 6) (DF 8) (DF 6) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))) (DG 2 0)) (DR 0)))) (DF 8) (DF 7) (DF 6) (DF 6) (DF 7) (DF 8) (DF 7) (DF 6)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 1780 1 0 0 0 [7,3,4,0,0,2,1]))) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 8657 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 8 0)))) (DG 2 0)) (DR 0)))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (SB (SW 1780 1 0 0 0 [7,3,4,0,0,2,1])) (DF 6)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 8 0)) (DL 6))) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (SB (SW 1780 1 0 0 0 [7,3,4,0,0,2,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 201 0 0 0 0 [0,0,3,1])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,6,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 2 0 0 0 [5,8,6,0,2]))) (DG 2 0)) (DG 3 0))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [4,3,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5])) (DF 0)) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,5,2])))
]
private theorem sl78_ok : checkNarSlice certNarTbl 8661 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 201 0 0 0 0 [0,0,3,1])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0)) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1090 2 0 0 0 [5,8,6,0,2])) (DR 5)) (DG 2 0)) (DG 3 0))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 0 0 0 [3,5,4,0,1]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 8) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])) (DF 0)) (DF 3) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 201 0 0 0 0 [0,0,3,1]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1090 1 0 0 0 [3,5,4,0,1])) (DG 8 0)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])) (DF 0)) (DF 3) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 201 0 0 0 0 [0,0,3,1])))
]
private theorem sl79_ok : checkNarSlice certNarTbl 8665 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1090 2 0 0 0 [5,8,6,0,2])) (DR 5)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1090 1 0 0 0 [3,5,4,0,1])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0)) (DF 1) (DF 1) (SB (SW 201 0 0 0 0 [0,0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8149 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,8]))))))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 8669 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8381 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DN (SW 8150 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,6,8,7,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,6,8]))))))))) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 728 1 0 0 0 [4,5,0,1])) (DG 6 1)) (BP 2 (DG 8 0) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 4354 0 1 2 0 [0,1,2,3,4,6,8])) (DG 6 1)) (BP 2 (DG 8 0) (DG 6 1))) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 6 1))) (DR 4)))))) (DF 3) (DF 8) (DF 3) (DF 3) (SB (SW 160 0 0 0 0 [7,0,1])) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [6,7,4])) (DN (SW 738 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 743 2 1 0 0 [6,8,7,4])) (DG 8 0))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 42 1 0 0 0 [6,4])) (DG 5 0))) (DG 3 0))))) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 8672 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5639 1 0 2 0 [3,4,6,0,1,2,7,8])) (DG 6 1)) (BP 2 (DG 8 0) (DG 6 1))) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DR 3)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1468 1 0 0 0 [3,7,6,4,0,1])) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (DG 2 0))))) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1480 1 2 0 0 [2,0,4,5,1,7])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4295 1 0 2 0 [3,4,6,0,1,2,7])) (DG 6 1)) (BP 2 (DN (SW 3185 0 2 1 0 [0,2,1,7,8,6])) (DG 6 1))) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DR 3)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1932 1 2 0 0 [2,0,3,4,5,6,1,7])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5640 1 0 2 0 [3,4,6,0,1,2,7,8])) (DG 6 1)) (BP 2 (DG 8 0) (DG 6 1))) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DR 3)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1472 1 0 0 0 [3,7,6,4,0,1])) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (DG 2 0))))) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1809 1 2 0 0 [2,0,4,5,1,6,7])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl82_ok : checkNarSlice certNarTbl 8675 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5639 1 0 2 0 [3,4,5,0,1,2,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3369 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 5 1))) (DR 3)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1227 0 1 0 0 [0,6,2,1,3,5])) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1162 1 2 0 0 [2,0,3,4,1,5])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4296 1 0 2 0 [3,4,5,0,1,2,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3369 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 5 1))) (DR 3)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1595 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5640 1 0 2 0 [3,4,5,0,1,2,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3369 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 5 1))) (DR 3)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1472 1 0 0 0 [3,7,5,4,0,1])) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1595 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 8678 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7172 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DN (SW 2593 0 1 2 0 [1,2,4,6,7]))) (BP 2 (DN (SW 7647 1 2 0 0 [3,4,5,7,8,6,0,1,2])) (DG 8 0))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1815 0 1 0 0 [0,5,2,1,3,6,4])) (DG 4 0))) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7176 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 6 1)) (BP 2 (DN (SW 975 1 2 0 0 [3,5,6,7,8])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 2878 2 1 0 0 [7,8,6,0,2,1])) (DG 6 1)) (BP 2 (DN (SW 307 1 2 0 0 [3,7,8])) (DG 6 1))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [3,7,6])) (DG 6 0)) (DL 7)) (DG 2 0))))) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 121 2 0 0 0 [5,4,6])) (DR 4)) (DL 4)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 8681 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7180 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 6 1)) (BP 2 (DN (SW 2878 1 2 0 0 [3,6,7,0,1,2])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3187 0 1 2 0 [0,1,2,4,5,7])) (DG 6 1)) (BP 2 (DN (SW 4381 1 2 0 0 [3,5,6,8,0,1,2])) (DG 6 1))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [3,7,6])) (DG 6 0)) (DL 7)) (DG 2 0))))) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1394 0 2 0 0 [0,3,2,4,6,5])) (DR 4)) (DL 4)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7179 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 6 1)) (BP 2 (DN (SW 2878 1 2 0 0 [3,6,7,0,1,2])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3186 0 1 2 0 [0,1,2,3,6,8])) (DG 6 1)) (BP 2 (DN (SW 4381 1 2 0 0 [3,5,6,8,0,1,2])) (DG 6 1))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [3,7,6])) (DG 6 0)) (BP 1 (DG 6 0) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1394 0 2 0 0 [0,3,2,4,6,5])) (DR 4)) (DL 4)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 8683 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7180 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 6 1)) (BP 2 (DN (SW 2878 1 2 0 0 [3,6,7,0,1,2])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3187 0 1 2 0 [0,1,2,4,5,7])) (DG 6 1)) (BP 2 (DN (SW 4381 1 2 0 0 [3,5,6,8,0,1,2])) (DG 6 1))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 125 1 0 0 0 [3,7,6])) (DG 6 0)) (DL 7)) (DG 2 0))))) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1484 0 2 0 0 [0,3,2,4,6,5])) (DR 4)) (BP 2 (DG 5 0) (DR 4))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7180 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 6 1)) (BP 2 (DN (SW 2878 1 2 0 0 [3,6,7,0,1,2])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3186 0 1 2 0 [0,1,2,3,6,8])) (DG 6 1)) (BP 2 (DN (SW 4381 1 2 0 0 [3,5,6,8,0,1,2])) (DG 6 1))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 126 1 0 0 0 [3,7,6])) (DG 6 0)) (BP 1 (DG 6 0) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1484 0 2 0 0 [0,3,2,4,6,5])) (DR 4)) (BP 2 (DG 5 0) (DR 4))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 8685 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7261 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DG 5 1)) (BP 2 (DN (SW 2878 1 2 0 0 [3,5,7,0,1,2])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3186 0 1 2 0 [0,1,2,3,5,8])) (DG 5 1)) (BP 2 (DN (SW 2600 1 0 2 0 [4,5,1,2,6])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1490 0 2 0 0 [3,1,2,4,5,6])) (DR 4)) (DL 4)) (DG 1 0))))) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [3,7,5])) (DG 5 0)) (BP 1 (DG 5 0) (DG 5 0))) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1))) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7262 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DG 5 1)) (BP 2 (DN (SW 2878 1 2 0 0 [3,5,7,0,1,2])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3186 0 1 2 0 [0,1,2,3,5,8])) (DG 5 1)) (BP 2 (DN (SW 2600 1 0 2 0 [4,5,1,2,6])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1484 0 2 0 0 [0,3,2,4,7,6])) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (DG 1 0))))) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 125 1 0 0 0 [3,7,5])) (DG 5 0)) (DL 7)) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1))) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 8687 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7262 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DG 5 1)) (BP 2 (DN (SW 2878 1 2 0 0 [3,5,7,0,1,2])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3186 0 1 2 0 [0,1,2,3,5,8])) (DG 5 1)) (BP 2 (DN (SW 2600 1 0 2 0 [4,5,1,2,6])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1484 0 2 0 0 [0,3,2,4,7,6])) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (DG 1 0))))) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 126 1 0 0 0 [3,7,5])) (DG 5 0)) (BP 1 (DG 5 0) (DG 5 0))) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1))) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7177 1 0 2 0 [2,4,3,5,0,1,6,8,7])) (DG 5 1)) (BP 2 (DN (SW 975 1 2 0 0 [2,4,5,6,8])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 2859 2 0 1 0 [6,7,0,1,5,3])) (DG 5 1)) (BP 2 (DN (SW 307 1 2 0 0 [2,6,8])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [2,7,5])) (DG 5 0)) (DL 7)) (DR 6))))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 121 2 0 0 0 [4,3,6])) (DR 3)) (DL 3)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 8689 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7178 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1)) (BP 2 (DN (SW 5123 1 0 2 0 [2,4,3,5,0,7,6,8])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 4357 0 1 2 0 [0,1,2,4,5,6,8])) (DG 5 1)) (BP 2 (DN (SW 4356 0 1 2 0 [0,1,2,4,5,6,8])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (SB (SW 1784 0 1 0 0 [6,0,7,2,3,4,5])) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [2,7,5])) (DG 5 0)) (DL 7)) (DR 6))))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1397 0 2 0 0 [2,0,3,4,6,5])) (DR 3)) (DL 3)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4377 1 2 0 0 [3,5,6,4,7,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8282 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 8304 1 0 2 0 [3,5,4,6,0,1,2,7,8])))) (DG 5 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1940 1 2 0 0 [2,0,4,3,5,6,1,7])) (DN (SW 1845 1 2 0 0 [2,0,4,3,5,6,1])))) (DG 4 0))))) (DF 0)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl89_ok : checkNarSlice certNarTbl 8691 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4379 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8284 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DG 8 0))) (DG 5 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1942 1 2 0 0 [2,0,4,3,5,1,6,7])) (DG 7 0))) (DG 4 0))))) (DF 0)) (DF 2) (SB (SW 1944 1 0 0 0 [7,3,6,5,4,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8298 1 2 0 0 [3,5,6,4,7,8,0,1,2])))) (DG 5 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1943 1 2 0 0 [2,0,4,3,5,6,1,7])))) (DG 4 0))))) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8300 1 2 0 0 [3,5,6,4,7,8,0,1,2])))) (DG 5 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1944 1 2 0 0 [2,0,4,3,5,1,6,7])))) (DG 4 0))))) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 8693 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8350 1 2 0 0 [3,4,5,7,8,6,0,1,2])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5815 0 2 1 0 [0,2,1,5,6,8,7,4])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 55 2 0 0 0 [4,5])))) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 55 2 0 0 0 [4,5])))))))) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8368 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 3 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 55 2 0 0 0 [4,5])))) (DG 2 0))))) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3198 1 2 0 0 [3,5,6,4,7,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8303 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DG 2 1))) (DG 5 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1945 1 2 0 0 [2,0,4,3,5,6,1,7])) (DR 1))) (DG 4 0))))) (DF 0)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl91_ok : checkNarSlice certNarTbl 8696 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4376 1 2 0 0 [2,4,5,3,6,7,1])) (DG 7 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8281 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 8304 1 2 0 0 [2,4,5,3,6,8,7,0,1])))) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 1941 1 2 0 0 [1,0,3,2,4,5,7,6])) (DN (SW 53 2 0 0 0 [5,6])))) (DG 3 0))))) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 4378 1 2 0 0 [2,4,5,3,8,6,1])) (DG 6 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 8283 1 2 0 0 [2,4,5,3,7,8,6,0,1])) (DG 8 0))) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 1844 1 2 0 0 [1,0,3,2,4,7,5])) (DG 7 0))) (DG 3 0))))) (DF 0)) (DF 5) (SB (SW 1943 1 0 0 0 [7,2,5,4,3,6,0,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DG 7 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 8297 1 2 0 0 [2,4,5,3,6,8,7,0,1])))) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 6 0)) (BP 2 (DG 4 1) (DN (SW 55 2 0 0 0 [5,6])))) (DG 3 0))))) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl92_ok : checkNarSlice certNarTbl 8699 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DG 6 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 8299 1 2 0 0 [2,4,5,3,7,8,6,0,1])))) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 5 0)) (BP 2 (DG 4 1) (DN (SW 1505 1 2 0 0 [1,0,2,4,7,5])))) (DG 3 0))))) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 3284 2 1 0 0 [6,8,7,4,3,1])) (DG 5 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8302 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DG 5 1))) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (BP 2 (DN (SW 1946 1 2 0 0 [1,0,3,2,4,5,7,6])) (DG 4 1))) (DG 3 0))))) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8369 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 55 1 0 0 0 [2,3])))))))) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl93_ok : checkNarSlice certNarTbl 8702 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 8370 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 55 1 0 0 0 [2,3])) (DR 1))))))) (DF 0)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 8346 2 1 0 0 [6,8,7,2,5,4,3,0,1])) (DN (SW 5815 2 1 0 0 [6,8,7,2,5,4,3,1])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 55 1 0 0 0 [1,2])) (DN (SW 55 1 0 0 0 [1,2])))))))) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 8371 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 55 1 0 0 0 [1,2])) (DG 7 0))))))) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl94_ok : checkNarSlice certNarTbl 8705 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 8372 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 55 1 0 0 0 [1,2])))))))) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 8373 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 55 1 0 0 0 [1,2])) (DG 4 1))))))) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 8253 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0)) (DG 1 0)))) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 5773 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (BP 1 (DN (SW 858 1 0 0 0 [7,5,0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 8708 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7227 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2861 0 2 1 0 [0,3,2,7,8,4])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2861 0 1 2 0 [0,2,3,4,5,7])) (DG 3 1)) (BP 2 (DN (SW 2860 0 1 2 0 [0,2,3,4,5,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2900 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 2 0 1 0 [7,0,1,2,6])) (DG 6 1)) (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,8])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 5779 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 746 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8266 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 1847 0 1 0 0 [0,1,3,2,4,5,6])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,6])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 8712 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7223 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 7196 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7194 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 7189 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 7399 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 2 0 1 0 [7,0,1,2,6])) (DG 6 1)) (BP 2 (DN (SW 3890 1 0 2 0 [4,5,6,0,2,1,7])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4377 0 2 1 0 [0,1,3,2,7,5,6])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4372 0 1 2 0 [0,1,2,3,4,6,8])) (DN (SW 4376 0 1 2 0 [0,1,2,3,4,6,8]))) (BP 2 (DN (SW 8263 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8281 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8282 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 8304 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl97_ok : checkNarSlice certNarTbl 8713 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7224 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2866 0 2 1 0 [0,3,2,7,8,4])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7195 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 4126 0 2 1 0 [0,1,3,7,8,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2902 0 2 1 0 [0,1,3,8,4,5])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2507 0 1 2 0 [0,1,2,3,6])) (DG 6 1)) (BP 2 (DN (SW 2864 1 0 2 0 [4,5,6,2,1,8])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4379 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4372 0 1 2 0 [0,1,2,3,4,6,7])) (DN (SW 746 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8264 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8284 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 8 0))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 1942 0 1 0 0 [7,0,3,1,2,4,5,6])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl98_ok : checkNarSlice certNarTbl 8714 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7225 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2866 0 2 1 0 [0,3,2,7,8,4])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7195 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 4126 0 2 1 0 [0,1,3,7,8,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2902 0 2 1 0 [0,1,3,8,4,5])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2507 0 1 2 0 [0,1,2,3,6])) (DG 6 1)) (BP 2 (DN (SW 2864 1 0 2 0 [4,5,6,2,1,8])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4379 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4372 0 1 2 0 [0,1,2,3,4,6,7])) (DN (SW 746 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8264 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8284 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 8 0))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 1942 0 1 0 0 [7,0,3,1,2,4,5,6])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl99_ok : checkNarSlice certNarTbl 8715 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7226 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2854 0 2 1 0 [0,1,3,2,8,7])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7197 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 4126 0 2 1 0 [0,1,3,6,8,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2902 0 2 1 0 [0,1,3,8,4,5])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 1 0 2 0 [4,0,1,3,7])) (DG 7 0)) (BP 2 (DN (SW 4373 0 2 1 0 [0,1,3,2,8,7,5])) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 4378 0 2 1 0 [0,1,3,2,8,7,5])) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DN (SW 5781 0 1 2 0 [0,1,2,3,4,6,7,8])) (DN (SW 746 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8265 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8283 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 1940 0 1 0 0 [6,0,3,1,2,7,4,5])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 3) (DF 8) (DF 3))
]
private theorem sl100_ok : checkNarSlice certNarTbl 8716 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7228 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2855 0 2 1 0 [0,1,3,2,8,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2854 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1)) (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2900 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2507 0 1 2 0 [0,1,2,3,6])) (DG 6 1)) (BP 2 (DN (SW 5782 0 2 1 0 [0,1,3,2,8,4,6,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4373 0 1 2 0 [0,1,2,3,5,6,7])) (DN (SW 746 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 1844 0 1 0 0 [7,0,3,1,2,6,5])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 1941 0 2 0 0 [4,0,2,1,3,5,6,7])) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl101_ok : checkNarSlice certNarTbl 8717 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4374 0 1 2 0 [0,1,2,3,4,6,8]))) (BP 2 (DG 3 1) (DN (SW 8268 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8298 0 2 1 0 [0,1,3,2,7,8,4,5,6])))))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 8269 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8300 0 2 1 0 [0,1,3,2,7,8,4,5,6])))))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 8718 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DG 8 0))) (BS 2 (DG 8 1) (BP 2 (DG 3 1) (DG 8 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3073 2 0 1 0 [6,7,8,0,1,4]))) (BP 2 (DG 3 1) (DN (SW 8270 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 8 1) (BP 2 (DG 3 1) (DN (SW 8297 0 2 1 0 [0,1,3,2,6,7,8,4,5])))))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 8) (DF 2) (DF 4) (DF 2)) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 8271 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DN (SW 8299 0 2 1 0 [0,1,3,2,6,8,7,4,5])))))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 4) (DF 2)) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 8720 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 8273 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 4) (DF 2)) (SB (SW 201 1 0 0 0 [6,6,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4375 0 1 2 0 [0,1,2,3,5,6,8]))) (BP 2 (DG 3 1) (DN (SW 8274 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1945 0 2 0 0 [4,0,2,1,3,5,6,7])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 8722 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 8275 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1946 0 2 0 0 [4,0,2,1,3,5,6,7])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 8276 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 5) (DF 2)) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 8724 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7212 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (BP 2 (DN (SW 7187 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7190 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 7175 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 7398 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 3197 0 2 1 0 [0,1,3,2,7,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 3198 0 2 1 0 [0,1,3,2,7,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 8277 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8303 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl106_ok : checkNarSlice certNarTbl 8726 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7219 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7191 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 8 0) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7219 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7191 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 8 0) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1347 0 1 0 0 [0,7,3,2,4,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 8727 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7210 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (BP 2 (DN (SW 7185 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7192 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 7174 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5224 0 2 1 0 [0,1,3,2,6,7,8,5])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DN (SW 3197 0 2 1 0 [0,1,3,2,6,5])) (DG 3 1))) (BS 2 (DG 8 1) (BP 2 (DN (SW 3284 2 0 1 0 [6,7,8,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DN (SW 8278 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 8 1) (BP 2 (DN (SW 8302 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl108_ok : checkNarSlice certNarTbl 8729 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7216 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7193 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 3 1))))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7215 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2865 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2508 0 1 2 0 [0,1,2,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3196 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,6])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 8730 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7214 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2344 0 2 1 0 [0,3,6,7,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2349 1 0 2 0 [4,0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2478 2 1 0 0 [6,7,5,0,3])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 8732 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7213 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 7188 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3877 0 1 2 0 [0,1,2,3,5,6,8])) (DG 3 1)) (BP 2 (DN (SW 3003 0 1 2 0 [0,1,2,4,5,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3936 0 1 2 0 [0,1,2,5,6,7,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 3197 0 2 1 0 [0,1,3,2,7,4])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 8279 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1845 0 2 0 0 [4,0,2,1,3,5,6])) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl111_ok : checkNarSlice certNarTbl 8733 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7218 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3877 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7217 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2853 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 8734 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7211 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (BP 2 (DN (SW 7186 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2344 0 2 1 0 [0,3,6,8,5])) (DG 3 1)) (BP 2 (DN (SW 3003 0 1 2 0 [0,1,2,4,5,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3284 2 1 0 0 [6,8,7,5,4,2])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DN (SW 3197 0 2 1 0 [0,1,3,2,6,4])) (DG 3 1))) (BS 2 (DG 8 1) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DN (SW 8280 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl113_ok : checkNarSlice certNarTbl 8736 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7229 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DN (SW 2348 1 2 0 0 [3,6,8,7,2])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 1 2 0 [0,3,4,5,7])) (DG 7 0)) (BP 2 (DN (SW 4384 2 0 1 0 [6,8,7,1,2,3,4])) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 746 2 0 0 0 [6,8,7,1])) (DG 7 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 2 0 1 0 [6,0,1,2,5])) (DG 5 1)) (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,8])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,4])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4384 1 2 0 0 [3,4,5,8,7,0,1])) (DN (SW 746 1 2 0 0 [3,4,5,8]))) (BP 2 (DN (SW 8285 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0))) (DG 1 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [3,3,4,6])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 8737 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 7 0)) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 744 1 2 0 0 [3,4,5,8]))) (BP 2 (DG 5 1) (DN (SW 8286 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7221 1 2 0 0 [3,4,5,6,8,7,0,2,1])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2349 0 1 2 0 [0,3,4,5,7])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 5 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2344 1 2 0 0 [3,5,6,7,1])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2510 1 2 0 0 [3,5,7,2,1])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 4 0))) (DG 1 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [3,6])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 8738 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7227 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DG 6 0)) (BP 2 (DN (SW 2348 1 2 0 0 [3,5,8,6,2])) (DG 6 0))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2437 2 1 0 0 [5,7,6,4,2])) (DG 6 0)) (BP 2 (DN (SW 4384 2 0 1 0 [5,8,6,1,2,3,4])) (DG 6 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 746 2 0 0 0 [5,8,6,1])) (DG 6 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2854 2 0 1 0 [5,8,6,7,1,2])) (DG 7 0)) (BP 2 (DN (SW 5779 2 0 1 0 [5,8,6,7,0,1,2,4])) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,4])) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [5,6,7,0,1,3])) (DN (SW 2489 2 0 1 0 [5,6,7,1,4]))) (BP 2 (DN (SW 8266 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DG 8 0))) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 1847 2 0 0 0 [3,6,5,4,0,1,2])) (DG 5 0))) (DG 1 0))))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [5,5,0,1])) (DF 5) (DF 5) (DF 5))
]
private theorem sl116_ok : checkNarSlice certNarTbl 8740 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DG 6 0)) (BP 2 (DR 5) (DG 6 0))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DR 5) (DG 6 0)) (BP 2 (DR 5) (DG 6 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DR 5) (DG 6 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DG 7 0)) (BP 2 (DR 5) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DR 5) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 3073 2 0 1 0 [5,6,7,0,1,3]))) (BP 2 (DR 5) (DN (SW 8288 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 7) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (SB (SW 201 0 0 0 0 [5,5,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7230 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 5)) (BP 2 (DG 8 0) (DR 5))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3891 0 1 2 0 [0,2,3,4,5,6,7])) (DR 5)) (BP 2 (DG 8 0) (DR 5))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 8 0) (DR 5))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2475 2 0 1 0 [5,6,7,1,2])) (DR 5)) (BP 2 (DG 8 0) (DR 5))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DR 5)))) (BP 1 (BS 2 (BP 2 (DN (SW 2473 2 0 1 0 [5,6,7,1,4])) (DR 5)) (BP 2 (DG 8 0) (DR 5))) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DG 5 0) (DR 3)) (BP 2 (DG 6 0) (DR 3))) (DG 1 0))))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DG 7 0)))) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DN (SW 8291 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DG 1 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 8741 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8292 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 3075 1 0 2 0 [4,5,0,1,3,7])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 8293 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 8 1) (BP 2 (DN (SW 3075 1 0 2 0 [4,5,0,1,3,6])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 8 1) (BP 2 (DN (SW 8294 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 8744 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 744 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 8295 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 8 1) (BP 2 (DN (SW 744 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 8 1) (BP 2 (DN (SW 8296 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1)))) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 8301 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DG 1 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl119_ok : checkNarSlice certNarTbl 8747 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,2,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2593 1 2 0 0 [6,4,7,2,3])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 687 1 2 0 0 [0,3,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7204 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 7183 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7181 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 7173 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5223 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 5785 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 203 1 0 0 0 [2,2,0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl120_ok : checkNarSlice certNarTbl 8750 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7205 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7182 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7206 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7182 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1346 0 1 0 0 [0,7,3,2,4,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 8752 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7207 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7184 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7208 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2509 0 1 2 0 [0,1,2,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7209 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 8754 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7220 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2477 2 0 1 0 [6,7,0,1,2])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7222 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 5)) (BP 2 (DG 8 0) (DR 5))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2477 2 0 1 0 [5,6,0,1,2])) (DR 5)) (BP 2 (DG 8 0) (DR 5))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 6 0)) (BP 2 (DG 4 1) (DG 6 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 4 1) (DG 6 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3075 2 0 1 0 [5,6,0,1,2,3]))) (BP 2 (DG 4 1) (DN (SW 5941 2 0 1 0 [5,8,6,7,1,2,3,4])))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (SB (SW 201 0 0 0 0 [5,5,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl123_ok : checkNarSlice certNarTbl 8757 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 3202 2 0 1 0 [5,8,6,2,3,4]))) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 4395 0 1 2 0 [0,2,3,4,5,7,8]))) (DG 4 0)))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [5,8,6,2,3,4])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4395 0 1 2 0 [0,2,3,4,5,7,8])) (DG 4 1)) (DG 4 0)))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 3268 2 0 1 0 [5,8,6,7,2,4]))) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 4396 0 1 2 0 [0,2,3,4,5,7,8]))) (DG 4 0)))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5))
]
private theorem sl124_ok : checkNarSlice certNarTbl 8760 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 3268 2 0 1 0 [5,8,6,7,2,4])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,2,3,4,5,7,8])) (DG 4 1)) (DG 4 0)))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 3202 2 0 1 0 [5,8,6,2,3,4]))) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4395 0 1 2 0 [0,2,3,4,5,7,8]))) (DG 4 0)) (BS 2 (BP 2 (DR 5) (DN (SW 3207 0 1 2 0 [0,2,3,5,7,8]))) (DG 4 0)))) (DG 1 0)))) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [5,8,6,2,3,4])) (DG 4 1)) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4395 0 1 2 0 [0,2,3,4,5,7,8])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 3207 0 1 2 0 [0,2,3,5,7,8])) (DG 4 1)) (DG 4 0)))) (DG 1 0)))) (DF 2) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl125_ok : checkNarSlice certNarTbl 8763 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 3268 2 0 1 0 [5,8,6,7,2,4]))) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4396 0 1 2 0 [0,2,3,4,5,7,8]))) (DG 4 0)) (BS 2 (BP 2 (DR 5) (DN (SW 3208 0 1 2 0 [0,2,3,5,7,8]))) (DG 4 0)))) (DG 1 0)))) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3268 2 0 1 0 [5,8,6,7,2,4])) (DG 4 1)) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,2,3,4,5,7,8])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 3208 0 1 2 0 [0,2,3,5,7,8])) (DG 4 1)) (DG 4 0)))) (DG 1 0)))) (DF 2) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7172 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2593 1 2 0 0 [6,5,8,2,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7647 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1815 1 2 0 0 [2,0,3,4,1,1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl126_ok : checkNarSlice certNarTbl 8766 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7176 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 975 0 2 0 0 [0,1,3,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2878 2 0 1 0 [7,8,3,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 307 0 2 0 0 [0,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,7,3])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 121 2 0 0 0 [5,1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7177 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 975 0 2 0 0 [0,1,3,6,7])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2859 2 1 0 0 [6,8,4,5,3,2])) (DG 3 1)) (BP 2 (DN (SW 307 0 2 0 0 [0,6,7])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,6,3])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 6)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 121 2 0 0 0 [4,1,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl127_ok : checkNarSlice certNarTbl 8769 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7178 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 5123 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4357 1 0 2 0 [4,5,0,1,3,7,8])) (DG 3 1)) (BP 2 (DN (SW 4356 1 0 2 0 [4,5,0,1,3,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1148 1 0 0 0 [4,7,0,6,2,1])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,6,3])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 6)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1397 1 2 0 0 [0,2,1,5,6,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl128_ok : checkNarSlice certNarTbl 8771 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7179 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2878 0 2 1 0 [0,3,7,4,5,6])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4382 0 2 1 0 [0,1,3,8,4,5,6])) (DG 3 1)) (BP 2 (DN (SW 4381 0 2 1 0 [0,1,3,8,4,5,6])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,7,3])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1394 1 2 0 0 [2,0,4,1,6,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl129_ok : checkNarSlice certNarTbl 8772 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5142 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (BP 2 (DN (SW 975 0 2 0 0 [0,1,3,7,8])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 975 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (BP 2 (DN (SW 307 2 1 0 0 [7,4,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2879 1 2 0 0 [4,6,7,8,0,2])) (DG 3 1)) (BP 2 (DN (SW 307 0 2 0 0 [0,7,8])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1)) (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,7,3])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 121 0 0 0 0 [0,4,2])) (DG 3 1)) (DL 5)) (DG 2 0)) (DL 4))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 121 1 0 0 0 [2,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 8773 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5141 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (BP 2 (DN (SW 3902 0 2 1 0 [0,3,2,6,8,7,4])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 975 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (BP 2 (DN (SW 975 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2877 1 0 2 0 [4,5,0,2,3,8])) (DG 3 1)) (BP 2 (DN (SW 2961 1 0 2 0 [4,5,0,2,3,8])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1)) (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 121 0 0 0 0 [0,4,2])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 0)) (DL 4)))) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1932 0 1 0 0 [6,0,1,3,2,7,4,5])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,6,3])) (DG 2 1)) (DL 7)) (DG 3 0)) (DL 6))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 121 1 0 0 0 [2,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 8774 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7200 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 3882 0 2 1 0 [0,1,3,2,4,6,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3881 0 1 2 0 [0,1,2,3,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 307 2 1 0 0 [7,4,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3201 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (BP 2 (DN (SW 307 2 0 0 0 [7,0,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 1 0 0 0 [4,0,2])) (DG 3 1)) (BP 2 (DN (SW 307 1 0 0 0 [4,0,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 977 0 1 0 0 [0,3,2,4,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 197 2 0 0 0 [5,4,4,6])) (DG 3 1)) (DL 4)) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1162 1 2 0 0 [0,2,3,4,5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 8775 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7201 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 5139 0 2 1 0 [0,1,3,2,7,8,6,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5138 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (BP 2 (DN (SW 2857 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3201 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (BP 2 (DN (SW 3200 0 2 1 0 [0,1,3,2,8,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3200 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (BP 2 (DN (SW 3199 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 1482 0 1 0 0 [7,0,3,2,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,7,3])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1808 0 2 0 0 [4,0,1,2,3,5,7])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 121 0 0 0 0 [0,4,2])) (DG 3 1)) (DL 5)) (DG 2 0)) (DL 4))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1870 1 2 0 0 [0,3,2,4,1,6,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 8776 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5143 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (BP 2 (DN (SW 5140 0 2 1 0 [0,1,3,2,7,8,4,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 975 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (BP 2 (DN (SW 975 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2877 1 0 2 0 [4,5,0,2,3,8])) (DG 3 1)) (BP 2 (DN (SW 2961 1 0 2 0 [4,5,0,2,3,8])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1)) (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 1809 0 1 0 0 [7,0,3,2,4,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 126 0 0 0 0 [0,7,3])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 126 0 0 0 0 [0,4,2])) (DG 3 1)) (BP 2 (DN (SW 126 0 0 0 0 [0,4,2])) (DG 3 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0)))) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 126 0 0 0 0 [0,4,2])) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 126 1 0 0 0 [2,0,3])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 8777 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7203 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DN (SW 2879 0 1 2 0 [0,2,3,5,6,7])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2879 2 0 1 0 [6,7,0,2,3,5])) (DG 5 1)) (BP 2 (DN (SW 307 2 1 0 0 [6,3,5])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2879 1 2 0 0 [3,5,6,7,0,2])) (DG 5 1)) (BP 2 (DN (SW 307 0 2 0 0 [0,6,7])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 1 0 0 0 [3,0,2])) (DG 5 1)) (BP 2 (DN (SW 307 0 2 0 0 [0,6,7])) (DG 5 1))) (DG 2 1))) (DG 1 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1746 0 1 0 0 [0,6,1,2,3,4,5])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 6)) (BP 0 (BS 1 (BP 1 (DN (SW 643 1 0 0 0 [3,6,0,2])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0))))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1746 2 0 0 0 [4,3,6,5,0,1,2])) (DR 3)) (BP 2 (DN (SW 643 0 2 0 0 [0,3,4,5])) (DR 3))) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1746 1 2 0 0 [1,0,2,3,4,6,5])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DR 0)) (BP 1 (BS 2 (BP 2 (DN (SW 643 2 1 0 0 [4,0,1,3])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 8778 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7231 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 2)) (BP 1 (DG 4 0) (DR 2))) (BS 1 (DG 3 1) (BP 1 (DG 4 0) (DR 2)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4304 1 0 2 0 [2,3,5,0,1,6,7])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DR 2)) (BP 1 (DG 4 0) (DR 2))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7285 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3415 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3415 1 0 2 0 [4,5,1,2,7,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3372 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1)))))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1347 0 1 0 0 [0,6,2,1,3,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl136_ok : checkNarSlice certNarTbl 8779 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7282 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7264 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7287 1 2 0 0 [3,4,5,7,8,6,0,1,2])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 8095 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 8 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [3,7])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl137_ok : checkNarSlice certNarTbl 8781 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4388 0 1 2 0 [0,1,2,3,4,6,7]))) (BP 2 (DG 2 1) (DN (SW 8333 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 8346 0 2 1 0 [0,2,1,5,6,8,7,3,4])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8350 1 2 0 0 [3,4,5,7,8,6,0,1,2])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5815 0 2 1 0 [0,2,1,5,6,8,7,4]))))))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 169 0 0 0 0 [5,0,2])) (DG 4 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3204 0 1 2 0 [0,1,2,3,4,8]))) (BP 2 (DG 2 1) (DN (SW 8334 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8368 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 3 0)))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 49 1 0 0 0 [6,3])) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 8782 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7285 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3591 1 0 2 0 [3,4,5,1,2,7,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3372 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1)))))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1347 0 1 0 0 [0,6,2,1,3,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 8784 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7284 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 2 1)) (BP 2 (DN (SW 7263 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2344 0 2 1 0 [0,2,6,8,4])) (DG 2 1)) (BP 2 (DN (SW 4530 2 1 0 0 [6,8,7,5,3,2,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3284 2 1 0 0 [6,8,7,4,3,1])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 4530 2 0 1 0 [6,7,8,2,1,5,3])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3585 0 2 1 0 [0,2,1,7,8,3,5])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2510 0 2 1 0 [0,2,8,3,4])) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1))) (DG 4 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 169 0 0 0 0 [3,0,1])) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 4) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl140_ok : checkNarSlice certNarTbl 8785 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7283 0 2 1 0 [0,2,1,5,6,8,7,4,3])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2344 0 2 1 0 [0,2,5,7,3])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8061 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2478 2 1 0 0 [5,7,3,0,2])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 3 0)))))) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [3,7])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DG 6 1)))) (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DN (SW 8344 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8369 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl141_ok : checkNarSlice certNarTbl 8786 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4389 0 2 1 0 [0,2,1,7,8,4,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 8345 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 8370 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))))) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 169 0 0 0 0 [3,0,1])) (DG 2 1))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4391 0 1 2 0 [0,1,3,5,6,7,8])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 8347 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 8371 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)))))))) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 49 2 0 0 0 [3,6])) (DR 3))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 8348 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 8372 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl142_ok : checkNarSlice certNarTbl 8788 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5811 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 8349 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 8373 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)))))))) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 169 0 0 0 0 [2,0,1])) (DR 3))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7279 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7259 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8056 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8090 2 1 0 0 [5,8,7,6,3,4,0,2,1])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl143_ok : checkNarSlice certNarTbl 8791 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7280 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8057 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1357 0 1 0 0 [0,2,1,3,7,6])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7281 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4532 1 0 2 0 [3,4,5,1,2,7,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3928 1 0 2 0 [3,4,5,1,2,7,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3408 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1346 0 1 0 0 [0,6,2,1,3,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 8793 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7291 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DN (SW 2344 0 1 2 0 [0,1,2,5,8])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8062 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1)) (BP 2 (DN (SW 2510 0 1 2 0 [0,1,5,6,8])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 53 1 0 0 0 [7,4])) (DF 5) (DF 8) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7288 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DN (SW 7286 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8058 1 0 2 0 [2,4,3,5,0,1,6,8,7])) (DG 5 1)) (BP 2 (DN (SW 8091 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl145_ok : checkNarSlice certNarTbl 8795 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7290 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8059 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3202 2 0 1 0 [6,8,7,1,3,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4393 0 1 2 0 [0,1,3,4,5,6,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [3,4,6])) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [6,8,7,1,3,5])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4393 0 1 2 0 [0,1,3,4,5,6,8])) (DG 5 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [3,4,6])) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl146_ok : checkNarSlice certNarTbl 8797 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7277 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3902 0 2 1 0 [0,2,1,6,8,7,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2877 0 1 2 0 [0,1,3,4,5,8])) (DG 2 1)) (BP 2 (DN (SW 2961 0 1 2 0 [0,1,3,4,5,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2877 1 0 2 0 [3,4,0,1,2,8])) (DG 2 1)) (BP 2 (DN (SW 2961 1 0 2 0 [3,4,0,1,2,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 0 1 0 0 [0,3,4])) (DG 2 1)) (BP 2 (DN (SW 307 0 1 0 0 [0,3,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 126 0 0 0 0 [0,3,1])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 126 1 0 0 0 [2,0,3])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1565 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 126 0 0 0 0 [0,6,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2))
]
private theorem sl147_ok : checkNarSlice certNarTbl 8800 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4407 0 1 2 0 [0,1,2,3,5,7,8])) (DN (SW 4408 0 1 2 0 [0,1,2,3,5,7,8]))) (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,6,7]))))))))) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 160 0 0 0 0 [6,6,1])) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])))) (DG 3 0))))) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1]))) (DG 3 0))))))) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])))) (DG 3 0)))))) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl148_ok : checkNarSlice certNarTbl 8801 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 3 0))))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])))) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,6,1,3])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])))) (BS 2 (DG 7 1) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1])) (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1530 0 1 0 0 [0,1,2,4,5,6]))))))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 8803 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (BP 2 (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4408 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DN (SW 8406 1 0 2 0 [4,5,6,0,2,1,3,7,8])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7])))) (DG 2 0))))) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 8805 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4408 0 2 1 0 [0,1,3,2,8,5,6]))) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8406 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0))))))) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,7,4,5])))) (DG 3 0)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 8806 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1])) (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1530 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1106 0 1 0 0 [0,1,3,4,7])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl152_ok : checkNarSlice certNarTbl 8808 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4407 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4408 0 2 1 0 [0,1,3,2,8,5,6])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DN (SW 8406 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 53 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DN (SW 207 0 0 0 0 [0,5,1,3])) (DG 2 0))))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 8809 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 5825 0 2 1 0 [0,1,3,2,6,7,8,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8406 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DN (SW 4414 0 2 1 0 [0,1,3,2,6,7,5]))) (DG 3 0))))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,7,4,5])))) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 207 0 0 0 0 [0,6,1,3])) (DN (SW 207 0 0 0 0 [0,6,1,3])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 8810 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 8) (DF 8) (DF 6) (DF 6) (DF 8) (DF 8) (DF 8) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (DG 7 1) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DL 6)) (BS 2 (DG 6 1) (DL 6))))))) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 6) (DF 6) (SB (SW 49 0 0 0 0 [6,1])) (DF 8) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl155_ok : checkNarSlice certNarTbl 8811 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 1) (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 1) (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 8813 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 8) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1938 0 1 0 0 [6,0,1,2,7,3,4,5]))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (DG 7 1) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DL 6)) (BS 2 (DG 6 1) (DL 6))))))) (SB (SW 49 0 0 0 0 [6,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 8815 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (DG 7 1) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DL 6)) (BS 2 (DG 6 1) (DL 6))))))) (SB (SW 49 0 0 0 0 [6,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2])) (DN (SW 8397 1 2 0 0 [3,4,5,6,8,7,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 8397 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DN (SW 5834 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 8) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 8817 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 8397 2 0 1 0 [6,8,7,0,1,2,3,5,4]))) (DG 5 0))))))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2])) (DN (SW 8397 1 2 0 0 [3,4,5,6,8,7,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 8397 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DN (SW 5834 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DN (SW 53 1 0 0 0 [3,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1106 1 0 0 0 [3,4,5,0,6])) (DN (SW 53 1 0 0 0 [3,5]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 8819 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1]))) (DG 3 0))) (DG 2 0))))) (DF 8) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (DG 2 0)))))) (DF 8) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 8821 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DN (SW 8406 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,7,1,3]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DN (SW 207 0 0 0 0 [0,5,1,3])) (DG 2 0)))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 8823 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5]))) (DG 2 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,6,1,3]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DG 8 0)) (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (BP 2 (DG 6 1) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))))) (DG 2 0))))) (DF 8) (DF 6) (DF 6) (DF 7) (DF 6) (DF 8) (DF 6) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))))) (DG 2 0))))) (DF 8) (DF 7) (DF 6) (DF 6) (DF 7) (DF 8) (DF 7) (DF 6)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 8824 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6))) (DG 2 0))))) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 8)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2])) (DN (SW 8397 1 2 0 0 [3,4,5,6,8,7,0,2,1]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1106 1 0 0 0 [3,4,5,0,6]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2]))) (DG 5 0))) (DG 2 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 8827 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1526 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1])) (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1530 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1106 0 1 0 0 [0,1,3,4,7]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 8830 sl164 = true := rfl

private def st_8831 : NState := [(NF [0] [] [0] [0] 6 2),(NF [0,0] [[0,1,0]] [] [] 7 7),(NF [0,1,0] [[0,1],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t13 : NarTree := (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DN (SW 8406 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DN (SW 207 0 0 0 0 [0,5,1,3])) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6))))
private theorem t13_ok : checkNarTree certNarTbl st_8831 1 t13 = true := rfl
private def t12 : NarTree := FR 0 t13 (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)
private theorem t12_ok : checkNarTree certNarTbl st_8831 0 t12 = true := checkNarTree_freeze_fast_of rfl t13_ok rfl
private theorem st_8831_ok : ∃ st tr, certNarTbl.get 8831 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8831) (tr := t12) rfl (checkNarRoot_of rfl t12_ok)

private def sl165 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2])))) (BS 2 (DL 4) (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 8832 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 8 0)) (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 0) (BP 2 (DG 6 1) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 6 1) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 0) (BP 2 (DG 6 1) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 207 0 0 0 0 [0,3,1,2])))) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 8833 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1839 0 1 0 0 [6,0,1,2,3,4,5]))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 53 2 0 0 0 [4,6]))) (DL 4)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))))) (DF 4) (DF 4) (TR (D (BS 0 (DL 3) (BP 0 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 53 0 0 0 0 [0,2])))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 8834 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 5 0)) (BP 2 (DG 4 0) (DN (SW 207 0 0 0 0 [0,3,1,2])))) (BS 2 (DG 4 1) (BP 2 (DG 4 0) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 8) (DF 7) (DF 6) (DF 6) (DF 7) (DF 8) (DF 7) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6)) (BS 2 (BP 2 (DG 6 0) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 4 0) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4)) (BS 2 (BP 2 (DG 4 0) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))))))) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 8835 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 1) (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2])))) (BS 2 (DG 4 1) (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 8837 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 7 1) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])))) (BS 2 (DG 6 1) (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2])))) (BS 2 (DG 4 1) (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 8838 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2])) (DN (SW 8397 1 2 0 0 [3,4,5,6,8,7,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 8397 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DN (SW 5834 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1106 1 0 0 0 [3,4,5,0,6])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2])) (DN (SW 1106 0 2 0 0 [0,1,2,4,3]))) (DL 3)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 8839 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 8397 2 0 1 0 [6,8,7,0,1,2,3,5,4]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2]))) (DL 3)) (BS 2 (BP 2 (DR 3) (DN (SW 53 0 0 0 0 [0,2]))) (DL 3))))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 4408 2 1 0 0 [5,8,7,6,3,2,1]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8390 2 1 0 0 [5,8,7,6,4,3,0,2,1]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1215 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [0,2,3,1,6,7]))) (DL 1)))))) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8))
]
private theorem sl172_ok : checkNarSlice certNarTbl 8840 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 5826 2 1 0 0 [6,8,7,5,4,3,2,1])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8420 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [0,6,2,1,7,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,6,7,0,4])) (DF 0) (SB (SW 1744 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1))
]
private theorem sl173_ok : checkNarSlice certNarTbl 8842 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4408 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8390 2 1 0 0 [5,8,7,6,4,3,0,2,1])) (DN (SW 4412 2 1 0 0 [5,8,7,6,3,0,2]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,5,6,0,3])) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [0,2,3,1,6,7])) (DG 5 0)) (DL 1)))))) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0)))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl174_ok : checkNarSlice certNarTbl 8843 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5826 1 2 0 0 [3,5,4,7,8,6,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 5826 0 2 1 0 [0,2,1,6,8,7,4,5]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8420 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1863 0 2 0 0 [0,3,2,4,5,6,7])) (DF 1) (SB (SW 1729 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1863 1 2 0 0 [0,0,4,1,6,5,7])) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8))
]
private theorem sl175_ok : checkNarSlice certNarTbl 8844 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5826 2 1 0 0 [6,8,7,5,4,3,2,1]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8408 2 0 1 0 [6,7,8,0,2,1,5,3,4]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,3,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,3])) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl176_ok : checkNarSlice certNarTbl 8845 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 4408 2 1 0 0 [5,8,7,6,3,2,1]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8385 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8390 2 1 0 0 [5,8,7,6,4,3,0,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 5825 2 0 1 0 [5,8,6,7,0,2,1,3]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,2])) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [0,2,3,1,6,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1526 2 1 0 0 [1,7,6,0,3,2]))) (DL 1)))))) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8))
]
private theorem sl177_ok : checkNarSlice certNarTbl 8846 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5826 2 1 0 0 [6,8,7,5,4,3,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DN (SW 8408 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8420 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8408 2 0 1 0 [6,7,8,0,2,1,5,3,4])) (DN (SW 8424 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,3])) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl178_ok : checkNarSlice certNarTbl 8847 sl178 = true := rfl

private def st_8848 : NState := [(NF [0] [] [0] [0] 6 2),(NF [0,1,0] [[0],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0] [0] 6 2),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,0,2] [[0],[0,1]] [] [] 7 7),(NF [2,1,2] [[0],[0,1]] [] [] 7 7)]
private def t15 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4779 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 8401 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8401 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 8407 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 8401 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 8407 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8407 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 8426 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [0,3,1,2,4,6])) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1))
private theorem t15_ok : checkNarTree certNarTbl st_8848 1 t15 = true := rfl
private def t14 : NarTree := FR 0 t15 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,3,4,1,7])) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)
private theorem t14_ok : checkNarTree certNarTbl st_8848 0 t14 = true := checkNarTree_freeze_fast_of rfl t15_ok rfl
private theorem st_8848_ok : ∃ st tr, certNarTbl.get 8848 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8848) (tr := t14) rfl (checkNarRoot_of rfl t14_ok)

private def st_8849 : NState := [(NF [0] [] [0] [0] 6 2),(NF [0,1,0] [[0],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0] [0] 6 2),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0,1]] [] [] 7 7),(NF [2,1,2] [[0],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t17 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5826 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5826 0 2 1 0 [0,2,1,6,8,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 8402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8403 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8408 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 8408 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8420 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8427 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [0,3,1,2,4,5])) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1))
private theorem t17_ok : checkNarTree certNarTbl st_8849 1 t17 = true := rfl
private def t16 : NarTree := FR 0 t17 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,3,4,1,6])) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)
private theorem t16_ok : checkNarTree certNarTbl st_8849 0 t16 = true := checkNarTree_freeze_fast_of rfl t17_ok rfl
private theorem st_8849_ok : ∃ st tr, certNarTbl.get 8849 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8849) (tr := t16) rfl (checkNarRoot_of rfl t16_ok)

private def sl179 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5826 2 1 0 0 [6,8,7,5,4,3,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DN (SW 8408 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8420 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8408 2 0 1 0 [6,7,8,0,2,1,5,3,4])) (DN (SW 8427 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,3])) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl179_ok : checkNarSlice certNarTbl 8850 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4408 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8385 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8406 0 2 1 0 [0,2,1,5,6,8,7,4,3]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 8390 2 1 0 0 [5,8,7,6,4,3,0,2,1])) (DN (SW 4412 2 1 0 0 [5,8,7,6,3,0,2]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5825 2 0 1 0 [5,8,6,7,0,2,1,3])) (DN (SW 4414 2 0 1 0 [5,8,6,7,0,2,3]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 160 1 0 0 0 [0,0,2])) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [0,2,3,1,6,7])) (DG 5 0)) (DL 1)) (BS 2 (BP 2 (DN (SW 1526 2 1 0 0 [1,7,6,0,3,2])) (DG 5 0)) (DL 1)))))) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4])) (DN (SW 179 1 0 0 0 [6,3,4])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl180_ok : checkNarSlice certNarTbl 8851 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4408 1 2 0 0 [3,5,6,4,8,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8390 1 2 0 0 [3,5,6,4,7,8,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 8) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,5,1,6])) (DF 0) (SB (SW 1719 1 2 0 0 [0,0,4,5,1,6,7])) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4408 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8385 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8390 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 5825 1 0 2 0 [3,5,4,6,0,1,2,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 207 1 0 0 0 [3,7,5,6]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1291 1 2 0 0 [2,0,4,5,1,7])) (DF 0) (SB (SW 1718 1 2 0 0 [0,0,4,5,1,6,7])) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5))
]
private theorem sl181_ok : checkNarSlice certNarTbl 8852 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5826 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 8402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 8408 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,5,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (SB (SW 1570 1 2 0 0 [0,3,4,1,6,5])) (DF 0))
]
private theorem sl182_ok : checkNarSlice certNarTbl 8854 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 5826 2 1 0 0 [6,8,7,5,4,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8420 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [0,6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,6,7,0,4])) (DF 0) (SB (SW 1570 1 2 0 0 [0,2,4,1,7,6])) (DF 0)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4))
]
private theorem sl183_ok : checkNarSlice certNarTbl 8855 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4407 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4408 2 1 0 0 [5,8,7,6,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8390 2 1 0 0 [5,8,7,6,4,3,0,2,1])) (DN (SW 4412 2 1 0 0 [5,8,7,6,3,0,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1320 1 2 0 0 [0,2,3,4,1,7])) (DF 0) (SB (SW 1718 1 2 0 0 [0,0,2,3,1,6,7])) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 8856 sl184 = true := rfl

private def st_8857 : NState := [(NF [0] [] [0] [0] 6 2),(NF [0,1,0] [[0,1],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0],[0,1]] [] [] 7 7),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t19 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4407 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4408 1 2 0 0 [3,5,6,4,8,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8385 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8405 0 2 1 0 [0,2,1,8,7,3,4,6,5])) (DN (SW 8406 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8390 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 5825 1 0 2 0 [3,5,4,6,0,1,2,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4412 1 2 0 0 [3,5,6,4,8,0,1])) (DN (SW 4414 1 0 2 0 [3,5,4,6,0,1,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 207 1 0 0 0 [3,7,5,6])) (DN (SW 53 1 0 0 0 [3,6]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1520 0 2 0 0 [0,3,1,4,6,5])) (DN (SW 179 2 0 0 0 [4,6,5]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t19_ok : checkNarTree certNarTbl st_8857 1 t19 = true := rfl
private def t18 : NarTree := FR 0 t19 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,5,1,6])) (DF 0) (SB (SW 1577 1 2 0 0 [0,4,5,1,6,7])) (DF 0)
private theorem t18_ok : checkNarTree certNarTbl st_8857 0 t18 = true := checkNarTree_freeze_fast_of rfl t19_ok rfl
private theorem st_8857_ok : ∃ st tr, certNarTbl.get 8857 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8857) (tr := t18) rfl (checkNarRoot_of rfl t18_ok)

private def st_8858 : NState := [(NF [0] [] [0] [0] 6 2),(NF [0,1,0] [[0,1],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,0,2] [[0],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7)]
private def t22 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 8401 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8401 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 8407 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8401 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 8407 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8407 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 8426 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1594 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0)))))))
private theorem t22_ok : checkNarTree certNarTbl st_8858 3 t22 = true := rfl
private def t21 : NarTree := FR 1 t22 (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 53 2 0 0 0 [5,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))
private theorem t21_ok : checkNarTree certNarTbl st_8858 1 t21 = true := checkNarTree_freeze_fast_of rfl t22_ok rfl
private def t20 : NarTree := FR 0 t21 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,4,1,7])) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t20_ok : checkNarTree certNarTbl st_8858 0 t20 = true := checkNarTree_freeze_fast_of rfl t21_ok rfl
private theorem st_8858_ok : ∃ st tr, certNarTbl.get 8858 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8858) (tr := t20) rfl (checkNarRoot_of rfl t20_ok)

private def st_8859 : NState := [(NF [0] [] [0] [0] 6 2),(NF [0,1,0] [[0,1],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t24 : NarTree := (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4093 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5826 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 8402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8403 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8408 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 8408 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8420 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8427 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1520 0 2 0 0 [0,3,1,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))))
private theorem t24_ok : checkNarTree certNarTbl st_8859 1 t24 = true := rfl
private def t23 : NarTree := FR 0 t24 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,4,1,6])) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,6,5])) (DF 0)
private theorem t23_ok : checkNarTree certNarTbl st_8859 0 t23 = true := checkNarTree_freeze_fast_of rfl t24_ok rfl
private theorem st_8859_ok : ∃ st tr, certNarTbl.get 8859 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_8859) (tr := t23) rfl (checkNarRoot_of rfl t23_ok)

private def sl185 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 7707 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 7707 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7707 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 8412 1 2 0 0 [3,4,5,6,7,8,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,6,5]))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [4,3,5])))
]
private theorem sl185_ok : checkNarSlice certNarTbl 8860 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 8 0) (DN (SW 4203 1 2 0 0 [4,6,8,7,0,2,3]))) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4203 1 2 0 0 [4,6,8,7,0,2,3])) (DG 3 1)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3202 2 1 0 0 [6,8,7,4,0,3])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 5967 2 1 0 0 [6,8,7,5,4,0,3,1])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl186_ok : checkNarSlice certNarTbl 8864 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7]))) (DG 5 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,8,7,0,1]))) (DG 5 0))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7])) (DG 5 1)) (DG 5 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8])) (DG 7 0)) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,8,7,0,1])) (DG 7 0)) (DG 5 0))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 4203 1 2 0 0 [4,6,8,7,0,2,3]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl187_ok : checkNarSlice certNarTbl 8867 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4203 1 2 0 0 [4,6,8,7,0,2,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3202 2 1 0 0 [6,8,7,4,0,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5967 2 1 0 0 [6,8,7,5,4,0,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7]))) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8]))) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,8,7,0,1]))) (DG 5 0)) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))
]
private theorem sl188_ok : checkNarSlice certNarTbl 8870 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,8,7,0,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 8773 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 8777 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 8774 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 8775 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl189_ok : checkNarSlice certNarTbl 8873 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 8776 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8773 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8777 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (DN (SW 1432 0 1 0 0 [0,7,3,2,4,6])))) (DG 3 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8773 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8774 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (DN (SW 1932 0 1 0 0 [6,0,1,3,2,7,4,5])))) (DG 3 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl190_ok : checkNarSlice certNarTbl 8878 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8775 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8775 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 8774 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 8776 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DN (SW 1482 0 1 0 0 [7,0,3,2,5,6])))) (DG 3 0))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 8777 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl191_ok : checkNarSlice certNarTbl 8883 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 8776 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DN (SW 1808 0 1 0 0 [6,0,1,3,2,7,5])))) (DG 3 0))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 8690 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 8682 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 7) (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 6) (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl192_ok : checkNarSlice certNarTbl 8888 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8690 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8682 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 8778 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DN (SW 8778 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl193_ok : checkNarSlice certNarTbl 8893 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DL 5) (BP 2 (DR 5) (DN (SW 8775 2 0 1 0 [5,8,6,7,0,1,2,3,4])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 5970 2 0 1 0 [5,8,6,7,0,1,2,4]))) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 5970 2 0 1 0 [5,8,6,7,0,1,2,4])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8773 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8777 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1432 0 1 0 0 [0,7,3,2,4,6])) (DG 2 1))) (DG 3 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl194_ok : checkNarSlice certNarTbl 8899 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8774 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1932 0 1 0 0 [6,0,1,3,2,7,4,5])) (DG 2 1))) (DG 3 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8775 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8776 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1482 0 1 0 0 [7,0,3,2,5,6])) (DG 2 1))) (DG 3 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 1808 0 2 0 0 [4,0,1,2,3,5,7])) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 8690 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl195_ok : checkNarSlice certNarTbl 8904 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 8682 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 6) (DN (SW 1784 2 0 0 0 [5,6,4,0,3,1,2]))) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 5) (DG 7 0)) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8690 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8682 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl196_ok : checkNarSlice certNarTbl 8908 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1784 2 0 0 0 [5,6,4,0,3,1,2])) (DG 3 1)) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 8778 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DR 5) (DN (SW 8775 2 0 1 0 [5,8,6,7,0,1,2,3,4])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4393 1 0 2 0 [4,5,0,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3206 1 0 2 0 [4,5,0,1,3,8]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 105 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl197_ok : checkNarSlice certNarTbl 8913 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 8340 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3206 1 0 2 0 [4,5,0,1,3,8]))) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 2 0 0 0 [1,6]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 8353 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 3206 1 0 2 0 [4,5,0,1,3,8]))) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DN (SW 49 2 0 0 0 [1,6]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 8681 1 2 0 0 [4,6,5,7,8,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 8355 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 169 1 0 0 0 [0,2,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl198_ok : checkNarSlice certNarTbl 8918 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 8750 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8340 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl199_ok : checkNarSlice certNarTbl 8921 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8353 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8681 1 2 0 0 [4,6,5,7,8,0,2,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8355 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8681 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8355 1 0 2 0 [4,5,0,2,1,3,6,8,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl200_ok : checkNarSlice certNarTbl 8924 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8353 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3206 2 0 1 0 [7,8,0,1,2,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8750 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl201_ok : checkNarSlice certNarTbl 8927 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8340 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3206 2 0 1 0 [6,7,0,1,2,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 5967 2 1 0 0 [6,8,7,5,4,0,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8750 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl202_ok : checkNarSlice certNarTbl 8930 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8])) (DG 7 0)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,8,7,0,1])) (DG 7 0)) (DG 5 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,8,7,0,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8340 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl203_ok : checkNarSlice certNarTbl 8933 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8353 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8681 1 2 0 0 [4,6,5,7,8,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8355 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl204_ok : checkNarSlice certNarTbl 8936 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8750 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1052 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,8,7,0,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,8,7,0,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl205_ok : checkNarSlice certNarTbl 8939 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 433 0 1 0 0 [0,1,2])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (SB (SW 1412 0 1 0 0 [6,0,1,2,3,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 1412 2 0 0 0 [3,4,6,5,0,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1412 1 2 0 0 [0,1,2,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 8775 1 2 0 0 [2,4,5,3,6,8,7,0,1])))))) (BS 1 (DL 2) (DG 3 1))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8])) (DG 6 0)) (DL 5))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [5,8,6,0,1])) (DG 6 0)) (DL 5))) (DL 2))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1])) (DG 4 0)) (DL 3))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8]))) (DL 5))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 1121 2 0 0 0 [5,8,6,0,1]))) (DL 5))) (DL 2))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1]))) (DL 3))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl206_ok : checkNarSlice certNarTbl 8942 sl206 = true := rfl

private def sl207 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8])) (DG 6 0)) (DL 5)) (DG 3 0)) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [5,8,6,0,1])) (DG 6 0)) (DL 5)) (DG 3 0)) (DL 2))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1])) (DG 4 0)) (DL 3)) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8]))) (DL 5)) (DG 3 0)) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 1121 1 0 0 0 [2,4,3,0,1]))) (DL 5)) (DG 3 0)) (DL 2))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1]))) (DL 3)) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4395 1 0 2 0 [3,4,0,2,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3207 1 0 2 0 [3,4,0,6,7,8]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl207_ok : checkNarSlice certNarTbl 8946 sl207 = true := rfl

private def sl208 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4395 1 0 2 0 [3,4,0,2,6,7,8])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3207 1 0 2 0 [3,4,0,6,7,8])) (DG 2 1)) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4395 1 0 2 0 [3,4,0,2,6,7,8]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3207 1 0 2 0 [3,4,0,6,7,8]))) (DG 2 0)) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4395 1 0 2 0 [3,4,0,2,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3207 1 0 2 0 [3,4,0,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl208_ok : checkNarSlice certNarTbl 8949 sl208 = true := rfl

private def sl209 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 7) (DN (SW 8773 1 0 2 0 [3,5,4,6,0,1,2,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 8777 1 0 2 0 [3,5,4,6,0,1,2,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DN (SW 8773 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DN (SW 8777 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (DN (SW 1432 1 0 0 0 [3,7,6,4,0,2])))) (DG 2 0))))) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 7) (DN (SW 8690 2 1 0 0 [7,8,3,6,5,4,0,2,1]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl209_ok : checkNarSlice certNarTbl 8952 sl209 = true := rfl

private def sl210 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 5968 2 0 1 0 [5,8,6,7,0,2,1,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 8690 2 1 0 0 [7,8,3,6,5,4,0,2,1])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 5968 2 0 1 0 [5,8,6,7,0,2,1,4])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 8773 1 2 0 0 [2,4,5,3,6,8,7,0,1])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DN (SW 8774 1 0 2 0 [2,4,3,5,0,1,7,6,8])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl210_ok : checkNarSlice certNarTbl 8957 sl210 = true := rfl

private def sl211 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (DG 5 0) (BP 2 (DN (SW 8774 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (DN (SW 1932 1 0 0 0 [7,2,4,5,3,6,0,1])))) (DR 6))))) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DR 6) (DN (SW 8682 2 1 0 0 [6,8,7,2,5,4,3,0,1]))) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 8682 2 1 0 0 [6,8,7,2,5,4,3,0,1])) (DG 5 1)) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3380 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5806 1 2 0 0 [3,5,4,8,6,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl211_ok : checkNarSlice certNarTbl 8962 sl211 = true := rfl

private def sl212 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 6150 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 2 0))) (DG 1 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5806 1 2 0 0 [3,5,4,8,6,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 5806 2 1 0 0 [6,8,7,4,3,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,6,7,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl212_ok : checkNarSlice certNarTbl 8966 sl212 = true := rfl

private def sl213 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 6150 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3565 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5806 1 2 0 0 [3,5,4,8,6,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6150 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 0) (SB (SW 1131 1 2 0 0 [0,2,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl213_ok : checkNarSlice certNarTbl 8969 sl213 = true := rfl

private def sl214 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7949 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2854 0 2 1 0 [0,1,3,2,8,7])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7931 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 4126 0 2 1 0 [0,1,3,6,8,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2491 0 2 1 0 [0,3,8,4,5])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 1 0 2 0 [4,0,1,3,7])) (DG 7 0)) (BP 2 (DN (SW 4373 0 2 1 0 [0,1,3,2,8,7,5])) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 4352 1 0 2 0 [4,0,2,1,3,7,8])) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DN (SW 5781 0 1 2 0 [0,1,2,3,4,6,7,8])) (DN (SW 746 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8265 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8283 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 1940 0 1 0 0 [6,0,3,1,2,7,4,5])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 3) (DF 8) (DF 3))
]
private theorem sl214_ok : checkNarSlice certNarTbl 8972 sl214 = true := rfl

private def sl215 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7951 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 2437 0 2 1 0 [0,3,2,8,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2854 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1)) (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2507 0 1 2 0 [0,1,2,3,6])) (DG 6 1)) (BP 2 (DN (SW 5782 0 2 1 0 [0,1,3,2,8,4,6,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4373 0 1 2 0 [0,1,2,3,5,6,7])) (DN (SW 746 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 1844 0 1 0 0 [7,0,3,1,2,6,5])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 1941 0 2 0 0 [4,0,2,1,3,5,6,7])) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl215_ok : checkNarSlice certNarTbl 8973 sl215 = true := rfl

private def sl216 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7292 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7930 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1059 0 1 0 0 [0,6,3,2,7])) (DG 2 1)) (BP 1 (DN (SW 1411 1 0 0 0 [7,4,0,6,2,3])) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl216_ok : checkNarSlice certNarTbl 8974 sl216 = true := rfl

private def sl217 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7945 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 7928 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3090 0 1 2 0 [0,2,3,5,6,8])) (DG 3 1)) (BP 2 (DN (SW 3003 0 1 2 0 [0,1,2,4,5,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2490 0 1 2 0 [0,2,5,6,7])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 3197 0 2 1 0 [0,1,3,2,7,4])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 8279 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1845 0 2 0 0 [4,0,2,1,3,5,6])) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl217_ok : checkNarSlice certNarTbl 8975 sl217 = true := rfl

private def sl218 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7947 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3090 0 1 2 0 [0,2,3,5,6,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1057 0 1 0 0 [0,7,3,2,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl218_ok : checkNarSlice certNarTbl 8976 sl218 = true := rfl

private def sl219 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7946 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4200 0 1 2 0 [0,2,3,4,5,6,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1059 0 1 0 0 [0,6,3,2,7])) (DG 2 1)) (BP 1 (DN (SW 686 1 0 0 0 [7,5,4,6])) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl219_ok : checkNarSlice certNarTbl 8977 sl219 = true := rfl

private def sl220 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7943 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7927 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1447 0 1 0 0 [0,6,3,2,4,7])) (DG 2 1)) (BP 1 (DN (SW 1460 0 1 0 0 [0,6,3,2,7,4])) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7944 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1449 0 1 0 0 [0,7,3,2,5,6])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1448 0 2 0 0 [0,4,2,3,5,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl220_ok : checkNarSlice certNarTbl 8978 sl220 = true := rfl

private def sl221 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 3091 0 2 1 0 [0,3,2,6,8,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4395 0 1 2 0 [0,2,4,5,6,7,8]))) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 4) (DF 2)) (DF 5) (DF 3) (DF 6) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 3091 0 2 1 0 [0,3,2,6,8,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4396 0 1 2 0 [0,2,4,5,6,7,8]))) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 4) (DF 2)) (DF 5) (DF 3) (DF 6) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3091 0 2 1 0 [0,3,2,6,8,7])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4395 0 1 2 0 [0,2,4,5,6,7,8])) (DG 5 1)) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [4,5,7])) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl221_ok : checkNarSlice certNarTbl 8980 sl221 = true := rfl

private def sl222 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3091 0 2 1 0 [0,3,2,6,8,7])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,2,4,5,6,7,8])) (DG 5 1)) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [4,5,7])) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 3091 0 2 1 0 [0,3,2,6,8,7]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4396 0 1 2 0 [0,2,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3208 0 1 2 0 [0,2,4,6,7,8]))) (DG 3 0)))) (DG 1 0)))) (DF 2) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 2)) (DF 5) (DF 3) (DF 6) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3091 0 2 1 0 [0,3,2,6,8,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,2,4,5,6,7,8])) (DG 5 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3208 0 1 2 0 [0,2,4,6,7,8])) (DG 5 1)) (DG 3 0)))) (DG 1 0)))) (DF 2) (SB (SW 159 2 0 0 0 [4,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl222_ok : checkNarSlice certNarTbl 8983 sl222 = true := rfl

private def sl223 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4203 0 1 2 0 [0,2,3,4,5,6,7]))))) (DG 2 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (DG 6 1))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5967 0 1 2 0 [0,1,2,3,4,5,6,8]))))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 201 0 0 0 0 [5,5,0,1])) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4203 0 1 2 0 [0,2,3,4,5,6,7])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 6 1)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5967 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 3 0)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 201 0 0 0 0 [5,5,0,1])) (DF 4) (DF 4))
]
private theorem sl223_ok : checkNarSlice certNarTbl 8986 sl223 = true := rfl

private def sl224 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7282 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7954 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7287 1 2 0 0 [3,4,5,7,8,6,0,1,2])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 8096 2 1 0 0 [5,8,7,6,3,4,0,2,1])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 8 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [3,7])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl224_ok : checkNarSlice certNarTbl 8988 sl224 = true := rfl

private def sl225 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7962 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3331 1 0 2 0 [4,3,5,1,2,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2510 0 2 1 0 [0,2,7,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 4 0)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1057 0 1 0 0 [0,6,2,1,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7279 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 7953 0 2 1 0 [0,2,1,7,8,3,4,6,5])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8056 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (BP 2 (DN (SW 8093 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl225_ok : checkNarSlice certNarTbl 8989 sl225 = true := rfl

private def sl226 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7961 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3592 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1448 0 1 0 0 [0,6,2,1,7,4])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1448 0 2 0 0 [0,3,1,2,4,7])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7963 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DN (SW 2344 0 1 2 0 [0,1,2,5,8])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8063 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1)) (BP 2 (DN (SW 2510 0 1 2 0 [0,1,5,6,8])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 53 1 0 0 0 [7,4])) (DF 5) (DF 8) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl226_ok : checkNarSlice certNarTbl 8991 sl226 = true := rfl

private def sl227 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7288 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DN (SW 7286 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8058 1 0 2 0 [2,4,3,5,0,1,6,8,7])) (DG 5 1)) (BP 2 (DN (SW 8094 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7289 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8060 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 5) (DF 8) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1081 1 0 0 0 [2,7,5,3,6])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 6)) (BP 0 (BS 1 (BP 1 (DN (SW 1476 1 0 0 0 [2,7,5,3,6,0])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 6))))) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl227_ok : checkNarSlice certNarTbl 8993 sl227 = true := rfl

private def sl228 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3091 0 2 1 0 [0,2,1,6,8,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4394 0 1 2 0 [0,1,3,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 169 0 0 0 0 [3,0,1]))) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 1)) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3091 0 2 1 0 [0,2,1,6,8,7])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4394 0 1 2 0 [0,1,3,5,6,7,8])) (DG 7 0)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 169 0 0 0 0 [3,0,1])) (DG 5 0)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 8 0) (DN (SW 4203 1 2 0 0 [4,6,8,7,0,2,3]))) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0))
]
private theorem sl228_ok : checkNarSlice certNarTbl 8995 sl228 = true := rfl

private def sl229 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4203 1 2 0 0 [4,6,8,7,0,2,3])) (DG 3 1)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3202 2 1 0 0 [6,8,7,4,0,3])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 5967 2 1 0 0 [6,8,7,5,4,0,3,1])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 42 0 0 0 0 [0,2])) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0))
]
private theorem sl229_ok : checkNarSlice certNarTbl 8998 sl229 = true := rfl

theorem nar_part17_ok : ∀ i, 8500 ≤ i → i < 9000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 8740
  · 
    by_cases h1 : i < 8609
    · 
      by_cases h2 : i < 8542
      · 
        by_cases h3 : i < 8522
        · 
          by_cases h4 : i < 8509
          · 
            by_cases h5 : i < 8505
            · 
              by_cases h6 : i < 8503
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 8503; omega)
              · 
                by_cases h7 : i < 8504
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 8504; omega)
                · exact (by omega : 8504 = i) ▸ st_8504_ok
            · 
              by_cases h8 : i < 8507
              · 
                by_cases h9 : i < 8506
                · exact (by omega : 8505 = i) ▸ st_8505_ok
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 8507; omega)
              · 
                by_cases h10 : i < 8508
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 8508; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 8509; omega)
          · 
            by_cases h11 : i < 8516
            · 
              by_cases h12 : i < 8512
              · 
                by_cases h13 : i < 8510
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 8510; omega)
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 8512; omega)
              · 
                by_cases h14 : i < 8514
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 8514; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 8516; omega)
            · 
              by_cases h15 : i < 8518
              · 
                by_cases h16 : i < 8517
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 8517; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 8518; omega)
              · 
                by_cases h17 : i < 8521
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 8521; omega)
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 8522; omega)
        · 
          by_cases h18 : i < 8533
          · 
            by_cases h19 : i < 8528
            · 
              by_cases h20 : i < 8524
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 8524; omega)
              · 
                by_cases h21 : i < 8526
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 8526; omega)
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 8528; omega)
            · 
              by_cases h22 : i < 8530
              · 
                by_cases h23 : i < 8529
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 8529; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 8530; omega)
              · 
                by_cases h24 : i < 8532
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 8532; omega)
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 8533; omega)
          · 
            by_cases h25 : i < 8537
            · 
              by_cases h26 : i < 8535
              · 
                by_cases h27 : i < 8534
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 8534; omega)
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 8535; omega)
              · 
                by_cases h28 : i < 8536
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 8536; omega)
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 8537; omega)
            · 
              by_cases h29 : i < 8539
              · 
                by_cases h30 : i < 8538
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 8538; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 8539; omega)
              · 
                by_cases h31 : i < 8540
                · exact (by omega : 8539 = i) ▸ st_8539_ok
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 8542; omega)
      · 
        by_cases h32 : i < 8575
        · 
          by_cases h33 : i < 8558
          · 
            by_cases h34 : i < 8545
            · 
              by_cases h35 : i < 8543
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 8543; omega)
              · 
                by_cases h36 : i < 8544
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 8544; omega)
                · exact (by omega : 8544 = i) ▸ st_8544_ok
            · 
              by_cases h37 : i < 8551
              · 
                by_cases h38 : i < 8548
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 8548; omega)
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 8551; omega)
              · 
                by_cases h39 : i < 8554
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 8554; omega)
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 8558; omega)
          · 
            by_cases h40 : i < 8564
            · 
              by_cases h41 : i < 8562
              · 
                by_cases h42 : i < 8560
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 8560; omega)
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 8562; omega)
              · 
                by_cases h43 : i < 8563
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 8563; omega)
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 8564; omega)
            · 
              by_cases h44 : i < 8569
              · 
                by_cases h45 : i < 8566
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 8566; omega)
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 8569; omega)
              · 
                by_cases h46 : i < 8573
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 8573; omega)
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 8575; omega)
        · 
          by_cases h47 : i < 8591
          · 
            by_cases h48 : i < 8583
            · 
              by_cases h49 : i < 8579
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 8579; omega)
              · 
                by_cases h50 : i < 8582
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 8582; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 8583; omega)
            · 
              by_cases h51 : i < 8587
              · 
                by_cases h52 : i < 8585
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 8585; omega)
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 8587; omega)
              · 
                by_cases h53 : i < 8589
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 8589; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 8591; omega)
          · 
            by_cases h54 : i < 8600
            · 
              by_cases h55 : i < 8595
              · 
                by_cases h56 : i < 8593
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 8593; omega)
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 8595; omega)
              · 
                by_cases h57 : i < 8598
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 8598; omega)
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 8600; omega)
            · 
              by_cases h58 : i < 8604
              · 
                by_cases h59 : i < 8602
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 8602; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 8604; omega)
              · 
                by_cases h60 : i < 8607
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 8607; omega)
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 8609; omega)
    · 
      by_cases h61 : i < 8685
      · 
        by_cases h62 : i < 8639
        · 
          by_cases h63 : i < 8621
          · 
            by_cases h64 : i < 8616
            · 
              by_cases h65 : i < 8611
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 8611; omega)
              · 
                by_cases h66 : i < 8614
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 8614; omega)
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 8616; omega)
            · 
              by_cases h67 : i < 8619
              · 
                by_cases h68 : i < 8618
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 8618; omega)
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 8619; omega)
              · 
                by_cases h69 : i < 8620
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 8620; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 8621; omega)
          · 
            by_cases h70 : i < 8630
            · 
              by_cases h71 : i < 8625
              · 
                by_cases h72 : i < 8623
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 8623; omega)
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 8625; omega)
              · 
                by_cases h73 : i < 8627
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 8627; omega)
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 8630; omega)
            · 
              by_cases h74 : i < 8634
              · 
                by_cases h75 : i < 8632
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 8632; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 8634; omega)
              · 
                by_cases h76 : i < 8636
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 8636; omega)
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 8639; omega)
        · 
          by_cases h77 : i < 8661
          · 
            by_cases h78 : i < 8649
            · 
              by_cases h79 : i < 8643
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 8643; omega)
              · 
                by_cases h80 : i < 8646
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 8646; omega)
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 8649; omega)
            · 
              by_cases h81 : i < 8654
              · 
                by_cases h82 : i < 8651
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 8651; omega)
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 8654; omega)
              · 
                by_cases h83 : i < 8657
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 8657; omega)
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 8661; omega)
          · 
            by_cases h84 : i < 8675
            · 
              by_cases h85 : i < 8669
              · 
                by_cases h86 : i < 8665
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 8665; omega)
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 8669; omega)
              · 
                by_cases h87 : i < 8672
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 8672; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 8675; omega)
            · 
              by_cases h88 : i < 8681
              · 
                by_cases h89 : i < 8678
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 8678; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 8681; omega)
              · 
                by_cases h90 : i < 8683
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 8683; omega)
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 8685; omega)
      · 
        by_cases h91 : i < 8717
        · 
          by_cases h92 : i < 8702
          · 
            by_cases h93 : i < 8691
            · 
              by_cases h94 : i < 8687
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 8687; omega)
              · 
                by_cases h95 : i < 8689
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 8689; omega)
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 8691; omega)
            · 
              by_cases h96 : i < 8696
              · 
                by_cases h97 : i < 8693
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 8693; omega)
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 8696; omega)
              · 
                by_cases h98 : i < 8699
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 8699; omega)
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 8702; omega)
          · 
            by_cases h99 : i < 8713
            · 
              by_cases h100 : i < 8708
              · 
                by_cases h101 : i < 8705
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 8705; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 8708; omega)
              · 
                by_cases h102 : i < 8712
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 8712; omega)
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 8713; omega)
            · 
              by_cases h103 : i < 8715
              · 
                by_cases h104 : i < 8714
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 8714; omega)
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 8715; omega)
              · 
                by_cases h105 : i < 8716
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 8716; omega)
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 8717; omega)
        · 
          by_cases h106 : i < 8729
          · 
            by_cases h107 : i < 8722
            · 
              by_cases h108 : i < 8718
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 8718; omega)
              · 
                by_cases h109 : i < 8720
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 8720; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 8722; omega)
            · 
              by_cases h110 : i < 8726
              · 
                by_cases h111 : i < 8724
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 8724; omega)
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 8726; omega)
              · 
                by_cases h112 : i < 8727
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 8727; omega)
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 8729; omega)
          · 
            by_cases h113 : i < 8734
            · 
              by_cases h114 : i < 8732
              · 
                by_cases h115 : i < 8730
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 8730; omega)
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 8732; omega)
              · 
                by_cases h116 : i < 8733
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 8733; omega)
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 8734; omega)
            · 
              by_cases h117 : i < 8737
              · 
                by_cases h118 : i < 8736
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 8736; omega)
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 8737; omega)
              · 
                by_cases h119 : i < 8738
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 8738; omega)
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 8740; omega)
  · 
    by_cases h120 : i < 8844
    · 
      by_cases h121 : i < 8797
      · 
        by_cases h122 : i < 8774
        · 
          by_cases h123 : i < 8757
          · 
            by_cases h124 : i < 8747
            · 
              by_cases h125 : i < 8741
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 8741; omega)
              · 
                by_cases h126 : i < 8744
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 8744; omega)
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 8747; omega)
            · 
              by_cases h127 : i < 8752
              · 
                by_cases h128 : i < 8750
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 8750; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 8752; omega)
              · 
                by_cases h129 : i < 8754
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 8754; omega)
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 8757; omega)
          · 
            by_cases h130 : i < 8769
            · 
              by_cases h131 : i < 8763
              · 
                by_cases h132 : i < 8760
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 8760; omega)
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 8763; omega)
              · 
                by_cases h133 : i < 8766
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 8766; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 8769; omega)
            · 
              by_cases h134 : i < 8772
              · 
                by_cases h135 : i < 8771
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 8771; omega)
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 8772; omega)
              · 
                by_cases h136 : i < 8773
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 8773; omega)
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 8774; omega)
        · 
          by_cases h137 : i < 8782
          · 
            by_cases h138 : i < 8777
            · 
              by_cases h139 : i < 8775
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 8775; omega)
              · 
                by_cases h140 : i < 8776
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 8776; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 8777; omega)
            · 
              by_cases h141 : i < 8779
              · 
                by_cases h142 : i < 8778
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 8778; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 8779; omega)
              · 
                by_cases h143 : i < 8781
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 8781; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 8782; omega)
          · 
            by_cases h144 : i < 8788
            · 
              by_cases h145 : i < 8785
              · 
                by_cases h146 : i < 8784
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 8784; omega)
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 8785; omega)
              · 
                by_cases h147 : i < 8786
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 8786; omega)
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 8788; omega)
            · 
              by_cases h148 : i < 8793
              · 
                by_cases h149 : i < 8791
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 8791; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 8793; omega)
              · 
                by_cases h150 : i < 8795
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 8795; omega)
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 8797; omega)
      · 
        by_cases h151 : i < 8823
        · 
          by_cases h152 : i < 8809
          · 
            by_cases h153 : i < 8803
            · 
              by_cases h154 : i < 8800
              · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 8800; omega)
              · 
                by_cases h155 : i < 8801
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 8801; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 8803; omega)
            · 
              by_cases h156 : i < 8806
              · 
                by_cases h157 : i < 8805
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 8805; omega)
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 8806; omega)
              · 
                by_cases h158 : i < 8808
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 8808; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 8809; omega)
          · 
            by_cases h159 : i < 8815
            · 
              by_cases h160 : i < 8811
              · 
                by_cases h161 : i < 8810
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 8810; omega)
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 8811; omega)
              · 
                by_cases h162 : i < 8813
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 8813; omega)
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 8815; omega)
            · 
              by_cases h163 : i < 8819
              · 
                by_cases h164 : i < 8817
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 8817; omega)
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 8819; omega)
              · 
                by_cases h165 : i < 8821
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 8821; omega)
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 8823; omega)
        · 
          by_cases h166 : i < 8834
          · 
            by_cases h167 : i < 8830
            · 
              by_cases h168 : i < 8824
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 8824; omega)
              · 
                by_cases h169 : i < 8827
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 8827; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 8830; omega)
            · 
              by_cases h170 : i < 8832
              · 
                by_cases h171 : i < 8831
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 8831; omega)
                · exact (by omega : 8831 = i) ▸ st_8831_ok
              · 
                by_cases h172 : i < 8833
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 8833; omega)
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 8834; omega)
          · 
            by_cases h173 : i < 8839
            · 
              by_cases h174 : i < 8837
              · 
                by_cases h175 : i < 8835
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 8835; omega)
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 8837; omega)
              · 
                by_cases h176 : i < 8838
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 8838; omega)
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 8839; omega)
            · 
              by_cases h177 : i < 8842
              · 
                by_cases h178 : i < 8840
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 8840; omega)
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 8842; omega)
              · 
                by_cases h179 : i < 8843
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 8843; omega)
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 8844; omega)
    · 
      by_cases h180 : i < 8924
      · 
        by_cases h181 : i < 8860
        · 
          by_cases h182 : i < 8851
          · 
            by_cases h183 : i < 8847
            · 
              by_cases h184 : i < 8845
              · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 8845; omega)
              · 
                by_cases h185 : i < 8846
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 8846; omega)
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 8847; omega)
            · 
              by_cases h186 : i < 8849
              · 
                by_cases h187 : i < 8848
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 8848; omega)
                · exact (by omega : 8848 = i) ▸ st_8848_ok
              · 
                by_cases h188 : i < 8850
                · exact (by omega : 8849 = i) ▸ st_8849_ok
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 8851; omega)
          · 
            by_cases h189 : i < 8856
            · 
              by_cases h190 : i < 8854
              · 
                by_cases h191 : i < 8852
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 8852; omega)
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 8854; omega)
              · 
                by_cases h192 : i < 8855
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 8855; omega)
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 8856; omega)
            · 
              by_cases h193 : i < 8858
              · 
                by_cases h194 : i < 8857
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 8857; omega)
                · exact (by omega : 8857 = i) ▸ st_8857_ok
              · 
                by_cases h195 : i < 8859
                · exact (by omega : 8858 = i) ▸ st_8858_ok
                · exact (by omega : 8859 = i) ▸ st_8859_ok
        · 
          by_cases h196 : i < 8888
          · 
            by_cases h197 : i < 8870
            · 
              by_cases h198 : i < 8864
              · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 8864; omega)
              · 
                by_cases h199 : i < 8867
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 8867; omega)
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 8870; omega)
            · 
              by_cases h200 : i < 8878
              · 
                by_cases h201 : i < 8873
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 8873; omega)
                · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 8878; omega)
              · 
                by_cases h202 : i < 8883
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 8883; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 8888; omega)
          · 
            by_cases h203 : i < 8908
            · 
              by_cases h204 : i < 8899
              · 
                by_cases h205 : i < 8893
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 8893; omega)
                · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 8899; omega)
              · 
                by_cases h206 : i < 8904
                · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 8904; omega)
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 8908; omega)
            · 
              by_cases h207 : i < 8918
              · 
                by_cases h208 : i < 8913
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 8913; omega)
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 8918; omega)
              · 
                by_cases h209 : i < 8921
                · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 8921; omega)
                · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 8924; omega)
      · 
        by_cases h210 : i < 8973
        · 
          by_cases h211 : i < 8946
          · 
            by_cases h212 : i < 8933
            · 
              by_cases h213 : i < 8927
              · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 8927; omega)
              · 
                by_cases h214 : i < 8930
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 8930; omega)
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 8933; omega)
            · 
              by_cases h215 : i < 8939
              · 
                by_cases h216 : i < 8936
                · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 8936; omega)
                · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 8939; omega)
              · 
                by_cases h217 : i < 8942
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 8942; omega)
                · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 8946; omega)
          · 
            by_cases h218 : i < 8962
            · 
              by_cases h219 : i < 8952
              · 
                by_cases h220 : i < 8949
                · exact nar_step_of_checkSlice sl207_ok i (by omega) (by change i < 8949; omega)
                · exact nar_step_of_checkSlice sl208_ok i (by omega) (by change i < 8952; omega)
              · 
                by_cases h221 : i < 8957
                · exact nar_step_of_checkSlice sl209_ok i (by omega) (by change i < 8957; omega)
                · exact nar_step_of_checkSlice sl210_ok i (by omega) (by change i < 8962; omega)
            · 
              by_cases h222 : i < 8969
              · 
                by_cases h223 : i < 8966
                · exact nar_step_of_checkSlice sl211_ok i (by omega) (by change i < 8966; omega)
                · exact nar_step_of_checkSlice sl212_ok i (by omega) (by change i < 8969; omega)
              · 
                by_cases h224 : i < 8972
                · exact nar_step_of_checkSlice sl213_ok i (by omega) (by change i < 8972; omega)
                · exact nar_step_of_checkSlice sl214_ok i (by omega) (by change i < 8973; omega)
        · 
          by_cases h225 : i < 8983
          · 
            by_cases h226 : i < 8976
            · 
              by_cases h227 : i < 8974
              · exact nar_step_of_checkSlice sl215_ok i (by omega) (by change i < 8974; omega)
              · 
                by_cases h228 : i < 8975
                · exact nar_step_of_checkSlice sl216_ok i (by omega) (by change i < 8975; omega)
                · exact nar_step_of_checkSlice sl217_ok i (by omega) (by change i < 8976; omega)
            · 
              by_cases h229 : i < 8978
              · 
                by_cases h230 : i < 8977
                · exact nar_step_of_checkSlice sl218_ok i (by omega) (by change i < 8977; omega)
                · exact nar_step_of_checkSlice sl219_ok i (by omega) (by change i < 8978; omega)
              · 
                by_cases h231 : i < 8980
                · exact nar_step_of_checkSlice sl220_ok i (by omega) (by change i < 8980; omega)
                · exact nar_step_of_checkSlice sl221_ok i (by omega) (by change i < 8983; omega)
          · 
            by_cases h232 : i < 8991
            · 
              by_cases h233 : i < 8988
              · 
                by_cases h234 : i < 8986
                · exact nar_step_of_checkSlice sl222_ok i (by omega) (by change i < 8986; omega)
                · exact nar_step_of_checkSlice sl223_ok i (by omega) (by change i < 8988; omega)
              · 
                by_cases h235 : i < 8989
                · exact nar_step_of_checkSlice sl224_ok i (by omega) (by change i < 8989; omega)
                · exact nar_step_of_checkSlice sl225_ok i (by omega) (by change i < 8991; omega)
            · 
              by_cases h236 : i < 8995
              · 
                by_cases h237 : i < 8993
                · exact nar_step_of_checkSlice sl226_ok i (by omega) (by change i < 8993; omega)
                · exact nar_step_of_checkSlice sl227_ok i (by omega) (by change i < 8995; omega)
              · 
                by_cases h238 : i < 8998
                · exact nar_step_of_checkSlice sl228_ok i (by omega) (by change i < 8998; omega)
                · exact nar_step_of_checkSlice sl229_ok i (by omega) (by change i < 9000; omega)

end NarP17

end XYXAvoid
