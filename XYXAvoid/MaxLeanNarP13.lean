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
# Shared Narayana Library Verification Part 13 (states 6500..6999)
-/

@[expose] public section

namespace XYXAvoid

section NarP13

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
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7387 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1085 1 2 0 0 [0,3,1,7,5])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 84 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6884 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7067 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (SB (SW 1483 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1579 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1783 1 0 0 0 [3,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1783 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl0_ok : checkNarSlice certNarTbl 6500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6890 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 4933 1 2 0 0 [3,5,4,8,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4933 1 0 2 0 [3,4,5,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 3816 1 0 2 0 [3,4,5,1,2,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (SB (SW 1783 1 0 0 0 [3,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1580 1 0 0 0 [7,5,4,6,1,2])) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1580 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1565 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3245 2 0 1 0 [6,8,7,3,5,4])) (DG 2 1))) (DG 4 0))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 4 0))) (DR 0)))) (DF 3) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 170 2 0 0 0 [4,3,6])) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 84 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl1_ok : checkNarSlice certNarTbl 6502 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7260 2 0 1 0 [6,7,8,0,2,1,3,5,4]))) (BP 2 (DG 2 1) (DN (SW 5255 1 2 0 0 [3,5,4,6,8,7,1,2])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1134 1 2 0 0 [0,4,1,7,6]))) (BP 2 (DR 1) (DN (SW 768 2 1 0 0 [1,7,0,3])))) (DR 0)) (BP 1 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (SB (SW 1893 1 0 0 0 [7,7,5,4,6,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 5) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7392 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (BP 2 (DG 2 1) (DN (SW 7390 0 2 1 0 [0,2,1,6,8,7,3,4,5])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1134 1 2 0 0 [0,4,1,6,5]))) (BP 2 (DR 1) (DN (SW 160 2 0 0 0 [1,1,7])))) (DR 0)) (BP 1 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)) (SB (SW 1893 1 0 0 0 [7,7,5,4,6,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl2_ok : checkNarSlice certNarTbl 6504 sl2 = true := rfl

private def st_6506 : NState := [(NF [0] [] [] [] 1 4),(NF [0,1,0] [[2,0],[0]] [] [] 3 7),(NF [0,2,0] [[2,0],[2,0]] [] [] 3 7),(NF [1] [] [] [] 1 7),(NF [1,0,1] [[0],[2,0]] [] [] 1 7),(NF [1,2,1] [[0],[2,0]] [] [] 1 7),(NF [2] [] [] [] 7 4),(NF [2,0,2] [[2,0],[2,0]] [] [] 3 7),(NF [2,1,2] [[2,0],[0]] [] [] 3 7)]
private def t1 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7470 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 6365 2 1 0 0 [6,8,7,3,5,4,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3928 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3408 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6365 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3410 1 0 2 0 [4,5,1,2,8,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3452 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3408 1 0 2 0 [4,5,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 3403 1 0 2 0 [4,5,1,2,8,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3450 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))))) (DR 0)))) (DF 2) (SB (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1583 1 0 0 0 [7,5,4,6,1,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 773 0 2 0 0 [3,1,2,4])) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 1565 0 2 0 0 [3,1,2,4,6,7])) (DF 1))
private theorem t1_ok : checkNarTree certNarTbl st_6506 1 t1 = true := rfl
private def t0 : NarTree := FR 0 t1 (DF 0) (SB (SW 1553 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1583 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 0) (DF 0)
private theorem t0_ok : checkNarTree certNarTbl st_6506 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_6506_ok : ∃ st tr, certNarTbl.get 6506 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6506) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl3 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7391 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5216 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1582 0 1 0 0 [6,2,1,7,4,5]))) (BP 1 (DG 1 1) (DN (SW 769 1 0 0 0 [7,4,6,2])))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1479 2 1 0 0 [1,6,7,0,4,3])) (DR 1)) (DG 4 0))) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 769 1 2 0 0 [0,4,1,6])) (DR 1)) (DG 4 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1674 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7393 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1054 1 2 0 0 [0,3,4,1,6]))) (DG 4 0))) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DG 4 1)) (DG 4 0)))))) (DF 0) (DF 0) (DF 0)) (SB (SW 91 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 91 2 0 0 0 [5,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl3_ok : checkNarSlice certNarTbl 6507 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6579 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (DG 6 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (BP 1 (DG 1 1) (DN (SW 1198 1 0 0 0 [3,7,5,4,0,2])))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (DG 4 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 379 2 1 0 0 [1,0,4])) (DR 1)) (DG 5 0))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl4_ok : checkNarSlice certNarTbl 6509 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7397 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 5218 0 2 1 0 [0,2,1,7,8,3,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5218 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3927 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5218 1 0 2 0 [3,4,5,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 3927 1 0 2 0 [3,4,5,1,2,8,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3927 2 0 1 0 [6,7,8,2,1,5,4])) (DG 2 1)) (BP 2 (DN (SW 3449 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (SB (SW 1565 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1565 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1585 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1565 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 6510 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7446 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7409 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7404 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DN (SW 7408 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6633 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5232 1 0 2 0 [4,5,6,0,2,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 7680 0 2 1 0 [0,1,3,2,7,8,4,5,6]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7679 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (BP 2 (DG 3 1) (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 7) (SB (SW 7 0 0 0 0 [7,1])) (DF 7) (DF 7) (SB (SW 1617 0 1 0 0 [0,7,1,3,2,4,6])) (DF 7) (SB (SW 24 0 0 0 0 [7,1])) (DF 7)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1616 0 2 0 0 [0,4,1,2,3,6,5])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 0) (SB (SW 85 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 86 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 6511 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7447 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7405 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 8) (SB (SW 7 0 0 0 0 [7,1])) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 24 0 0 0 0 [7,1])) (DF 8)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1879 0 2 0 0 [0,4,1,2,3,5,6,7])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 0) (SB (SW 7 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 2 0 0 0 [1,6])) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 6512 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7448 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7410 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,6,8]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1618 0 2 0 0 [0,4,1,2,3,7,6])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 8) (SB (SW 7 0 0 0 0 [6,1])) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 24 0 0 0 0 [6,1])) (DF 8)) (DF 0) (SB (SW 7 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 2 0 0 0 [1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7449 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 7) (SB (SW 89 0 0 0 0 [0,1,3])) (DF 7) (DF 7) (DF 8) (DF 7) (SB (SW 90 0 0 0 0 [0,1,3])) (DF 7)) (DF 4) (SB (SW 7 2 0 0 0 [4,6])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 24 2 0 0 0 [4,6])) (DF 4)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 6513 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7451 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 8) (SB (SW 7 0 0 0 0 [7,1])) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 24 0 0 0 0 [7,1])) (DF 8)) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 6515 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7409 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7408 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6633 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5232 1 0 2 0 [4,5,6,0,2,1,3,8])) (DG 6 1)) (BP 2 (DN (SW 7680 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7679 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (BP 2 (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)))))))) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 7)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1619 0 2 0 0 [0,4,1,2,3,5,6])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 0) (SB (SW 85 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 86 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 6516 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)))))))) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 8)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 4 2 0 0 0 [5,7])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 0) (SB (SW 4 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 2 0 0 0 [1,6])) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 6517 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7404 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7408 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6633 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5232 2 0 1 0 [6,7,8,0,3,1,2,5])) (DR 6)) (BP 2 (DN (SW 7679 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7680 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (BP 2 (DN (SW 6389 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)))))))) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1620 0 2 0 0 [0,4,1,2,3,5,7])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 6) (DF 6) (DF 6) (DF 3) (DF 6) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 6)) (DF 0) (SB (SW 85 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 86 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 6518 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 7 0)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 7 0)) (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,6,8])) (DG 7 0)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)))))))) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1179 0 2 0 0 [0,4,1,3,7,6])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 8)) (DF 0) (SB (SW 4 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 2 0 0 0 [1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DR 7)) (BP 2 (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)))))))) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (DG 3 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 687 0 1 0 0 [0,3,4,6])))))))) (DF 7)) (DF 4) (SB (SW 4 2 0 0 0 [4,6])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 38 2 0 0 0 [4,6])) (DF 4)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 6519 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7674 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DR 6)))))))) (DF 6) (DF 6) (DF 6) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (DG 3 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 180 1 0 0 0 [6,4,6,5])))))))) (DF 6)) (DF 4) (SB (SW 58 2 0 0 0 [6,5])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 154 2 0 0 0 [4,6,5])) (DF 4)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7410 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5233 2 0 1 0 [7,8,0,3,1,2,4,5])) (DR 7)) (BP 2 (DN (SW 7673 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DR 7)))))))) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 7)) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 6521 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)))))))) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 8)) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7405 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5233 2 0 1 0 [6,7,0,3,1,2,4,5])) (DR 6)) (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)))))))) (DF 6) (DF 6) (DF 6) (DF 3) (DF 6) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 6)) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 6523 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7675 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0)))))))) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 8)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7452 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7407 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 1881 0 2 0 0 [0,4,1,2,3,5,6,7])) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 6525 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7453 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5235 1 0 2 0 [4,5,0,1,3,7,6,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 4) (DF 7) (DF 4) (DF 4) (SB (SW 1178 0 2 0 0 [0,4,1,2,3,6])) (DF 4) (DF 7) (DF 4)) (DF 3) (SB (SW 24 0 0 0 0 [6,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7454 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7455 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (SB (SW 24 0 0 0 0 [6,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 6527 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))))) (SB (SW 1630 0 1 0 0 [0,7,1,3,2,4,6])) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 8) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))))) (DF 6) (DF 3) (SB (SW 24 0 0 0 0 [6,1])) (DF 3) (SB (SW 7 0 0 0 0 [6,1])) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3]))) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 6530 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7458 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 8 0)) (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 6) (SB (SW 7 0 0 0 0 [6,1])) (DF 6) (DF 6) (DF 8) (DF 6) (SB (SW 24 0 0 0 0 [6,1])) (DF 6)) (DF 3) (SB (SW 7 2 0 0 0 [3,6])) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 24 2 0 0 0 [3,6])) (DF 3)) (DF 0) (SB (SW 7 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 6533 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)))))))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1])))))))) (DF 6)) (DF 3) (SB (SW 4 2 0 0 0 [3,6])) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 38 2 0 0 0 [3,6])) (DF 3)) (DF 0) (SB (SW 7 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))))))) (DF 6) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 8) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0))))))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1])))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 6535 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 5)) (DG 6 1)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DR 5)) (BP 2 (DN (SW 7674 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5)))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 5) (DG 1 0)) (BP 0 (DR 5) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [5,0,5,1])))))))) (DF 5)) (DF 3) (SB (SW 58 2 0 0 0 [6,5])) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 154 2 0 0 0 [3,6,5])) (DF 3)) (DF 0) (SB (SW 7 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7408 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6633 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5232 1 0 2 0 [4,5,6,0,2,1,3,8])) (DG 6 1)) (BP 2 (DN (SW 7680 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 7679 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (BP 2 (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7))) (DR 4)))))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 4)) (DF 0) (SB (SW 189 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 181 1 0 0 0 [2,2,0,3])) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 6538 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DR 4)))))) (DF 6) (DF 8) (DF 6) (DF 3) (DF 8) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 4)) (DF 0) (SB (SW 4 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 2 0 0 0 [1,6])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 7 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 7 0)) (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,6,8])) (DG 7 0))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 4)) (DF 7) (DF 8) (DF 7) (DF 3) (DF 8) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 7)) (DF 0) (SB (SW 4 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 2 0 0 0 [1,6])) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 6540 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 7)) (BP 2 (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7))) (DR 4)))))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (DG 3 0) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (DN (SW 687 0 1 0 0 [0,3,4,6])) (DR 4))))))) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DR 5)) (BP 2 (DN (SW 180 2 0 0 0 [4,5,4,6])) (DR 5)))))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 4))) (DF 4)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0)))))) (DF 6) (DF 8) (DF 6) (DF 3) (DF 8) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 5)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 6542 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7407 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)))))) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5235 1 0 2 0 [4,5,0,1,3,7,6,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 7) (DF 4)) (DF 3) (SB (SW 24 0 0 0 0 [6,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8]))) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)))))) (SB (SW 1184 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 8) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 6544 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 5 0)))))) (DF 6) (DF 3) (SB (SW 24 0 0 0 0 [6,1])) (DF 3) (SB (SW 7 0 0 0 0 [6,1])) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3]))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)) (DG 5 0)))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 6547 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6))) (DR 3)))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3))))))) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 3)) (DF 0) (SB (SW 4 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DR 3)))))) (DF 6) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 8) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)))))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DR 3) (DN (SW 180 2 0 0 0 [3,4,3,6]))) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 6550 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3)))))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 5)) (BP 2 (DN (SW 7674 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5))) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DR 3)) (BP 2 (DN (SW 687 0 2 0 0 [0,2,3,5])) (DR 3))))))) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (DR 5) (DG 1 0)) (BP 0 (DR 5) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [5,0,5,1])) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 6) (DF 3))) (DF 5)) (DF 0) (SB (SW 4 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,2])) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 6552 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7459 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 88 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 6263 2 0 1 0 [8,6,7,1,2,5,3,4])) (DG 5 1)) (DG 5 0)) (DG 4 0))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 4 0)))))) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7461 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 3 0))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 51 2 0 0 0 [4,6])) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0)) (DF 4) (SB (SW 88 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4))
]
private theorem sl28_ok : checkNarSlice certNarTbl 6554 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 7463 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 4) (SB (SW 88 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5251 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 5 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (SB (SW 51 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 51 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5252 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 179 1 0 0 0 [6,4,5])) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5253 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 5 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (SB (SW 179 1 0 0 0 [6,4,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 51 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl29_ok : checkNarSlice certNarTbl 6557 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))))) (SB (SW 1631 0 1 0 0 [0,7,1,3,2,4,6])) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 1185 0 2 0 0 [0,4,2,3,5,7])) (DF 2) (DF 8) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 6561 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))) (DG 2 0)))))) (DF 6)) (DF 3) (DF 2) (SB (SW 38 2 0 0 0 [3,6])) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))) (DG 2 0)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 6564 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DR 3) (DN (SW 180 2 0 0 0 [3,4,3,6]))) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6))) (DR 3)) (DG 2 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)) (DG 2 0)))))) (DF 5)) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 6566 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0))))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)) (DG 2 0)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DR 3)) (DG 2 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)) (DG 2 0))))))) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 2 (BP 2 (DR 3) (DN (SW 180 2 0 0 0 [3,4,3,6]))) (DL 3))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 6569 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 996 0 1 0 0 [0,1,2,4,5])) (DN (SW 300 0 2 0 0 [0,1,3]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 300 0 1 0 0 [0,1,2])) (DN (SW 300 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3579 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 826 0 1 0 0 [7,1,2,4,6])) (DF 3) (DF 3) (DF 7) (SB (SW 92 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 1664 2 0 0 0 [5,7,0,4,3,1,2])) (DF 2) (DF 2) (DF 4) (SB (SW 92 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1665 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 664 0 2 0 0 [0,1,3,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 300 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 92 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1188 0 2 0 0 [0,4,1,3,5,7])) (DF 2) (DF 2) (DF 4) (SB (SW 92 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 6571 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 664 0 2 0 0 [0,1,3,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 300 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 329 0 2 0 0 [4,3,7])) (DF 2) (DF 2) (DF 4) (SB (SW 92 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (SB (SW 92 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 664 0 1 0 0 [0,1,2,4]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 92 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 92 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (BP 2 (DN (SW 4630 1 0 2 0 [4,3,5,1,7,6,8])) (DG 5 1))) (DR 2)) (DG 3 1)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DR 2)) (DG 3 1)) (BS 1 (BP 1 (DG 3 0) (DR 2)) (BP 1 (DG 3 0) (DR 2)))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 88 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2))
]
private theorem sl35_ok : checkNarSlice certNarTbl 6573 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 3 1)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 3 1)) (BS 1 (BP 1 (DG 4 0) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7674 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DR 6))) (DR 2)))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (BP 1 (DG 4 0) (DR 2)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 2))))))) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 2) (DG 1 0)) (BP 0 (DR 2) (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 0 0 0 0 [2,0,2,1])) (DR 4)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 0) (SB (SW 58 1 0 0 0 [2,1])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 154 1 0 0 0 [0,2,1])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 218 0 1 0 0 [1,5]))) (DL 6)) (BS 2 (DG 8 1) (DL 6))) (DL 4)) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1198 0 2 0 0 [0,4,1,3,5,7])) (DF 2) (DF 4) (DF 2)) (SB (SW 844 0 1 0 0 [0,6,1,2,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 6576 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 7 0)) (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 7 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 1118 1 2 0 0 [3,4,5,6,8])) (DG 8 0))) (DG 4 0))) (DG 1 0)))) (DF 5) (SB (SW 855 1 0 0 0 [3,5,4,6,1])) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 4 0)) (BP 1 (DN (SW 50 0 0 0 0 [6,1])) (DG 4 0))) (DG 1 0))))) (DF 5) (DF 8) (DF 5)) (DF 2) (SB (SW 855 0 2 0 0 [0,2,1,3,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 50 2 0 0 0 [3,6])) (DR 3))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3))) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 855 2 1 0 0 [4,5,6,0,2])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DG 5 0))) (DR 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 6578 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DL 4)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 253 1 0 0 0 [4,5,1]))) (DG 6 0))) (DL 4)) (DG 1 0)))) (SB (SW 1198 0 1 0 0 [0,7,1,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 379 2 0 0 0 [5,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 6579 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 5232 0 2 1 0 [0,2,1,5,6,8,7,4])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 7680 2 1 0 0 [5,8,7,6,3,4,0,2,1])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 8 0) (DG 4 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 8 0) (DG 4 1)) (BP 2 (DN (SW 7679 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 4 1)))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 8 0) (DR 5)) (BP 2 (DN (SW 6389 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DR 5)))))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 1364 0 1 0 0 [0,5,2,1,6,4]))) (BP 1 (DG 4 0) (DN (SW 71 1 0 0 0 [6,3,4]))))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2]))) (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2])))))))) (DF 5)) (DF 3) (SB (SW 4 2 0 0 0 [3,7])) (DF 3) (DF 3) (SB (SW 4 2 0 0 0 [3,7])) (DF 3) (SB (SW 38 2 0 0 0 [3,7])) (DF 3)) (DF 0) (SB (SW 4 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 4 2 0 0 0 [1,7])) (DF 0) (SB (SW 38 2 0 0 0 [1,7])) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 6580 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (DG 4 0)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 8 0) (DR 5)) (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)))))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (BP 1 (DG 4 0) (DN (SW 176 1 0 0 0 [6,4,3]))))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2])))))))) (DF 5)) (DF 3) (SB (SW 4 2 0 0 0 [3,7])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 38 2 0 0 0 [3,7])) (DF 3)) (DF 0) (SB (SW 7 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 4 2 0 0 0 [1,7])) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 6581 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4792 2 0 1 0 [6,7,8,0,2,1,5,4])) (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0))))))) (DF 6) (DF 2) (SB (SW 86 0 0 0 0 [0,6,2])) (DF 2) (SB (SW 91 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5]))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 6582 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5225 0 2 1 0 [0,2,1,6,8,7,4,5])) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (SB (SW 1634 0 1 0 0 [0,6,2,1,3,7,5])) (DF 2) (SB (SW 86 0 0 0 0 [0,6,2])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 4 0)) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,7,8]))) (DG 2 0))))))) (DF 6) (DF 2) (SB (SW 24 1 0 0 0 [7,4])) (DF 2) (SB (SW 7 1 0 0 0 [7,4])) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,7,7,3,5]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4))
]
private theorem sl42_ok : checkNarSlice certNarTbl 6583 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 3 0)) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0))))))) (DF 5) (DF 2) (SB (SW 24 1 0 0 0 [6,3])) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (BP 1 (DG 4 0) (DN (SW 176 1 0 0 0 [6,4,3]))))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2]))))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8])) (DR 6)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 6585 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 4 0)) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,7,8])) (DR 6)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,7,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4))
]
private theorem sl44_ok : checkNarSlice certNarTbl 6587 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 3 0)) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0))))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (BP 1 (DG 4 0) (DN (SW 176 1 0 0 0 [6,4,3]))))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2])))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 6589 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5232 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1)) (BP 2 (DN (SW 7680 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 7679 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DR 7)) (BP 2 (DN (SW 6389 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DR 7))) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 1364 0 2 0 0 [0,3,1,2,4,6])) (DG 2 1)) (BP 2 (DN (SW 71 2 0 0 0 [4,5,6])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DR 5)) (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DR 5))))))) (DF 3)) (DF 6) (DF 7) (DF 6) (DF 2) (DF 7) (DF 2) (SB (SW 209 1 0 0 0 [3,3,7,5,6])) (DF 6)) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (SB (SW 38 1 0 0 0 [0,4])) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 6590 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 5233 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0))) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 176 2 0 0 0 [4,5,6])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DG 5 0))))))) (DF 3)) (DF 6) (DF 8) (DF 6) (DF 2) (DF 8) (DF 2) (SB (SW 209 1 0 0 0 [3,3,7,5,6])) (DF 6)) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (SB (SW 38 1 0 0 0 [0,4])) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 6591 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2157 1 2 0 0 [3,5,4,7])) (DG 2 1)) (BP 2 (DN (SW 1964 2 1 0 0 [8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1972 1 2 0 0 [3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4032 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1)) (BP 2 (DN (SW 5397 1 0 2 0 [3,4,5,1,2,6,8,7])) (DG 5 1))) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4065 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 5 1))) (DR 3)))))) (DF 2) (SB (SW 1917 1 0 0 0 [3,7,5,4,0,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1773 1 0 0 0 [3,7,5,4,6,1,2])) (DR 3)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 1) (SB (SW 1199 0 2 0 0 [0,3,1,2,4,7])) (DF 1) (DF 3) (DF 3)) (DF 0) (SB (SW 71 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (SB (SW 107 1 0 0 0 [0,2,0])) (DF 0) (SB (SW 1758 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 6592 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 5233 0 1 2 0 [0,1,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 176 2 0 0 0 [4,5,6]))) (DG 2 0))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 71 0 0 0 0 [3,0,1]))) (DG 2 0)))))) (DF 3)) (SB (SW 1663 0 1 0 0 [0,2,1,3,7,5,6])) (DF 2) (SB (SW 38 1 0 0 0 [7,5])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 209 1 0 0 0 [3,3,7,5,6]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4792 2 0 1 0 [6,7,8,0,2,1,5,4])) (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (DR 3)))))) (DF 6) (DF 2) (SB (SW 86 0 0 0 0 [0,6,2])) (DF 2) (SB (SW 91 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [3,7,5,4,0,6,1,2]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 6593 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5225 0 2 1 0 [0,2,1,6,8,7,4,5])) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1743 0 2 0 0 [0,3,1,2,4,5,6])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (SB (SW 1184 0 1 0 0 [0,6,2,1,3,5])) (DF 2) (SB (SW 86 0 0 0 0 [0,6,2])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [3,7,5,4,0,6,1,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (DG 4 0)))))) (DF 6) (DF 2) (SB (SW 38 1 0 0 0 [7,4])) (DF 2) (SB (SW 4 1 0 0 0 [7,4])) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [7,7,5,3,0,6,1,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 4))
]
private theorem sl50_ok : checkNarSlice certNarTbl 6595 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3]))) (DG 2 0)) (DG 3 0)))))) (DF 5) (DF 2) (SB (SW 38 1 0 0 0 [6,3])) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DN (SW 176 1 0 0 0 [6,4,3])) (DG 1 1)))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 71 0 0 0 0 [5,0,2])) (DG 3 0)))))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [4,3,6])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5233 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [4,5,6])) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DG 5 0)) (DG 2 0)))))) (DF 3)) (DF 2) (DF 2) (SB (SW 209 1 0 0 0 [3,3,7,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 6597 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DR 6)) (DG 2 0)) (DR 3)))))) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [3,7,5,4,0,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,5,6])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [3,7,5,4,0,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl52_ok : checkNarSlice certNarTbl 6599 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DR 6)) (DG 2 0)) (DG 4 0)))))) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [7,7,5,3,0,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0)) (DG 3 0)))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DN (SW 176 1 0 0 0 [6,4,3])) (DG 1 1)))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 71 0 0 0 0 [5,0,2])) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 6601 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 8 0)) (BP 2 (DG 5 1) (DN (SW 5233 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 8 0)) (BP 2 (DG 5 1) (DN (SW 7673 1 0 2 0 [2,4,3,5,0,1,7,6,8])))) (DR 2)))))) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 3) (DG 6 0)) (BP 2 (DR 3) (DN (SW 176 2 0 0 0 [3,5,6]))))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 3) (DG 6 0)) (BP 2 (DR 3) (DN (SW 71 0 0 0 0 [2,0,1])))))))) (DF 2)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0)) (DF 8) (SB (SW 4 1 0 0 0 [7,4])) (DF 5) (DF 5) (DF 8) (DF 8) (SB (SW 38 1 0 0 0 [7,4])) (DF 5))
]
private theorem sl54_ok : checkNarSlice certNarTbl 6603 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5232 2 1 0 0 [6,8,7,2,5,4,3,1])) (DR 6)) (BP 2 (DN (SW 7679 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DR 6))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 7680 1 0 2 0 [2,4,3,5,0,1,6,8,7])) (DR 6)) (BP 2 (DN (SW 6389 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DR 6))) (DR 2)))))) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 1364 2 0 0 0 [4,3,6,5,2,1])) (DR 4)) (BP 2 (DN (SW 71 2 0 0 0 [3,4,6])) (DR 4)))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 71 0 0 0 0 [2,0,1])) (DR 4)) (BP 2 (DN (SW 71 0 0 0 0 [2,0,1])) (DR 4))))))) (DF 2)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 209 1 0 0 0 [2,2,7,4,5])) (DF 5))
]
private theorem sl55_ok : checkNarSlice certNarTbl 6604 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 0)) (BP 2 (DN (SW 5233 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 6 0))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7673 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 8 0))) (DR 2)))))) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 6 0) (DG 4 0)) (BP 2 (DN (SW 176 2 0 0 0 [3,5,6])) (DG 4 0)))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 71 0 0 0 0 [2,0,1])) (DG 5 0))))))) (DF 2)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (SB (SW 209 1 0 0 0 [2,2,7,4,5])) (DF 5))
]
private theorem sl56_ok : checkNarSlice certNarTbl 6605 sl56 = true := rfl

private def st_6606 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [1] [] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 1 7),(NF [1,2,1] [[0],[2,0]] [] [] 1 7),(NF [2] [] [] [] 7 4),(NF [2,0,2] [[2,0],[0]] [] [] 3 7),(NF [2,1,2] [[2,0],[0]] [] [] 3 7)]
private def t4 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7471 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (BP 2 (DN (SW 3413 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3415 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3406 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3409 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3415 1 0 2 0 [4,5,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 3406 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3409 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3372 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3404 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3455 2 0 1 0 [7,8,2,1,5,4])) (DG 2 1)))))))) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1584 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2))
private theorem t4_ok : checkNarTree certNarTbl st_6606 3 t4 = true := rfl
private def t3 : NarTree := FR 1 t4 (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 0 2 0 0 [3,4,6,7])) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 201 0 0 0 0 [3,3,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1)
private theorem t3_ok : checkNarTree certNarTbl st_6606 1 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private def t2 : NarTree := FR 0 t3 (DF 0) (DF 7) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,7,6])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 201 1 0 0 0 [0,0,4,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [0,4])) (DF 0))) (DF 0) (SB (SW 1553 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t2_ok : checkNarTree certNarTbl st_6606 0 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private theorem st_6606_ok : ∃ st tr, certNarTbl.get 6606 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6606) (tr := t2) rfl (checkNarRoot_of rfl t2_ok)

private def st_6607 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,1] [[2,0]] [] [] 7 7),(NF [1,2,1] [[0],[2,0]] [] [] 7 7),(NF [2] [] [0] [] 4 4),(NF [2,0,2] [[2,0],[0]] [] [] 7 7),(NF [2,1,2] [[2,0],[0]] [] [] 7 7)]
private def t6 : NarTree := (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2146 0 2 1 0 [0,2,1,4])) (DG 2 1)) (BP 2 (DN (SW 2511 2 1 0 0 [6,8,7,4,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1)) (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3212 2 1 0 0 [6,8,7,4,3,1])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3584 0 2 1 0 [0,2,1,7,8,3,5])) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 651 2 1 0 0 [6,8,5,4])) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2520 2 1 0 0 [6,8,7,4,3])) (DG 2 1))) (DG 4 0)))))) (DF 2) (SB (SW 1547 1 0 0 0 [7,5,4,3,6,1])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 662 1 0 0 0 [7,4,3,1])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 175 1 0 0 0 [0,4,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,4,1,7,6])) (DF 0))
private theorem t6_ok : checkNarTree certNarTbl st_6607 2 t6 = true := rfl
private def t5 : NarTree := FR 1 t6 (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 0 2 0 0 [3,4,6,7])) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 201 0 0 0 0 [3,3,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 53 2 0 0 0 [1,3])) (DF 0))) (DF 1) (DF 4) (DF 1)
private theorem t5_ok : checkNarTree certNarTbl st_6607 0 t5 = true := checkNarTree_freeze_fast_of rfl t6_ok rfl
private theorem st_6607_ok : ∃ st tr, certNarTbl.get 6607 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6607) (tr := t5) rfl (checkNarRoot_of rfl t5_ok)

private def st_6608 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[0]] [] [] 3 7),(NF [0,2,0] [[0],[2,0]] [] [] 3 7),(NF [1] [] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 3 7),(NF [1,2,1] [[0],[2,0]] [] [] 3 7),(NF [2] [] [] [] 7 4),(NF [2,0,2] [[2,0],[0]] [] [] 7 4),(NF [2,1,2] [[2,0],[0]] [] [] 7 4)]
private def t9 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7472 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (BP 2 (DN (SW 6361 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3591 1 0 2 0 [3,4,5,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 3584 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3585 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3584 0 2 1 0 [0,2,1,7,8,4,5])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3585 0 2 1 0 [0,2,1,7,8,4,5])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3372 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3404 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3455 2 0 1 0 [7,8,2,1,5,4])) (DG 2 1)))))))) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2))
private theorem t9_ok : checkNarTree certNarTbl st_6608 3 t9 = true := rfl
private def t8 : NarTree := FR 1 t9 (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 0 2 0 0 [3,4,6,7])) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 201 0 0 0 0 [3,3,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1)
private theorem t8_ok : checkNarTree certNarTbl st_6608 1 t8 = true := checkNarTree_freeze_fast_of rfl t9_ok rfl
private def t7 : NarTree := FR 0 t8 (DF 0) (DF 7) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,7,6])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 201 1 0 0 0 [0,0,4,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [0,4])) (DF 0))) (DF 0) (SB (SW 1553 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t7_ok : checkNarTree certNarTbl st_6608 0 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private theorem st_6608_ok : ∃ st tr, certNarTbl.get 6608 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6608) (tr := t7) rfl (checkNarRoot_of rfl t7_ok)

private def st_6609 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[0]] [] [] 3 7),(NF [0,2,0] [[0],[2,0]] [] [] 3 7),(NF [1] [] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 3 7),(NF [1,2,1] [[0],[2,0]] [] [] 3 7),(NF [2] [] [0] [] 4 4),(NF [2,0,2] [[2,0],[0]] [] [] 3 7),(NF [2,1,2] [[2,0],[0]] [] [] 3 7)]
private def t12 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7471 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (BP 2 (DN (SW 7466 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3591 1 0 2 0 [3,4,5,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 3584 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3585 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3584 0 2 1 0 [0,2,1,7,8,4,5])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3585 0 2 1 0 [0,2,1,7,8,4,5])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3372 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3404 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3455 2 0 1 0 [7,8,2,1,5,4])) (DG 2 1)))))))) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1584 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2))
private theorem t12_ok : checkNarTree certNarTbl st_6609 3 t12 = true := rfl
private def t11 : NarTree := FR 1 t12 (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 0 2 0 0 [3,4,6,7])) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 201 0 0 0 0 [3,3,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1)
private theorem t11_ok : checkNarTree certNarTbl st_6609 1 t11 = true := checkNarTree_freeze_fast_of rfl t12_ok rfl
private def t10 : NarTree := FR 0 t11 (DF 0) (DF 7) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,7,6])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 201 1 0 0 0 [0,0,4,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [0,4])) (DF 0))) (DF 0) (SB (SW 1553 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t10_ok : checkNarTree certNarTbl st_6609 0 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private theorem st_6609_ok : ∃ st tr, certNarTbl.get 6609 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6609) (tr := t10) rfl (checkNarRoot_of rfl t10_ok)

private def st_6610 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[0]] [] [] 3 7),(NF [0,2,0] [[0],[2,0]] [] [] 3 7),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,1] [[2,0]] [] [] 7 7),(NF [1,2,1] [[0],[2,0]] [] [] 7 7),(NF [2] [] [0] [] 4 4),(NF [2,0,2] [[2,0],[0]] [] [] 3 7),(NF [2,1,2] [[2,0],[0]] [] [] 3 7)]
private def t14 : NarTree := (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5258 0 2 1 0 [0,2,1,7,8,3,5,4])) (DG 2 1)) (BP 2 (DN (SW 2511 2 1 0 0 [6,8,7,4,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1)) (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3212 2 1 0 0 [6,8,7,4,3,1])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3584 0 2 1 0 [0,2,1,7,8,3,5])) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 651 2 1 0 0 [6,8,5,4])) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2520 2 1 0 0 [6,8,7,4,3])) (DG 2 1))) (DG 4 0)))))) (DF 2) (SB (SW 1547 1 0 0 0 [7,5,4,3,6,1])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1584 0 1 0 0 [6,2,1,7,3,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 175 1 0 0 0 [0,4,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,4,1,7,6])) (DF 0))
private theorem t14_ok : checkNarTree certNarTbl st_6610 2 t14 = true := rfl
private def t13 : NarTree := FR 1 t14 (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 0 2 0 0 [3,4,6,7])) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 201 0 0 0 0 [3,3,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 53 2 0 0 0 [1,3])) (DF 0))) (DF 1) (DF 4) (DF 1)
private theorem t13_ok : checkNarTree certNarTbl st_6610 0 t13 = true := checkNarTree_freeze_fast_of rfl t14_ok rfl
private theorem st_6610_ok : ∃ st tr, certNarTbl.get 6610 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6610) (tr := t13) rfl (checkNarRoot_of rfl t13_ok)

private def sl57 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3590 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1351 1 2 0 0 [0,3,4,1,7,6]))) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 2)))) (DF 0)) (SB (SW 845 0 1 0 0 [0,6,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 846 0 2 0 0 [0,3,2,4,7])) (DF 1) (DF 3) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 6611 sl57 = true := rfl

private def st_6612 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[0]] [] [] 7 7),(NF [0,2,0] [[0],[2,0]] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,1] [[2,0]] [] [] 7 7),(NF [1,2,1] [[0],[2,0]] [] [] 7 7),(NF [2] [] [0] [] 4 4),(NF [2,0,2] [[2,0],[0]] [] [] 1 7),(NF [2,1,2] [[2,0],[0]] [] [] 1 7)]
private def t16 : NarTree := (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2917 0 2 1 0 [0,2,1,8,5,4])) (DG 2 1)) (BP 2 (DN (SW 2511 2 1 0 0 [6,8,7,4,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1)) (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3212 2 1 0 0 [6,8,7,4,3,1])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3591 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3584 0 2 1 0 [0,2,1,7,8,3,5])) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 651 2 1 0 0 [6,8,5,4])) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2520 2 1 0 0 [6,8,7,4,3])) (DG 2 1))) (DG 4 0)))))) (DF 2) (SB (SW 1547 1 0 0 0 [7,5,4,3,6,1])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 132 1 0 0 0 [7,7,4])) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 175 1 0 0 0 [0,4,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 1550 1 2 0 0 [0,2,3,4,7,6])) (DF 0))
private theorem t16_ok : checkNarTree certNarTbl st_6612 2 t16 = true := rfl
private def t15 : NarTree := FR 1 t16 (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 0 2 0 0 [3,4,6,7])) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 201 0 0 0 0 [3,3,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 53 2 0 0 0 [1,3])) (DF 0))) (DF 1) (DF 4) (DF 1)
private theorem t15_ok : checkNarTree certNarTbl st_6612 0 t15 = true := checkNarTree_freeze_fast_of rfl t16_ok rfl
private theorem st_6612_ok : ∃ st tr, certNarTbl.get 6612 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6612) (tr := t15) rfl (checkNarRoot_of rfl t15_ok)

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4066 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4066 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3375 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1596 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1596 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7467 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1479 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1367 0 2 0 0 [3,3,1,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 6613 sl58 = true := rfl

private def st_6615 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[2,0]] [] [] 3 7),(NF [0,2,0] [[0],[2,0]] [] [] 3 7),(NF [1] [] [] [] 7 4),(NF [1,0,1] [[2,0],[0]] [] [] 3 4),(NF [1,2,1] [[2,0],[2,0]] [] [] 3 4),(NF [2] [] [] [] 7 4),(NF [2,0,2] [[2,0],[0]] [] [] 3 7),(NF [2,1,2] [[2,0],[2,0]] [] [] 3 7)]
private def t18 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7470 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 6365 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6365 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 4687 1 2 0 0 [3,5,4,8,7,0,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3505 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3592 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3408 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3408 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3403 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3450 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 1553 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1583 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1583 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t18_ok : checkNarTree certNarTbl st_6615 1 t18 = true := rfl
private def t17 : NarTree := FR 0 t18 (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,3,4,1])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 53 1 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 53 2 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (SB (SW 1565 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t17_ok : checkNarTree certNarTbl st_6615 0 t17 = true := checkNarTree_freeze_fast_of rfl t18_ok rfl
private theorem st_6615_ok : ∃ st tr, certNarTbl.get 6615 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6615) (tr := t17) rfl (checkNarRoot_of rfl t17_ok)

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3755 1 0 2 0 [3,4,5,0,1,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4968 1 0 2 0 [3,4,5,0,1,2,6,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 2 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 5233 0 1 2 0 [0,1,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 6) (DF 1) (DF 5) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 176 2 0 0 0 [4,5,6]))) (DG 2 0))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 71 0 0 0 0 [3,0,1]))) (DG 2 0))))))) (SB (SW 1215 0 1 0 0 [0,2,1,7,3,6])) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,5]))) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [5,4,7]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 6616 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3563 1 2 0 0 [3,5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1743 0 2 0 0 [0,3,1,2,4,5,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 1215 0 1 0 0 [0,2,1,7,3,5])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5233 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 6) (DF 1) (DF 5) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [4,5,6])) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DG 5 0)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 6619 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8])) (DR 6)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,5,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3563 2 1 0 0 [6,8,7,5,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,7,8])) (DR 6)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [0,6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 1185 0 2 0 0 [0,3,1,2,5,7])) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])))
]
private theorem sl61_ok : checkNarSlice certNarTbl 6621 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 176 1 0 0 0 [6,4,3]))) (DG 1 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2]))) (DG 1 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1216 0 2 0 0 [0,1,2,3,4,6])) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5233 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [4,5,6])) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DG 5 0)) (DG 2 0)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 6624 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 5 0)) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 5454 2 1 0 0 [6,8,7,3,5,4,0,2]))))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 6626 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2905 0 1 2 0 [0,1,3,4,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5456 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1782 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 6918 1 2 0 0 [3,5,4,6,8,7,0,1,2]))) (DG 2 0))) (DG 1 0))))) (SB (SW 1605 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1605 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3564 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3378 1 2 0 0 [5,4,8,7,1,2])) (DN (SW 6641 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6641 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6507 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1686 1 2 0 0 [2,0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1055 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 6629 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 6 0)) (BP 2 (DG 4 1) (DG 6 0))) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 4 1) (DG 6 0))) (DG 2 0)) (DL 1))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 605 1 2 0 0 [1,3,4,7]))) (BP 2 (DG 4 1) (DN (SW 1329 1 2 0 0 [1,3,4,5,7,8])))) (DG 3 0)) (DL 1)) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 4 1) (DN (SW 1329 1 2 0 0 [1,3,4,5,7,8])))) (DG 3 0)) (DL 1))))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (SB (SW 1752 1 2 0 0 [0,1,2,3,4,6,7])) (DF 0)) (SB (SW 98 1 0 0 0 [6,1,3])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1994 0 1 2 0 [2,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4786 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7671 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 6 0)) (DR 4)) (DL 4))))) (DF 6) (DF 6) (DF 6) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DN (SW 1225 0 1 0 0 [0,7,3,2,4,6])) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 842 0 1 0 0 [0,7,2,4,6])) (DR 4)) (DL 4)))))) (DF 3) (DF 6) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DN (SW 1224 0 2 0 0 [0,4,1,2,3,5])) (DR 5)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1192 0 2 0 0 [0,4,1,2,3,5])) (DR 5)) (DL 5))))) (DF 5) (DF 5) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 5))) (DF 2) (DF 4) (DF 4)) (DF 1) (SB (SW 127 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 1) (DF 1) (SB (SW 1364 1 2 0 0 [2,0,3,4,1,6])) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 6632 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6577 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 8 1) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (DG 3 0) (BS 1 (BP 1 (DN (SW 844 0 1 0 0 [0,6,1,2,7])) (DR 7)) (DG 2 0)))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3580 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 1227 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1891 0 2 0 0 [0,4,1,2,3,5,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1344 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 4197 2 1 0 0 [5,8,7,6,3,4,1]))) (DG 4 0))) (DG 2 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 2 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 1 0 0 0 [1,0])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (SB (SW 2 1 0 0 0 [3,6])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl66_ok : checkNarSlice certNarTbl 6634 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DL 3))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3356 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3382 1 2 0 0 [5,4,8,7,1,2]))) (DG 5 0))) (DL 3))))) (DF 6) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (SB (SW 0 1 0 0 0 [0,2])) (SB (SW 1319 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 41 1 0 0 0 [2,0])) (SB (SW 0 1 0 0 0 [0,2])) (SB (SW 22 1 0 0 0 [0,2])) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 6637 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5418 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 7641 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5259 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4071 1 0 2 0 [3,4,5,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 7639 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5415 1 2 0 0 [3,5,4,8,7,0,1,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 1759 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1771 1 0 0 0 [7,7,5,4,6,1,2])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 7) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1337 1 2 0 0 [0,0,3,4,1,7])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [0,4,3])) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 1) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1))
]
private theorem sl68_ok : checkNarSlice certNarTbl 6638 sl68 = true := rfl

private def st_6639 : NState := [(NF [0] [] [] [] 1 7),(NF [0,1,0] [[],[2,0]] [] [] 3 7),(NF [0,2,0] [[],[2,0]] [] [] 3 7),(NF [1] [] [] [] 3 1),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2] [] [] [] 3 1),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t20 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1993 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2249 1 0 2 0 [4,5,1,7])) (DG 2 1)) (BP 2 (DN (SW 2147 1 2 0 0 [3,5,4,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2147 2 1 0 0 [6,8,7,4])) (DG 2 1)) (BP 2 (DN (SW 4778 1 2 0 0 [3,5,4,8,7,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1989 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2081 1 0 2 0 [4,5,7])) (DG 2 1)) (BP 2 (DN (SW 2227 1 2 0 0 [5,4,7,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2227 2 1 0 0 [8,7,4,2])) (DG 2 1)) (BP 2 (DN (SW 3366 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 1406 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (DG 1 0)) (BS 1 (DL 7) (BP 1 (DN (SW 389 1 0 0 0 [7,4,2])) (DG 1 1)))) (BP 0 (BS 1 (DL 7) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1406 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 2 0)) (BS 2 (DL 4) (BP 2 (DN (SW 389 2 0 0 0 [4,6,1])) (DG 2 1)))) (BP 0 (BS 2 (DL 4) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t20_ok : checkNarTree certNarTbl st_6639 1 t20 = true := rfl
private def t19 : NarTree := FR 0 t20 (SB (SW 1334 1 2 0 0 [2,0,3,4,1,7])) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 498 1 2 0 0 [3,4,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 12 1 0 0 0 [0,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))) (DF 1) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)
private theorem t19_ok : checkNarTree certNarTbl st_6639 0 t19 = true := checkNarTree_freeze_fast_of rfl t20_ok rfl
private theorem st_6639_ok : ∃ st tr, certNarTbl.get 6639 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6639) (tr := t19) rfl (checkNarRoot_of rfl t19_ok)

private def sl69 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7155 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7153 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5117 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))))) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1764 1 2 0 0 [0,0,3,4,1,7,6])) (DR 1))) (BS 2 (DL 1) (BP 2 (DN (SW 1782 1 2 0 0 [0,0,3,4,1,7,6])) (DR 1)))) (DL 2)))) (DF 0)) (DF 2) (SB (SW 1763 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7440 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6611 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [3,7,5,6,1,2]))) (BP 1 (DG 1 1) (DN (SW 845 1 0 0 0 [3,7,4,6,2])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 1894 0 2 0 0 [3,3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 4) (DF 1) (DF 1) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 6640 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3379 1 2 0 0 [5,4,8,7,1,2]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 91 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 91 2 0 0 0 [5,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 4) (DF 1) (DF 0) (DF 0) (DF 4) (DF 1) (DF 1) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 6642 sl70 = true := rfl

private def st_6643 : NState := [(NF [0] [] [] [] 1 7),(NF [0,1,0] [[0],[2,0]] [] [] 3 7),(NF [0,2,0] [[0],[2,0]] [] [] 3 7),(NF [1] [] [] [] 3 1),(NF [1,0,1] [[2,0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2] [] [] [] 3 1),(NF [2,0,2] [[2,0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t22 : NarTree := (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2249 1 0 2 0 [4,5,1,7])) (DG 2 1)) (BP 2 (DN (SW 2147 1 2 0 0 [3,5,4,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2147 2 1 0 0 [6,8,7,4])) (DG 2 1)) (BP 2 (DN (SW 4778 1 2 0 0 [3,5,4,8,7,0,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2666 1 2 0 0 [3,5,4,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2081 1 0 2 0 [4,5,7])) (DG 2 1)) (BP 2 (DN (SW 2227 1 2 0 0 [5,4,7,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2227 2 1 0 0 [8,7,4,2])) (DG 2 1)) (BP 2 (DN (SW 3366 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2592 1 2 0 0 [5,4,7,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 1) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1561 1 2 0 0 [0,3,4,1,7,6])) (DR 1))) (DR 0))))) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 375 1 2 0 0 [0,4,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0))))) (DF 0)) (DF 2) (SB (SW 1543 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 389 1 0 0 0 [7,4,2])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 2) (DF 0))) (DF 2) (DF 2) (DF 2))
private theorem t22_ok : checkNarTree certNarTbl st_6643 2 t22 = true := rfl
private def t21 : NarTree := FR 1 t22 (DF 1) (SB (SW 1543 2 0 0 0 [4,7,6,3,2,1])) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 389 2 0 0 0 [4,6,1])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))) (DF 1) (DF 1) (DF 1)
private theorem t21_ok : checkNarTree certNarTbl st_6643 0 t21 = true := checkNarTree_freeze_fast_of rfl t22_ok rfl
private theorem st_6643_ok : ∃ st tr, certNarTbl.get 6643 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6643) (tr := t21) rfl (checkNarRoot_of rfl t21_ok)

private def st_6644 : NState := [(NF [0] [] [] [] 1 7),(NF [0,1,0] [[0],[2,0]] [] [] 3 7),(NF [0,2,0] [[0],[2,0]] [] [] 3 7),(NF [1] [] [] [] 7 4),(NF [1,0,1] [[2,0],[0]] [] [] 3 7),(NF [1,2,1] [[2,0],[2,0]] [] [] 3 7),(NF [2] [] [0] [] 4 4),(NF [2,0,2] [[2,0],[0]] [] [] 3 7),(NF [2,1,2] [[2,0],[2,0]] [] [] 3 7)]
private def t24 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7470 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 6365 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6365 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 5256 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3505 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3928 2 0 1 0 [6,7,8,2,1,5,4])) (DG 2 1)) (BP 2 (DN (SW 3408 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3408 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 3403 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3450 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 1553 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1583 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1583 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t24_ok : checkNarTree certNarTbl st_6644 1 t24 = true := rfl
private def t23 : NarTree := FR 0 t24 (DF 1) (DF 4) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,3,4,1])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 53 1 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 53 2 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 1) (SB (SW 1565 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t23_ok : checkNarTree certNarTbl st_6644 0 t23 = true := checkNarTree_freeze_fast_of rfl t24_ok rfl
private theorem st_6644_ok : ∃ st tr, certNarTbl.get 6644 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6644) (tr := t23) rfl (checkNarRoot_of rfl t23_ok)

private def sl71 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5107 1 2 0 0 [3,5,4,8,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7160 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 3866 1 0 2 0 [3,4,5,1,2,8,7])))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))))) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1766 1 2 0 0 [0,0,3,4,1,7,6])) (DN (SW 178 2 0 0 0 [5,1,6])))) (DR 0)) (DL 2)))) (DF 0)) (DF 2) (SB (SW 924 1 0 0 0 [7,5,4,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1459 0 1 0 0 [6,2,1,7,4,5])) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1429 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3379 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0))))) (SB (SW 91 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 91 2 0 0 0 [5,1,6])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7468 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1583 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1583 2 0 0 0 [4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1483 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 6645 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4799 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (SB (SW 1228 0 1 0 0 [0,6,2,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1228 0 2 0 0 [0,3,1,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1353 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 348 1 2 0 0 [0,4,6])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6511 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 6488 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6482 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DN (SW 6485 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6394 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6405 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 4724 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 7) (SB (SW 127 0 0 0 0 [7,0,1])) (DF 7) (DF 7) (DF 7) (DF 7) (SB (SW 82 0 0 0 0 [7,0,1]))) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,2,3])))
]
private theorem sl72_ok : checkNarSlice certNarTbl 6648 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6512 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 6526 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6483 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DN (SW 6486 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6395 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6404 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4708 0 2 1 0 [0,1,3,2,7,8,4,5])) (DN (SW 4725 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (SB (SW 1879 0 1 0 0 [7,0,3,1,2,4,5,6])) (DF 8) (SB (SW 127 0 0 0 0 [7,0,1])) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [7,0,1]))) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,2,3])))
]
private theorem sl73_ok : checkNarSlice certNarTbl 6650 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6513 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 6527 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6489 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DN (SW 6491 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6396 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6406 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 7 1)) (BS 2 (BP 2 (DN (SW 4708 0 2 1 0 [0,1,3,2,6,8,4,5])) (DN (SW 4725 0 1 2 0 [0,1,2,3,4,5,6,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (SB (SW 1616 0 1 0 0 [6,0,3,1,2,7,4])) (DF 8) (SB (SW 127 0 0 0 0 [6,0,1])) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [6,0,1]))) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,2,3])))
]
private theorem sl74_ok : checkNarSlice certNarTbl 6651 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6514 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 6457 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6416 1 2 0 0 [4,5,6,7,8,0,2,3,1])) (DN (SW 6445 1 2 0 0 [4,5,6,7,8,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4746 0 1 2 0 [0,2,3,4,5,6,7,8])) (DN (SW 6407 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4707 0 2 1 0 [0,1,3,2,7,8,4,6])) (DN (SW 6437 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 7) (SB (SW 1262 0 1 0 0 [0,1,3,2,4,6])) (DF 7) (DF 7) (DF 7) (DF 7) (SB (SW 1263 0 1 0 0 [0,1,3,2,4,6]))) (DF 4) (DF 4) (SB (SW 127 2 0 0 0 [4,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 2 0 0 0 [4,5,6]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3])))
]
private theorem sl75_ok : checkNarSlice certNarTbl 6652 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6515 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 6528 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6529 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 6554 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6398 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4709 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4709 0 2 1 0 [0,1,3,2,7,8,4,5])) (DN (SW 6439 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (SB (SW 1618 0 1 0 0 [7,0,3,1,2,6,5])) (DF 8) (SB (SW 127 0 0 0 0 [7,0,1])) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [7,0,1]))) (SB (SW 1617 0 2 0 0 [4,0,2,1,3,5,7])) (DF 5) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 1761 1 2 0 0 [0,3,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 828 1 2 0 0 [0,3,4,1,6])))
]
private theorem sl76_ok : checkNarSlice certNarTbl 6653 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6488 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6485 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6403 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4724 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 7) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 7) (DF 3) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6526 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6486 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6404 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4725 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (DL 4))) (DL 0))) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl77_ok : checkNarSlice certNarTbl 6654 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6482 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6485 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6405 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 4724 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DL 6))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8)) (DF 6) (DF 6) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 3) (DF 6) (DF 3) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6527 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6491 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6406 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 7 1)) (BS 2 (BP 2 (DN (SW 4725 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl78_ok : checkNarSlice certNarTbl 6656 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6457 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6445 1 2 0 0 [4,5,6,7,8,0,2,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6407 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6437 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 7) (SB (SW 1263 0 1 0 0 [0,1,3,2,4,6])) (DF 3) (DF 7) (DF 3) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6416 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6445 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4707 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 6437 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (DL 6))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 6) (DF 6) (SB (SW 82 1 0 0 0 [6,4,5])) (DF 3) (DF 6) (DF 3) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl79_ok : checkNarSlice certNarTbl 6658 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6489 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6491 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4708 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4725 0 2 1 0 [0,1,3,2,7,8,4,5])) (DG 3 1)) (DL 7))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 7) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 7) (DF 3) (DF 7) (DF 7)) (SB (SW 1619 0 2 0 0 [4,0,2,1,3,6,5])) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6528 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6554 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4709 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6439 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (SB (SW 1620 0 2 0 0 [4,0,2,1,3,5,7])) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl80_ok : checkNarSlice certNarTbl 6660 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6483 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6486 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4708 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 4725 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (DL 6))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 6) (DF 6) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 3) (DF 6) (DF 3) (DF 6) (DF 6)) (SB (SW 4 2 0 0 0 [5,7])) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6529 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6554 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4709 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (DG 7 1)) (BS 2 (BP 2 (DN (SW 6439 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (SB (SW 1179 0 2 0 0 [4,0,2,3,6,7])) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl81_ok : checkNarSlice certNarTbl 6662 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6516 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6484 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6399 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6426 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7)) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 163 2 0 0 0 [1,5,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6517 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 327 1 2 0 0 [4,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,7,3]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,7,3]))) (BP 2 (DG 3 1) (DG 8 0)))) (DL 4))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,2,3])))
]
private theorem sl82_ok : checkNarSlice certNarTbl 6664 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6518 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6490 1 0 2 0 [4,5,0,2,1,3,6,8,7]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6400 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6424 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6)) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 163 2 0 0 0 [1,4,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6519 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3542 0 2 1 0 [0,1,3,2,8,7,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,6,3]))) (DG 7 1)) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,6,3]))) (BP 2 (DG 3 1) (DG 8 0)))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,2,3])))
]
private theorem sl83_ok : checkNarSlice certNarTbl 6666 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6520 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 327 1 2 0 0 [4,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,8]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,8]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7)) (DF 4) (DF 4) (SB (SW 131 2 0 0 0 [4,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 91 2 0 0 0 [4,5,6]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6521 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 1 0 0 [6,8,7]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,8]))) (DL 6)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 1 0 0 [6,8,7]))) (DL 6))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 904 0 2 0 0 [0,2,4,6,5])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 906 0 2 0 0 [0,2,4,6,5]))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6)) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3])))
]
private theorem sl84_ok : checkNarSlice certNarTbl 6668 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6522 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6545 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6401 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6427 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DL 7))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7)) (SB (SW 1621 0 2 0 0 [4,0,2,1,3,5,6])) (DF 5) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 196 2 0 0 0 [5,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,3,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6523 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2661 0 2 1 0 [0,1,3,2,8,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,7,3]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,7,3]))) (BP 2 (DG 3 1) (DG 8 0)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8)) (SB (SW 1180 0 2 0 0 [4,0,2,3,5,7])) (DF 5) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 985 2 1 0 0 [1,6,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1027 1 2 0 0 [0,3,4,1,6])))
]
private theorem sl85_ok : checkNarSlice certNarTbl 6670 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6524 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6544 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6425 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6)) (SB (SW 39 2 0 0 0 [5,7])) (DF 5) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 196 2 0 0 0 [4,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,3,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6525 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3542 0 2 1 0 [0,1,3,2,8,7,4]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,6,3]))) (DG 7 1)) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,6,3]))) (BP 2 (DG 3 1) (DG 8 0)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (SB (SW 450 0 2 0 0 [2,3,6])) (DF 5) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 0) (DF 0) (SB (SW 985 2 1 0 0 [1,6,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1028 1 2 0 0 [0,3,1,5,6])))
]
private theorem sl86_ok : checkNarSlice certNarTbl 6672 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6341 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6344 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6352 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6356 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1617 0 1 0 0 [0,7,1,3,2,4,6])) (DN (SW 1178 0 1 0 0 [0,7,1,3,2,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1211 1 0 0 0 [4,6,5,0,7,3])) (DN (SW 688 0 1 0 0 [0,3,2,6]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6333 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6337 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6339 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 6349 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DL 6))) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1616 0 1 0 0 [0,6,1,3,2,4,7])) (DN (SW 1880 0 1 0 0 [0,6,1,3,2,4,7,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1181 1 0 0 0 [4,7,5,0,6,3])) (DN (SW 815 0 1 0 0 [0,6,3,2,5]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl87_ok : checkNarSlice certNarTbl 6674 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6342 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6345 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6354 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6357 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DL 7))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1618 0 1 0 0 [0,7,1,3,2,5,6])) (DN (SW 1178 0 1 0 0 [0,7,1,3,2,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 814 0 1 0 0 [0,7,3,2,5])) (DN (SW 688 0 1 0 0 [0,3,2,6]))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 1586 0 2 0 0 [4,0,2,1,3,5,6])) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl88_ok : checkNarSlice certNarTbl 6676 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6334 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6338 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6340 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 6350 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DL 6))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1879 0 1 0 0 [0,6,1,3,2,7,4,5])) (DN (SW 1881 0 1 0 0 [0,6,1,3,2,7,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 814 0 1 0 0 [0,6,3,2,5])) (DN (SW 815 0 1 0 0 [0,6,3,2,4]))) (DL 7))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 1881 0 2 0 0 [4,0,2,1,3,5,6,7])) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl89_ok : checkNarSlice certNarTbl 6677 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6534 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 6411 2 0 1 0 [6,8,7,0,1,2,3,5,4]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 6411 1 2 0 0 [3,4,5,6,8,7,0,2,1])) (DN (SW 6413 2 0 1 0 [6,8,7,0,1,2,3,5,4]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6411 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6413 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 6413 1 2 0 0 [3,4,5,6,8,7,0,2,1])) (DN (SW 6444 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DL 3))) (DL 0))) (DF 6) (DF 6) (SB (SW 127 0 0 0 0 [6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 82 0 0 0 0 [6,0,1]))) (DF 3) (DF 3) (SB (SW 127 2 0 0 0 [3,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 82 2 0 0 0 [3,4,6]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,1,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6411 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 6413 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DG 5 1)) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6413 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 6444 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6))) (DL 3))) (DL 0))) (DF 6) (DF 6) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7))
]
private theorem sl90_ok : checkNarSlice certNarTbl 6678 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6535 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 327 1 2 0 0 [3,5,8]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,8,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,8,7]))) (DL 6))) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 3) (DF 3) (SB (SW 131 2 0 0 0 [3,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 91 2 0 0 0 [3,4,6]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,1,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,8])) (DR 5)) (DL 5)) (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,8])) (DR 5)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 457 1 2 0 0 [4,7,8])) (DR 5)) (DL 5)) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,8,6])) (DR 5)) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5))
]
private theorem sl91_ok : checkNarSlice certNarTbl 6680 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4746 2 0 1 0 [5,6,7,0,1,2,3,4])) (DR 5)) (DL 5)) (BS 2 (BP 2 (DN (SW 6407 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4707 2 1 0 0 [5,8,7,6,3,4,0,2])) (DR 5)) (DL 5)) (BS 2 (BP 2 (DN (SW 6437 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5)) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [5,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 6538 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 5)) (BS 2 (BP 2 (DR 5) (DN (SW 336 2 1 0 0 [5,8,7]))) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 336 2 0 0 0 [5,8,6]))) (DL 5)) (BS 2 (BP 2 (DR 5) (DN (SW 336 2 0 0 0 [5,8,6]))) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 904 0 2 0 0 [0,2,3,6,5])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 906 0 2 0 0 [0,2,3,6,5]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,1,2]))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl92_ok : checkNarSlice certNarTbl 6682 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6397 2 0 1 0 [5,8,6,7,0,1,2,4,3])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 6408 2 0 1 0 [5,8,6,7,0,1,2,4,3])) (DG 4 1)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6409 2 1 0 0 [5,8,7,6,4,3,0,2,1])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 6438 2 0 1 0 [5,8,6,7,0,1,2,4,3])) (DG 4 1)) (DL 5))) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (SB (SW 4 2 0 0 0 [4,6])) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [5,0,1])) (DF 4) (DF 5) (DF 4) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6485 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4724 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (DF 7) (DF 6)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6486 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4725 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 6) (DF 8) (DF 6) (DF 3) (DF 8) (DF 3) (DF 8) (DF 6)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl93_ok : checkNarSlice certNarTbl 6684 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6491 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4725 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 7) (DF 8) (DF 7) (DF 3) (DF 8) (DF 3) (DF 8) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6445 1 2 0 0 [4,5,6,7,8,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6437 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (DF 7) (DF 6)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6554 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6439 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 8) (DF 6) (DF 3) (DF 8) (DF 3) (DF 8) (DF 6)) (DF 5) (DF 5) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6484 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6426 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DL 7)) (DG 2 1)) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl94_ok : checkNarSlice certNarTbl 6687 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6490 1 0 2 0 [4,5,0,2,1,3,6,8,7]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6424 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6)) (DG 2 1)) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6545 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6427 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DL 7)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6544 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6425 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl95_ok : checkNarSlice certNarTbl 6691 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6344 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6356 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1178 0 1 0 0 [0,7,1,3,2,6])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 688 0 1 0 0 [0,3,2,6])) (DG 2 1)) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6337 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6349 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1880 0 1 0 0 [0,6,1,3,2,4,7,5])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 815 0 1 0 0 [0,6,3,2,5])) (DG 2 1)) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 8) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6345 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6357 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DL 7)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1178 0 1 0 0 [0,7,1,3,2,6])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 688 0 1 0 0 [0,3,2,6])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl96_ok : checkNarSlice certNarTbl 6694 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6338 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6350 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1881 0 1 0 0 [0,6,1,3,2,7,4,5])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 815 0 1 0 0 [0,6,3,2,4])) (DG 2 1)) (DL 7))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6413 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DG 5 1)) (DL 6)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6444 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6)) (DG 2 1)) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 3) (DF 5) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6407 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6437 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5)) (DL 5)) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6408 2 0 1 0 [5,8,6,7,0,1,2,4,3])) (DG 4 1)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6438 2 0 1 0 [5,8,6,7,0,1,2,4,3])) (DG 4 1)) (DL 5)) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4))
]
private theorem sl97_ok : checkNarSlice certNarTbl 6697 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6]))) (BP 2 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 4 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))) (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))))))))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 504 1 0 0 0 [7,5,3]))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6539 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6421 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 196 1 0 0 0 [2,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,2,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6540 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,7,3]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 196 1 0 0 0 [2,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 247 2 1 0 0 [1,6,2])))
]
private theorem sl98_ok : checkNarSlice certNarTbl 6701 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6541 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [8,6,3]))) (DG 7 1))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 8) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 8)) (DF 0) (DF 0) (SB (SW 196 1 0 0 0 [2,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 247 2 1 0 0 [1,6,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6542 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 1 0 0 [0,2,5]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6543 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 1 0 0 0 [5,4,2]))) (DG 6 0))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (SB (SW 1003 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1003 1 2 0 0 [0,3,4,1,6])))
]
private theorem sl99_ok : checkNarSlice certNarTbl 6704 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6343 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6355 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 6 0))) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1620 0 1 0 0 [0,7,1,3,2,4,6]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 597 0 1 0 0 [7,3,2,4]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6335 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6346 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1)) (DL 6))) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1619 0 1 0 0 [0,6,1,3,2,7,4]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 607 0 1 0 0 [6,3,7,5]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (DN (SW 687 0 1 0 0 [0,3,4,7]))))) (DL 0))))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1110 1 2 0 0 [0,4,3,5,1])))
]
private theorem sl100_ok : checkNarSlice certNarTbl 6707 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 1))))) (DL 0))) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 0) (DN (SW 71 1 0 0 0 [0,1,2]))) (DG 5 1))))))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1892 0 1 0 0 [0,6,1,2,3,7,4,5]))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4760 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 6428 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)))) (DL 3))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 88 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 183 0 0 0 0 [0,6,6,1]))) (DL 3))) (DL 0)))) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6550 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,8,7]))) (DG 5 0))) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2])))
]
private theorem sl101_ok : checkNarSlice certNarTbl 6710 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 6553 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 336 2 0 0 0 [5,8,6]))) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2]))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6336 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6347 1 2 0 0 [4,6,5,7,8,0,2,3,1])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1180 0 1 0 0 [0,7,1,2,4,6])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 670 1 0 0 0 [4,6,5,3])) (DG 2 1)) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1621 0 2 0 0 [0,4,1,2,3,6,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 804 2 0 0 0 [6,5,7,0,2])) (DG 3 1)) (DL 5))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,7,8])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [6,8,7])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DL 3))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 869 0 2 0 0 [0,3,5,4,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl102_ok : checkNarSlice certNarTbl 6713 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6571 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 3545 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 3545 0 2 1 0 [0,1,3,2,7,8,5])) (DN (SW 3549 0 1 2 0 [0,1,2,3,4,5,8]))) (DL 7))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 4 0 0 0 0 [0,3])) (DF 7) (DF 3) (DF 3) (SB (SW 1326 1 0 0 0 [4,6,5,7,2,1])) (DF 7) (DF 7) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 1286 2 0 0 0 [5,7,4,3,2,1])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 1606 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6292 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4656 2 0 1 0 [7,8,0,3,1,2,6,5]))) (DL 7))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 1326 1 0 0 0 [4,6,5,7,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 1438 0 2 0 0 [4,2,1,3,5,7])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 1607 1 2 0 0 [0,2,3,4,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [2,0])))
]
private theorem sl103_ok : checkNarSlice certNarTbl 6716 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6283 2 1 0 0 [6,8,7,4,5,0,3,2,1]))) (DL 6)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4655 2 0 1 0 [6,7,8,0,3,1,2,5]))) (DL 6))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 589 2 0 0 0 [5,7,4,3])) (DF 4) (DF 4) (DF 2)) (SB (SW 1286 1 0 0 0 [7,5,6,2,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 1611 1 2 0 0 [0,2,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6572 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 3546 0 2 1 0 [0,1,3,2,7,8,5])) (DG 3 1)) (DL 7))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 92 0 0 0 0 [0,7,1])) (DN (SW 92 0 0 0 0 [0,7,1]))) (DL 4)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 948 2 0 0 0 [5,7,4,3,1])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl104_ok : checkNarSlice certNarTbl 6718 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6573 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 3546 0 2 1 0 [0,1,3,2,6,7,5])) (DG 3 1)) (DL 6))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 92 0 0 0 0 [0,6,1])) (DN (SW 92 0 0 0 0 [0,6,1]))) (DL 4)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 607 2 0 0 0 [5,7,4,3])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 545 2 0 0 0 [6,8,7,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 8 0) (DN (SW 545 2 0 0 0 [6,8,7,1]))) (DL 6))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 189 0 0 0 0 [0,6,6,1])) (DF 6) (DF 7) (DF 6) (DF 8) (DF 6) (DF 6) (DF 7)) (SB (SW 4 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (SB (SW 894 2 0 0 0 [4,7,6,3,1])) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (SB (SW 108 2 0 0 0 [4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [1,0])))
]
private theorem sl105_ok : checkNarSlice certNarTbl 6720 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,7,8])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,7,8])) (DG 5 1)) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [6,8,7])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [6,8,7])) (DG 5 1)) (DL 6))))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 869 0 2 0 0 [0,3,5,4,7])) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,3])) (DG 4 1)))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 7) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 8) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4656 2 0 1 0 [7,8,0,3,1,2,6,5]))) (DL 7)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 907 1 0 0 0 [4,5,7,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4655 2 0 1 0 [6,7,8,0,3,1,2,5]))) (DL 6)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 907 1 0 0 0 [4,5,6,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl106_ok : checkNarSlice certNarTbl 6722 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4762 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 6558 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4729 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 88 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,6])))) (BS 2 (DL 4) (BP 2 (DN (SW 172 2 0 0 0 [5,4,7])) (DN (SW 51 2 0 0 0 [5,6]))))) (DL 0)))) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6558 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 51 1 0 0 0 [3,5])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 1 0 0 0 [3,5])) (DG 2 1)))) (DL 0)))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 51 2 0 0 0 [5,6])) (DR 4))) (BS 2 (DL 4) (BP 2 (DN (SW 51 2 0 0 0 [5,6])) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl107_ok : checkNarSlice certNarTbl 6726 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 7 0)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1541 1 2 0 0 [2,0,1,5,6,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2)) (SB (SW 198 0 0 0 0 [0,6,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1119 1 2 0 0 [2,0,1,6,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3475 1 2 0 0 [4,6,5,0,2,3,1]))) (DG 6 0))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 589 1 0 0 0 [4,6,7,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (SB (SW 1438 0 2 0 0 [4,2,1,3,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1703 1 2 0 0 [2,0,3,4,1,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 19 1 0 0 0 [2,0])))
]
private theorem sl108_ok : checkNarSlice certNarTbl 6728 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6465 1 0 2 0 [4,5,6,0,2,1,3,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 2 0 1 0 [7,8,0,3,1,2,4,6,5]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1162 1 2 0 0 [2,0,3,4,1,6]))))))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4662 1 0 2 0 [4,0,2,1,3,6,8,7])) (DG 3 1)) (DL 6))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 607 2 0 0 0 [5,7,4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 992 0 1 0 0 [6,3,7,7,5])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3480 1 2 0 0 [4,6,7,8,0,2,1])) (DG 3 1)) (DG 6 0))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 189 0 0 0 0 [0,7,7,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 1247 0 2 0 0 [0,4,1,3,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6291 1 0 2 0 [4,5,0,2,1,3,6,8,7])) (DG 3 1)) (DL 6))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 1247 0 2 0 0 [0,4,1,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 189 0 0 0 0 [0,6,6,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl109_ok : checkNarSlice certNarTbl 6731 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 7 0)) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1401 1 2 0 0 [0,2,1,5,6,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6391 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 176 2 0 0 0 [1,5,6]))) (DL 1))))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6390 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5])))
]
private theorem sl110_ok : checkNarSlice certNarTbl 6735 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 176 2 0 0 0 [1,4,6]))) (DL 1))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 198 0 0 0 0 [0,6,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DN (SW 2838 1 0 2 0 [3,4,5,1,6,8]))))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (SB (SW 1053 0 2 0 0 [3,4,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 66 2 0 0 0 [6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DN (SW 545 2 0 0 0 [6,8,7,1]))) (DG 5 0))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 39 1 0 0 0 [3,5])) (DF 5) (DF 7) (DF 5) (DF 8) (DF 5) (DF 5) (DF 7)) (SB (SW 894 2 0 0 0 [4,7,6,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 108 2 0 0 0 [4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 19 1 0 0 0 [1,0])))
]
private theorem sl111_ok : checkNarSlice certNarTbl 6739 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6574 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 92 0 0 0 0 [0,7,1])) (DG 2 1)) (DL 4)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 92 0 0 0 0 [0,4,1])) (DG 3 1)) (DL 5)) (DG 2 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 6557 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 6452 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 2 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 88 0 0 0 0 [0,5,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 183 0 0 0 0 [0,5,5,1])) (DG 2 1)))) (DL 0)))) (DF 4)) (DF 2) (SB (SW 55 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,7,8])) (DG 5 1)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [6,8,7])) (DG 5 1)) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 869 0 2 0 0 [0,3,5,4,7])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl112_ok : checkNarSlice certNarTbl 6742 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3506 1 2 0 0 [4,6,5,7,8,0,1])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 189 0 0 0 0 [0,7,7,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 189 0 0 0 0 [0,4,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 545 2 0 0 0 [6,8,7,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 8 0) (DN (SW 545 2 0 0 0 [6,8,7,1]))) (DL 6)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 189 0 0 0 0 [0,6,6,1])) (DF 6) (DF 7) (DF 5) (DF 8) (DF 5) (DF 6) (DF 7)) (DF 2) (SB (SW 894 2 0 0 0 [4,7,6,3,1])) (DF 2) (DF 2) (DF 2) (DF 3) (SB (SW 1678 0 2 0 0 [0,3,1,5,4,6,7])) (DF 2)) (DF 0) (DF 0) (SB (SW 108 2 0 0 0 [4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 198 0 0 0 0 [0,6,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])))
]
private theorem sl113_ok : checkNarSlice certNarTbl 6745 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 198 0 0 0 0 [0,7,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 198 0 0 0 0 [0,6,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (SB (SW 198 0 0 0 0 [0,6,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])))
]
private theorem sl114_ok : checkNarSlice certNarTbl 6748 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 198 0 0 0 0 [0,7,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (SB (SW 198 0 0 0 0 [0,4,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1130 1 2 0 0 [0,3,2,4,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7676 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7677 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 6392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5442 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl115_ok : checkNarSlice certNarTbl 6751 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 545 1 0 0 0 [2,4,3,1]))) (DL 6))) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 108 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DL 0))))) (SB (SW 144 1 0 0 0 [2,5,4])) (DF 6) (DF 7) (DF 6) (DF 8) (DF 6) (DF 6) (DF 7)) (SB (SW 85 2 0 0 0 [3,4,6])) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4707 1 0 2 0 [2,4,3,5,0,1,6,7])) (DG 5 1)) (DL 6)) (DR 2)) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6437 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DG 5 1)) (DL 6)) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 6576 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 1 0 0 0 [2,4,3]))) (DG 5 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 1076 1 2 0 0 [0,2,1,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1077 1 2 0 0 [0,2,1,3,4]))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 1091 1 2 0 0 [3,4,5,6,8]))))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (DL 4) (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5]))))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3))
]
private theorem sl116_ok : checkNarSlice certNarTbl 6756 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 287 2 1 0 0 [6,7,4]))) (BP 2 (DG 3 1) (DN (SW 743 2 1 0 0 [6,8,7,4])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 49 1 0 0 0 [6,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 1 2 0 0 [3,5,8])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 1 2 0 0 [3,5,8])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [6,7,1])) (DG 5 1)) (BP 2 (DN (SW 743 2 0 0 0 [6,8,7,1])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [6,7,1])) (DG 5 1)) (BP 2 (DN (SW 307 2 1 0 0 [6,3,5])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [4,5,1])) (DR 3)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 99 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl117_ok : checkNarSlice certNarTbl 6760 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6394 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6403 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6405 2 1 0 0 [5,8,7,6,3,4,0,2,1])) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 4724 2 0 1 0 [5,8,6,7,0,2,3,4])) (DG 2 1)) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (SB (SW 80 0 0 0 0 [5,0,2])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6395 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6404 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4708 2 1 0 0 [5,8,7,6,4,3,0,2])) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 4725 2 0 1 0 [5,8,6,7,0,2,4,3])) (DG 2 1)) (DL 5))) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (SB (SW 4 2 0 0 0 [4,6])) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (SB (SW 80 0 0 0 0 [5,0,2])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5))
]
private theorem sl118_ok : checkNarSlice certNarTbl 6763 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6580 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 1 0 0 [5,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 0 0 0 [5,8,6]))) (DG 4 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 0 0 0 [5,8,6]))) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 131 2 0 0 0 [3,4,7])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 91 2 0 0 0 [3,4,7]))) (DF 0) (DF 0) (SB (SW 131 2 0 0 0 [1,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 2 0 0 0 [1,4,7]))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6581 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 1 0 0 [5,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 0 0 0 [5,8,6]))) (DG 4 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 0 0 0 [5,8,6]))) (DL 5))) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (SB (SW 39 2 0 0 0 [4,6])) (DF 3) (SB (SW 131 2 0 0 0 [3,4,7])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 91 2 0 0 0 [3,4,7]))) (DF 0) (DF 0) (SB (SW 131 2 0 0 0 [1,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,2,4]))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5))
]
private theorem sl119_ok : checkNarSlice certNarTbl 6765 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6308 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 227 2 1 0 0 [5,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,8,6])) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,8,6])) (DG 2 1)) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 2 0 0 [3,4,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 485 2 1 0 0 [8,7,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 2 0 0 [3,4,8])) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,8])) (DG 2 1)) (DL 5))) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (SB (SW 814 2 0 0 0 [3,4,7,5,1])) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4769 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl120_ok : checkNarSlice certNarTbl 6767 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6403 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4724 1 0 2 0 [3,5,4,6,0,1,7,8])) (DG 2 1)) (DL 7)) (DG 1 1)) (DL 3))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 2) (DF 7) (DF 2) (DF 7) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6404 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4725 1 0 2 0 [3,5,4,6,0,1,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 6) (DF 8) (DF 6) (DF 2) (DF 8) (DF 2) (DF 8) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6399 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6426 1 2 0 0 [3,5,6,4,7,8,0,1,2]))) (DL 7)) (DG 1 1)) (DL 3))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 7) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (SB (SW 163 2 0 0 0 [4,5,6])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl121_ok : checkNarSlice certNarTbl 6770 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6352 2 1 0 0 [7,8,3,6,5,4,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6356 2 1 0 0 [7,8,3,6,5,4,0,2,1])) (DG 2 1)) (DL 7)) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1211 0 1 0 0 [0,2,1,3,7,6])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 688 0 1 0 0 [0,2,1,6])) (DG 1 1)) (DL 3))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6396 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 6406 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4708 1 2 0 0 [2,4,5,3,7,8,0,1])) (DN (SW 4725 1 0 2 0 [2,4,3,5,0,1,7,8]))) (BP 2 (DG 8 0) (DG 8 0))) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 4 1 0 0 0 [2,5])) (DF 8) (DF 5) (DF 5) (DF 8) (DF 8) (DF 8) (DF 5)) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [2,0,1])) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6405 1 0 2 0 [2,4,3,5,0,1,6,8,7])) (DG 5 1)) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4724 1 0 2 0 [2,4,3,5,0,1,6,8])) (DG 5 1)) (DL 6)) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 5) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2))
]
private theorem sl122_ok : checkNarSlice certNarTbl 6773 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6406 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4725 1 0 2 0 [2,4,3,5,0,1,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (DF 8) (DF 5)) (DF 2) (DF 2) (DF 5) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6400 1 0 2 0 [2,4,3,5,0,1,6,8,7]))) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6424 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DL 6)) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 2) (DF 2) (SB (SW 163 2 0 0 0 [3,4,6])) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6339 2 0 1 0 [6,7,8,0,1,2,5,3,4])) (DG 5 1)) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6349 2 1 0 0 [6,8,7,2,5,4,3,0,1])) (DG 5 1)) (DL 6)) (DG 1 1)) (DL 2))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1181 0 1 0 0 [0,6,1,2,7,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 815 1 0 0 0 [2,7,5,3,1])) (DG 1 1)) (DL 2))) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 5) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2))
]
private theorem sl123_ok : checkNarSlice certNarTbl 6776 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4772 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3805 1 2 0 0 [3,5,4,7,6,1,2]))) (DG 5 0))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 0 1 0 0 0 [0,2]))) (DF 8) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0))) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (SB (SW 181 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3]))) (DF 5) (DF 8) (DF 5) (DF 2) (DF 8) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 3357 2 0 1 0 [6,7,2,1,5,4])))) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (SB (SW 181 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3]))) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5))
]
private theorem sl124_ok : checkNarSlice certNarTbl 6779 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 3357 2 0 1 0 [7,8,2,1,5,3])))) (DG 4 0)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5)) (DF 0) (DF 0) (SB (SW 86 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 2 0 0 0 [1,5,5,6]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 4))
]
private theorem sl125_ok : checkNarSlice certNarTbl 6782 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0)) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3]))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4770 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3418 1 0 2 0 [4,5,1,2,8,7]))) (BP 2 (DG 2 1) (DN (SW 3370 2 0 1 0 [7,8,2,1,5,4]))))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 1 0 2 0 [4,5,1,2,8,7]))) (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [4,5,1,2,8,7]))))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (SB (SW 315 1 0 0 0 [7,4,6]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 315 2 0 0 0 [4,6,3]))) (DF 0) (DF 0) (SB (SW 986 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1909 1 2 0 0 [0,0,3,4,1,1,7,6])))
]
private theorem sl126_ok : checkNarSlice certNarTbl 6785 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6590 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 336 1 0 0 0 [3,5,4]))) (DG 6 0))) (DL 3))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 7)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,4]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6591 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 336 1 0 0 0 [3,5,4]))) (DG 6 0))) (DL 3))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 8)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,4]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [4,5,1,2,7,6]))))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 86 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3]))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8))
]
private theorem sl127_ok : checkNarSlice certNarTbl 6788 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6309 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,8,6])) (DG 2 1)) (DG 4 0))) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DL 6) (BP 2 (DN (SW 1042 1 2 0 0 [3,5,6,7,8])) (DN (SW 703 1 2 0 0 [3,5,6,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 336 1 0 0 0 [3,5,4])) (DN (SW 336 1 0 0 0 [3,5,4]))))) (DL 3))) (DL 0))) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 8) (DF 2)) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 782 2 1 0 0 [8,7,5,4])) (DN (SW 463 1 2 0 0 [4,5,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 462 1 0 0 0 [4,3,1])) (DN (SW 462 1 0 0 0 [4,3,1]))))) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7]))) (DF 5) (DF 6) (DF 2) (DF 2) (DF 5) (DF 5) (DF 8) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4))
]
private theorem sl128_ok : checkNarSlice certNarTbl 6791 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 6592 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6474 2 0 1 0 [6,7,8,0,2,1,3,5,4]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3380 0 1 2 0 [1,2,4,5,7,8]))))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 447 0 2 0 0 [3,2,7]))) (DF 0) (DF 0) (SB (SW 199 2 0 0 0 [1,5,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1910 1 2 0 0 [0,0,3,4,1,1,7,6]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0)) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4))
]
private theorem sl129_ok : checkNarSlice certNarTbl 6794 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3563 0 2 1 0 [0,2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [4,5,1,2,8,7]))) (DG 2 0))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 448 0 2 0 0 [3,2,7]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3]))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1405 2 1 0 0 [1,5,7,6,2,4]))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 199 1 0 0 0 [6,3,3,5]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3))
]
private theorem sl130_ok : checkNarSlice certNarTbl 6797 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6603 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 336 1 2 0 0 [2,4,5]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 336 1 0 0 0 [2,4,3])) (DN (SW 336 1 0 0 0 [2,4,3]))) (DG 5 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,3]))) (SB (SW 39 1 0 0 0 [2,5])) (DF 5) (SB (SW 131 1 0 0 0 [7,2,4])) (DF 5) (DF 8) (DF 5) (DF 5) (SB (SW 91 1 0 0 0 [7,2,4]))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6604 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 1 0 0 0 [2,4,3]))) (DG 5 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,3]))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2))
]
private theorem sl131_ok : checkNarSlice certNarTbl 6800 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6605 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 1 0 0 0 [2,4,3]))) (DG 5 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,3]))) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 782 2 1 0 0 [8,7,4,3])) (DN (SW 463 1 2 0 0 [3,4,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 462 1 0 0 0 [3,2,1])) (DN (SW 462 1 0 0 0 [3,2,1]))))) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 858 1 2 0 0 [0,2,4,7,5]))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 521 1 2 0 0 [3,5,6,8])) (DN (SW 229 1 2 0 0 [3,5,6])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 227 1 0 0 0 [3,5,4])) (DN (SW 227 1 0 0 0 [3,5,4])))) (DG 1 1)) (DL 3))) (DL 0))) (DF 7) (DF 7) (DF 2) (DF 2) (DF 7) (DF 6) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl132_ok : checkNarSlice certNarTbl 6803 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 460 2 1 0 0 [8,7,5])) (DN (SW 525 1 2 0 0 [3,5,6,7])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 460 2 1 0 0 [8,7,5])) (DN (SW 227 1 0 0 0 [3,5,4])))) (DG 1 1)) (DL 3))) (DL 0))) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6310 1 0 2 0 [2,4,3,5,0,1,6,8,7]))) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 227 1 0 0 0 [2,4,3]))) (DG 5 0)) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 7) (DN (SW 3549 1 0 2 0 [3,5,4,6,0,1,8]))) (DL 7))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 7 1 0 0 0 [3,6])) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [2,0]))) (SB (SW 7 2 0 0 0 [5,6])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl133_ok : checkNarSlice certNarTbl 6806 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3545 1 2 0 0 [3,5,6,4,7,8,1])) (DN (SW 3549 1 0 2 0 [3,5,4,6,0,1,8]))) (DL 7))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 7) (DF 2) (DF 2) (SB (SW 895 1 0 0 0 [7,5,4,1,2])) (DF 7) (DF 7) (DF 2)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [2,0]))) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3549 1 0 2 0 [3,5,4,6,0,1,8])) (DG 2 1)) (DL 7))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3549 1 0 2 0 [3,5,4,6,0,1,8])) (DG 2 1)) (DL 7))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1))
]
private theorem sl134_ok : checkNarSlice certNarTbl 6809 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 4656 2 1 0 0 [7,8,3,6,5,4,2,1]))) (DL 7))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 895 1 0 0 0 [7,5,4,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [2,0]))) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3546 1 2 0 0 [3,5,6,4,7,8,1])) (DG 2 1)) (DL 7))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DN (SW 92 1 0 0 0 [3,7,5]))) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 4763 1 0 2 0 [3,5,4,0,1,2,6,8])) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 7) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 5018 2 0 1 0 [6,7,8,0,2,1,5,4])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl135_ok : checkNarSlice certNarTbl 6812 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 6) (DN (SW 3549 1 0 2 0 [2,4,3,5,0,1,8]))) (DL 6))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [1,0]))) (SB (SW 7 1 0 0 0 [2,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (SB (SW 7 2 0 0 0 [4,6])) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3545 1 2 0 0 [2,4,5,3,6,8,1])) (DN (SW 3549 1 0 2 0 [2,4,3,5,0,1,8]))) (DL 6))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [1,0]))) (SB (SW 72 1 0 0 0 [7,5,4])) (DF 6) (DF 7) (DF 6) (SB (SW 893 1 0 0 0 [7,4,3,6,1])) (DF 6) (DF 6) (DF 7)) (SB (SW 4 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 4) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 4655 2 1 0 0 [6,8,7,2,5,4,3,1]))) (DL 6))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [1,0]))) (SB (SW 893 1 0 0 0 [7,4,3,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 7)) (SB (SW 4 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 4) (DF 2) (DF 2) (DF 1))
]
private theorem sl136_ok : checkNarSlice certNarTbl 6816 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3546 1 2 0 0 [2,4,5,3,6,8,1])) (DG 5 1)) (DL 6))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 92 1 0 0 0 [2,7,4]))) (DL 2)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 4 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 4) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 782 1 2 0 0 [3,4,7,8]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 463 2 1 0 0 [8,7,4]))) (DL 5)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 336 2 0 0 0 [5,8,6]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 336 2 0 0 0 [5,8,6]))) (DL 5))))) (DL 0))) (DF 0) (DF 0) (SB (SW 1464 2 1 0 0 [4,7,5,6,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2]))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2))
]
private theorem sl137_ok : checkNarSlice certNarTbl 6819 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3416 2 0 1 0 [7,8,2,1,5,3]))) (DL 6)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (SB (SW 907 0 1 0 0 [0,1,7,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6370 2 0 1 0 [6,7,8,0,2,1,5,3,4])) (DG 2 1)) (DL 6)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1584 0 1 0 0 [6,2,1,7,3,5])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4691 2 0 1 0 [6,7,8,2,1,5,3,4])) (DG 2 1)) (DL 6)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,3,5])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl138_ok : checkNarSlice certNarTbl 6823 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl139_ok : checkNarSlice certNarTbl 6827 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,8,7])) (DN (SW 6609 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6609 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6644 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6606 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6506 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6506 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 1553 1 2 0 0 [0,3,4,1,7,6])))) (BS 2 (DL 1) (BP 2 (DN (SW 1553 2 1 0 0 [1,6,7,0,4,3])) (DN (SW 1565 1 2 0 0 [0,3,4,1,7,6]))))))))) (DF 2) (SB (SW 1728 1 0 0 0 [3,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1594 1 0 0 0 [3,7,5,4,6,1,2])) (DF 2)) (DF 1) (SB (SW 1728 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1594 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1))
]
private theorem sl140_ok : checkNarSlice certNarTbl 6828 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6467 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6475 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DN (SW 1162 1 0 0 0 [3,7,5,4,6,2]))))) (DL 0))))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DN (SW 1199 2 1 0 0 [1,1,6,7,0,3])) (DG 6 0)) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1))
]
private theorem sl141_ok : checkNarSlice certNarTbl 6829 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])) (DN (SW 1526 1 2 0 0 [3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])) (DN (SW 1530 1 2 0 0 [3,4,5,6,7,8]))))))) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])) (DN (SW 1526 1 2 0 0 [0,3,4,1,6,7])))) (BS 2 (DG 4 0) (BP 2 (DN (SW 1526 2 1 0 0 [1,7,6,0,4,3])) (DN (SW 1530 1 2 0 0 [0,3,4,1,6,7])))))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1938 1 2 0 0 [0,2,3,4,1,5,6,7]))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl142_ok : checkNarSlice certNarTbl 6830 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1526 2 1 0 0 [6,8,7,3,5,4]))))))) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DR 1) (DG 7 0)) (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])))) (BS 2 (DG 4 0) (BP 2 (DR 1) (DN (SW 1526 2 1 0 0 [1,7,6,0,4,3])))))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [2,3,4,5,6,7])))) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1526 2 1 0 0 [5,7,6,2,4,3]))))))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6390 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 4 1)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl143_ok : checkNarSlice certNarTbl 6831 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6631 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 0) (DF 0) (SB (SW 1750 1 2 0 0 [2,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (DL 2))))) (SB (SW 1575 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 1575 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1525 1 2 0 0 [3,4,5,6,7,8]))))))) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DG 7 0)) (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [0,3,4,1,6,7])))))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1525 1 2 0 0 [2,3,4,5,6,7]))))))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6390 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 4 1)) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl144_ok : checkNarSlice certNarTbl 6833 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 2 1 0 [0,2,1,7,8,4,5])) (DN (SW 6504 2 0 1 0 [6,7,8,0,2,1,3,5,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6504 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6358 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 1686 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 2 1 0 [0,2,1,6,7,4,5])) (DG 8 0)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4756 0 2 1 0 [0,2,1,6,8,7,4,5])) (DG 8 0)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (SB (SW 1686 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2211 2 1 0 0 [8,7,5,4]))) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 1287 0 1 0 0 [0,1,7,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3381 2 0 1 0 [7,8,2,1,5,3]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 149 1 0 0 0 [7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl145_ok : checkNarSlice certNarTbl 6836 sl145 = true := rfl

private def st_6840 : NState := [(NF [0] [] [] [] 2 1),(NF [0,1,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 2 5),(NF [1] [] [] [] 2 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 2 5),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 5),(NF [2] [] [] [] 2 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7)]
private def t26 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 6606 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6506 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6608 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6506 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6615 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,7,6,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t26_ok : checkNarTree certNarTbl st_6840 1 t26 = true := rfl
private def t25 : NarTree := FR 0 t26 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 1553 1 2 0 0 [0,3,4,1,7,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,6,7,0,4,3])) (DN (SW 1565 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t25_ok : checkNarTree certNarTbl st_6840 0 t25 = true := checkNarTree_freeze_fast_of rfl t26_ok rfl
private theorem st_6840_ok : ∃ st tr, certNarTbl.get 6840 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6840) (tr := t25) rfl (checkNarRoot_of rfl t25_ok)

private def st_6841 : NState := [(NF [0] [] [] [] 2 1),(NF [0,1,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 2 5),(NF [1] [] [] [] 2 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 5),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 5),(NF [2] [] [] [] 2 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 5),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 5)]
private def t28 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 6608 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6506 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6608 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6615 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6615 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,7,6,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t28_ok : checkNarTree certNarTbl st_6841 1 t28 = true := rfl
private def t27 : NarTree := FR 0 t28 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 1553 1 2 0 0 [0,3,4,1,7,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,6,7,0,4,3])) (DN (SW 1565 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t27_ok : checkNarTree certNarTbl st_6841 0 t27 = true := checkNarTree_freeze_fast_of rfl t28_ok rfl
private theorem st_6841_ok : ∃ st tr, certNarTbl.get 6841 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6841) (tr := t27) rfl (checkNarRoot_of rfl t27_ok)

private def sl146 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 287 2 1 0 0 [5,7,3]))) (BP 2 (DG 2 1) (DN (SW 743 2 1 0 0 [5,8,7,3])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 777 0 1 0 0 [5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl146_ok : checkNarSlice certNarTbl 6842 sl146 = true := rfl

private def st_6843 : NState := [(NF [0] [] [] [] 2 1),(NF [0,1,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 1),(NF [1] [] [] [] 2 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 1),(NF [2] [] [] [] 2 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 1),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 1)]
private def t30 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 6608 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6615 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6608 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6615 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6615 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,7,6,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t30_ok : checkNarTree certNarTbl st_6843 1 t30 = true := rfl
private def t29 : NarTree := FR 0 t30 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 1553 1 2 0 0 [0,3,4,1,7,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,6,7,0,4,3])) (DN (SW 1565 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t29_ok : checkNarTree certNarTbl st_6843 0 t29 = true := checkNarTree_freeze_fast_of rfl t30_ok rfl
private theorem st_6843_ok : ∃ st tr, certNarTbl.get 6843 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6843) (tr := t29) rfl (checkNarRoot_of rfl t29_ok)

private def st_6844 : NState := [(NF [0] [] [] [] 2 1),(NF [0,1,0] [[0,1],[0,1]] [] [] 6 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 5),(NF [1] [] [] [] 2 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 5),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 5),(NF [2] [] [] [] 2 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 5),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 5)]
private def t32 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,7,8])) (DN (SW 6608 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6615 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6608 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6615 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6615 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,7,6,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t32_ok : checkNarTree certNarTbl st_6844 1 t32 = true := rfl
private def t31 : NarTree := FR 0 t32 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 1553 1 2 0 0 [0,3,4,1,7,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,6,7,0,4,3])) (DN (SW 1565 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t31_ok : checkNarTree certNarTbl st_6844 0 t31 = true := checkNarTree_freeze_fast_of rfl t32_ok rfl
private theorem st_6844_ok : ∃ st tr, certNarTbl.get 6844 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6844) (tr := t31) rfl (checkNarRoot_of rfl t31_ok)

private def sl147 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6641 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6641 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6507 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1894 0 1 0 0 [6,6,2,1,7,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1894 1 0 0 0 [7,7,5,4,6,6,1,2])) (DN (SW 1674 0 1 0 0 [0,6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6504 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6504 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6358 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1893 0 1 0 0 [6,6,2,1,7,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1893 1 0 0 0 [7,7,5,4,6,6,1,2])) (DN (SW 1674 0 1 0 0 [0,6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl147_ok : checkNarSlice certNarTbl 6845 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6467 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6475 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 1595 0 1 0 0 [6,6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1514 2 0 0 0 [4,7,6,3,2,1])) (DG 7 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DN (SW 1514 2 1 0 0 [1,6,7,0,4,3])) (DG 6 0)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4790 2 0 1 0 [5,8,6,7,0,2,1,4])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4791 2 0 1 0 [5,8,6,7,0,2,1,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6634 2 1 0 0 [5,8,7,6,3,4,0,2,1])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6509 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl148_ok : checkNarSlice certNarTbl 6847 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 251 2 1 0 0 [5,7,3])) (DN (SW 469 1 2 0 0 [3,4,8]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 873 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [5,7,3])) (DN (SW 2666 0 1 2 0 [0,1,2,4,6,7]))) (BP 2 (DN (SW 743 2 1 0 0 [5,8,7,3])) (DG 8 0))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 42 1 0 0 0 [6,3])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 287 2 1 0 0 [5,7,3]))) (BP 2 (DG 2 1) (DN (SW 743 2 1 0 0 [5,8,7,3])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 873 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl149_ok : checkNarSlice certNarTbl 6849 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 1 0 2 0 [4,5,1,2,7,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4654 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1275 0 2 0 0 [0,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 1 0 2 0 [4,5,1,2,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6641 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1439 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1894 1 0 0 0 [7,7,5,4,6,6,1,2]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1275 0 2 0 0 [0,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl150_ok : checkNarSlice certNarTbl 6852 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6642 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6508 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [3,7,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [3,7,5])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [5,4,7])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [5,4,7])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 6471 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 176 2 0 0 0 [4,6,7]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (DG 3 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 71 1 0 0 0 [7,3,5]))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))))
]
private theorem sl151_ok : checkNarSlice certNarTbl 6854 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 2 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 6472 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 6 0) (DN (SW 71 1 0 0 0 [7,3,6]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 176 2 0 0 0 [4,5,6]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1319 1 2 0 0 [0,4,5,1,6,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 7698 1 2 0 0 [3,5,4,6,8,7,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 71 1 0 0 0 [7,3,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 71 2 0 0 0 [4,5,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (DG 3 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))))
]
private theorem sl152_ok : checkNarSlice certNarTbl 6856 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 1413 1 2 0 0 [3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 71 1 0 0 0 [6,3,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 3) (DN (SW 71 2 0 0 0 [3,4,5]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1319 1 2 0 0 [0,3,4,1,6,7]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 2 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 6473 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 5 0) (DL 1)) (DG 3 0)) (DL 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 1410 0 2 0 0 [0,3,2,4,5,6]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6])))
]
private theorem sl153_ok : checkNarSlice certNarTbl 6858 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 7701 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 1410 0 2 0 0 [0,3,2,4,6,7]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (DG 3 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,3,2,4,1,7]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])))
]
private theorem sl154_ok : checkNarSlice certNarTbl 6861 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2]))) (SB (SW 198 0 0 0 0 [0,6,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7673 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0)) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (SB (SW 1044 1 0 0 0 [2,7,5,3,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [2,7,5]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6618 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl155_ok : checkNarSlice certNarTbl 6864 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6302 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2144 1 2 0 0 [2,5,8,1])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 2593 2 0 1 0 [6,7,1,5,3])) (DG 5 1)) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 749 1 2 0 0 [2,4,5,8])) (DG 5 1)) (DG 5 0)) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 594 2 0 0 0 [3,6,4,2])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 3 0)) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (DG 3 0)) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 4 1) (DG 8 0)) (BP 2 (DG 4 1) (DN (SW 1413 1 2 0 0 [1,3,4,5,7,8]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 112 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (DG 2 0)) (BP 1 (DG 1 0) (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DN (SW 687 1 2 0 0 [0,1,4,5]))))))))) (DF 5) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 8)) (DF 1) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 3))
]
private theorem sl156_ok : checkNarSlice certNarTbl 6868 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 5) (DN (SW 667 2 1 0 0 [5,8,7,4]))) (BP 2 (DR 5) (DG 8 0)))) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0))) (SB (SW 115 1 0 0 0 [0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 667 2 1 0 0 [4,7,6,3]))) (BP 2 (DR 4) (DG 7 0)))) (BP 1 (DR 0) (DG 3 0)))))) (SB (SW 1675 0 1 0 0 [5,0,1,6,2,3,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (SB (SW 6 0 0 0 0 [0,5]))) (SB (SW 114 2 0 0 0 [3,5,6])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1) (SB (SW 6 0 0 0 0 [0,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6294 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DN (SW 1595 0 1 0 0 [0,6,2,1,7,4,5]))))) (DL 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DG 6 0)) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 6305 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DN (SW 1565 0 1 0 0 [6,2,1,7,3,5]))))) (DL 0))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 1565 1 2 0 0 [0,2,4,1,7,6]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl157_ok : checkNarSlice certNarTbl 6871 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6303 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 5) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 1565 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6294 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1595 0 1 0 0 [0,6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 5) (DG 7 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DG 6 0)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2624 0 2 1 0 [0,2,1,6,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl158_ok : checkNarSlice certNarTbl 6874 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 6305 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 1565 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))) (DL 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 7 0) (DN (SW 1565 1 2 0 0 [0,3,4,1,6,5]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 6283 0 2 1 0 [0,2,1,7,8,3,4,6,5])) (DN (SW 4655 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 44 1 0 0 0 [7,5])) (DF 2) (SB (SW 896 1 0 0 0 [7,5,4,0,2])) (DF 2) (DF 2) (SB (SW 44 1 0 0 0 [7,5]))) (SB (SW 1260 1 2 0 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4]))) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1611 2 0 0 0 [4,5,6,0,3,2,1])))
]
private theorem sl159_ok : checkNarSlice certNarTbl 6877 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 3475 0 2 1 0 [0,2,1,3,4,6,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 896 1 0 0 0 [7,5,4,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 44 1 0 0 0 [7,5]))) (SB (SW 1261 1 2 0 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4]))) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1703 0 2 0 0 [0,3,1,2,4,4,6]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 6292 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4656 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DL 6))) (DG 1 0))) (DL 0))) (SB (SW 1276 1 2 0 0 [0,3,4,5,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))) (SB (SW 72 1 0 0 0 [7,5,4])) (DF 6) (SB (SW 44 1 0 0 0 [7,4])) (DF 6) (SB (SW 1261 1 0 0 0 [7,5,4,3,6,1])) (DF 6) (DF 6) (SB (SW 44 1 0 0 0 [7,4]))) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1607 2 0 0 0 [3,4,6,5,0,2,1])))
]
private theorem sl160_ok : checkNarSlice certNarTbl 6879 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 4662 0 1 2 0 [0,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6))) (DG 1 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 92 1 0 0 0 [2,7,4]))) (DG 1 0))) (DL 0)))) (DF 5) (DF 5) (DF 5)) (SB (SW 883 1 2 0 0 [0,2,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6289 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1134 1 0 0 0 [7,4,6,1,2])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1893 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6290 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1367 0 1 0 0 [6,6,2,7,3,5])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1247 1 2 0 0 [0,0,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl161_ok : checkNarSlice certNarTbl 6881 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6285 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1579 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1466 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1580 0 2 0 0 [3,1,2,4,6,7]))) (SB (SW 1466 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 1 2 0 0 [0,3,4,1,7,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6286 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,1,7,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1295 0 2 0 0 [0,3,1,2,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1295 1 2 0 0 [0,0,3,4,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4650 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1295 0 2 0 0 [0,3,1,2,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1295 1 2 0 0 [0,0,3,4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl162_ok : checkNarSlice certNarTbl 6884 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4651 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1297 0 2 0 0 [0,1,2,5,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 1901 1 2 0 0 [0,0,3,1,1,6,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4652 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1071 2 0 0 0 [4,7,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1071 2 1 0 0 [1,6,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6288 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [3,7])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [5,4])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1902 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl163_ok : checkNarSlice certNarTbl 6887 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6295 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1580 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1594 0 1 0 0 [0,6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1580 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1594 0 2 0 0 [0,3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4668 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [0,7,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 91 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [2,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 6890 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6315 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 693 2 1 0 0 [4,1,6,0]))) (DL 4)) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6317 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DL 5)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3 1 0 0 0 [1,0])) (DG 2 1)) (DL 3)) (DR 0)) (DL 1)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,5])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6314 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 2 0 0 0 0 [0,7]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 692 1 2 0 0 [2,0,4,1])) (DR 1)) (DG 4 0))) (DL 2))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl165_ok : checkNarSlice certNarTbl 6892 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6316 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0))) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1040 1 2 0 0 [1,0,2,6,4])) (DG 2 1)) (DG 2 0))) (DL 1)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 2 0 0 0 0 [0,5]))) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 2631 0 1 2 0 [0,1,2,3,4,8])) (DG 8 0))) (DR 4))) (DR 0)) (DL 0))) (DF 3) (SB (SW 99 0 0 0 0 [7,0,3])) (DF 3) (DF 3) (SB (SW 12 0 0 0 0 [0,7])) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 99 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,4])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 6895 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 8 0)) (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,3,4])) (DG 8 0))) (DR 3))) (DR 0)) (DL 0))) (DF 2) (SB (SW 176 2 0 0 0 [3,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 50 2 0 0 0 [3,6])) (DR 3))) (DR 0)) (DL 0)))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 71 1 0 0 0 [7,3,5])) (DF 5) (DF 5) (SB (SW 12 0 0 0 0 [0,6])) (DF 5) (DF 8) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,3,4])) (DG 8 0)) (DG 5 0)) (DR 3))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (SB (SW 1272 2 0 0 0 [3,5,6,4,2,1])) (DF 2) (DF 2) (SB (SW 45 2 0 0 0 [3,6])) (DF 2) (DF 3) (DF 2))
]
private theorem sl167_ok : checkNarSlice certNarTbl 6897 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 0 0 0 [5,4,1])) (DN (SW 450 1 0 0 0 [5,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 450 2 0 0 0 [8,7,1])) (DN (SW 227 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 814 0 1 0 0 [7,0,1,2,6])) (DF 3) (DF 3) (DF 8) (DF 8) (DF 3) (DF 3) (DF 3)) (SB (SW 1211 2 0 0 0 [5,7,6,4,0,1])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 450 1 0 0 0 [5,4,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 3 1)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 78 0 0 0 0 [0,1,3])) (DN (SW 78 0 0 0 0 [0,1,3]))) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 450 1 0 0 0 [4,3,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 5 1)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 104 0 0 0 0 [0,6,1])) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl168_ok : checkNarSlice certNarTbl 6899 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 461 1 0 0 0 [5,4,1])) (DN (SW 461 1 0 0 0 [5,4,1]))))) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 8) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 460 2 0 0 0 [8,6,1])) (DN (SW 525 0 2 0 0 [0,1,5,6])))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1301 0 2 0 0 [0,3,1,5,4,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 8) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 460 2 0 0 0 [8,7,1])) (DN (SW 229 0 2 0 0 [0,1,3])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 460 2 0 0 0 [8,7,1])) (DN (SW 229 0 1 0 0 [0,1,2])))))) (DR 0)) (DL 0))) (DF 6) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 6902 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 229 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 229 0 1 0 0 [0,1,2])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 78 0 0 0 0 [0,1,3])) (DN (SW 51 1 0 0 0 [4,6])))) (DR 0)) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 55 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 229 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 229 0 1 0 0 [0,1,2])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 104 0 0 0 0 [0,7,1])) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 460 1 0 0 0 [5,4,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 229 0 1 0 0 [0,1,2])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 78 0 0 0 0 [0,1,3])) (DN (SW 78 0 0 0 0 [0,1,3])))) (DR 0)) (DL 0)))) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 6905 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 521 0 1 0 0 [0,1,2,5])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 229 0 1 0 0 [0,1,2])))))) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 525 0 2 0 0 [0,1,6,7])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 229 0 1 0 0 [0,1,2])) (DG 5 1))))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 104 0 0 0 0 [0,6,1])) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 55 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6311 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (BP 2 (DN (SW 4454 2 0 1 0 [6,7,8,3,1,2,5])) (DR 6))) (BS 2 (DG 8 1) (DG 8 1))) (BP 1 (BS 2 (BP 2 (DN (SW 3925 2 0 1 0 [6,7,8,3,1,2,5])) (DR 6)) (BP 2 (DN (SW 2600 2 0 1 0 [7,8,3,2,5])) (DR 6))) (BS 2 (DG 8 1) (DG 8 1)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1604 0 2 0 0 [0,4,1,2,3,5,7])) (DR 5)) (BP 2 (DG 7 0) (DR 5))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1603 0 1 0 0 [0,6,1,3,2,7,7])) (DR 7)) (DL 7)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 6908 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,3])) (DG 5 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,3])) (DG 5 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 8 0)) (BP 2 (DN (SW 809 1 0 0 0 [2,4,3,0,1])) (DG 8 0))) (DR 2))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 71 1 0 0 0 [7,2,5])) (DF 5) (DF 5) (SB (SW 12 0 0 0 0 [0,6])) (DF 5) (DF 8) (DF 5)) (DF 2) (SB (SW 176 2 0 0 0 [3,5,6])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 1413 1 2 0 0 [3,4,5,6,7,8]))) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl172_ok : checkNarSlice certNarTbl 6911 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1)) (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 233 0 2 0 0 [0,2,7])) (DR 6)) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,8,7])) (DR 6))) (DR 3))) (DR 0)) (DL 0))) (DF 2) (SB (SW 71 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,6])) (DF 2) (DF 6) (DF 2)) (DF 1) (SB (SW 71 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 233 0 2 0 0 [0,2,6])) (DG 8 0)) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0))) (DR 3))) (DR 0)) (DL 0))) (DF 1) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,6])) (DF 2) (DF 8) (DF 2))
]
private theorem sl173_ok : checkNarSlice certNarTbl 6914 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)) (DL 0))) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,3])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6328 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DR 6)) (BP 2 (DN (SW 6326 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6))) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1561 0 1 0 0 [6,2,1,7,4,5])) (DR 3)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 6916 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6329 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DR 6)) (BP 2 (DN (SW 6327 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6))) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1561 0 1 0 0 [6,2,1,7,3,5])) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6340 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6350 0 2 1 0 [0,2,1,5,6,8,7,4,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 814 2 1 0 0 [4,1,5,6,2])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 815 2 1 0 0 [4,1,5,6,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 4 2 0 0 0 [4,6])) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl175_ok : checkNarSlice certNarTbl 6919 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7136 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 5033 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5101 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 5104 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (DR 0)) (DL 0))) (DF 6) (SB (SW 883 1 0 0 0 [7,5,4,0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 1171 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (SB (SW 1390 0 2 0 0 [0,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1762 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6349 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 815 1 2 0 0 [2,0,3,5,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6350 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 815 1 2 0 0 [2,0,3,5,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl176_ok : checkNarSlice certNarTbl 6921 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6346 0 2 1 0 [0,2,1,7,8,3,4,6,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 992 1 2 0 0 [0,3,1,1,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6347 0 2 1 0 [0,2,1,7,8,3,4,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 670 0 1 0 0 [0,2,1,6])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 804 2 1 0 0 [6,1,7,2,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6351 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 805 0 1 0 0 [0,6,1,3,5])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 6924 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6354 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6357 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 814 1 2 0 0 [1,0,2,4,7])) (DN (SW 688 1 2 0 0 [0,2,4,5]))) (BP 2 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 4 1 0 0 0 [2,5])) (DF 6) (DF 5) (DF 5) (DF 8) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6356 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 1 2 0 0 [0,2,4,6])) (DG 4 1)) (DL 5)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6357 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 1 2 0 0 [0,2,4,5])) (DG 4 1)) (BP 2 (DG 5 0) (DG 4 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6355 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 597 1 2 0 0 [0,2,4,5]))) (DL 5)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl178_ok : checkNarSlice certNarTbl 6927 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6360 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1092 1 2 0 0 [3,4,5,6,8])) (DG 2 1))))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1157 0 1 0 0 [0,6,1,3,4,5])) (DN (SW 51 1 0 0 0 [3,5])))) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 6359 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DL 5) (BP 2 (DN (SW 1092 2 1 0 0 [5,8,7,3,4])) (DG 2 1))))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 172 1 0 0 0 [3,6,4])) (DN (SW 170 1 0 0 0 [3,6,4])))) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6369 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1584 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DL 5)) (DR 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 17 1 0 0 0 [3,7])) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 17 2 0 0 0 [5,4])) (DF 1) (DF 3) (DF 1))
]
private theorem sl179_ok : checkNarSlice certNarTbl 6931 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6371 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6363 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DL 6)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 693 2 1 0 0 [5,1,7,0]))) (DL 5)) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6368 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1583 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DL 5)) (DR 0)) (DL 2))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 20 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1))
]
private theorem sl180_ok : checkNarSlice certNarTbl 6934 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6372 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 84 1 0 0 0 [2,0,3])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6373 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1086 1 2 0 0 [0,3,2,4,1])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6374 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1483 1 2 0 0 [0,2,4,1,6,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6366 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DL 6)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1367 2 1 0 0 [1,1,6,0,4,2]))) (DL 5)) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl181_ok : checkNarSlice certNarTbl 6937 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6362 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 2 0 0 0 0 [0,6]))) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [5,1])) (DR 1)) (DG 4 0))) (DL 2))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1902 0 2 0 0 [0,3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6288 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 2 0 0 0 0 [0,6]))) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [5,1])) (DR 1)) (DG 4 0))) (DL 2))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1902 0 2 0 0 [0,3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl182_ok : checkNarSlice certNarTbl 6941 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6367 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,3])) (DG 2 1)) (DL 5)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DL 5)) (DR 0)) (DL 2))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DR 4)))) (DL 0))) (DF 0) (DF 0) (SB (SW 38 2 0 0 0 [1,6])) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 4 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DG 5 0))) (DR 2)))))) (DF 6) (DF 8) (DF 6) (DF 3) (DF 8) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 4))
]
private theorem sl183_ok : checkNarSlice certNarTbl 6943 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4786 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7671 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 6 0)) (DR 4)) (DL 4))) (DL 0))) (DF 0) (DF 0) (SB (SW 1364 1 2 0 0 [2,0,3,4,1,6])) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 22 1 0 0 0 [0,2])) (DG 4 1)) (DG 4 0)) (DR 2)) (DL 2))))) (DF 6) (DF 6) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DR 4)))) (DL 0))) (DF 0) (DF 0) (SB (SW 24 2 0 0 0 [1,6])) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DG 6 0)) (BP 2 (DR 1) (DN (SW 176 2 0 0 0 [1,5,6])))) (DR 2)) (BP 1 (BS 2 (BP 2 (DR 1) (DG 6 0)) (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3])))) (DR 2)))))) (DF 8) (DF 3) (DF 3) (DF 6) (DF 3) (DF 8) (DF 3) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 4))
]
private theorem sl184_ok : checkNarSlice certNarTbl 6945 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 4 1)) (DL 1)) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DG 5 0)) (DL 1)) (DR 2)))))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])))
]
private theorem sl185_ok : checkNarSlice certNarTbl 6947 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8]))) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 176 2 0 0 0 [1,5,6]))) (DL 1)) (DR 2)) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))) (DL 1)) (DR 2)))))) (SB (SW 1290 0 1 0 0 [7,0,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5])))
]
private theorem sl186_ok : checkNarSlice certNarTbl 6949 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6))) (DR 3)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)))) (DL 0)))) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 3)) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DG 2 0) (DR 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 1 0 0 0 [0,1,0,2])) (DR 4))) (DR 1)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DR 3)))) (DL 0))) (DF 6) (DF 5) (DF 7) (DF 5) (DF 7) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)))) (DL 0))))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DG 2 0) (DR 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 180 1 0 0 0 [0,1,0,2]))) (DG 3 0)) (DR 1)))) (DF 4) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5)))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 1310 2 0 0 0 [4,3,6,5,0,2])) (DF 3))
]
private theorem sl187_ok : checkNarSlice certNarTbl 6951 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3)))) (DL 0))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DG 2 0) (DR 1)) (BP 1 (BS 2 (BP 2 (DN (SW 180 1 0 0 0 [0,1,0,2])) (DR 4)) (DG 3 0)) (DR 1)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5])))
]
private theorem sl188_ok : checkNarSlice certNarTbl 6953 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 6466 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1))) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6478 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 6 1))) (DR 4)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1199 0 1 0 0 [7,7,3,2,4,6])) (DR 4))) (DG 3 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 1645 0 2 0 0 [4,4,1,2,3,5,7])) (DR 5))) (DG 2 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1542 1 2 0 0 [2,0,3,4,1,6]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6466 1 0 2 0 [4,5,6,0,2,1,3,7,8])))) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 2 0 1 0 [7,8,0,3,1,2,4,6,5])))) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 1645 0 2 0 0 [4,4,1,2,3,5,7])))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1826 2 1 0 0 [5,1,6,2,0,4,3])))
]
private theorem sl189_ok : checkNarSlice certNarTbl 6956 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 6466 2 0 1 0 [6,7,8,0,3,1,2,4,5])))) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 1 0 2 0 [4,5,0,2,1,3,6,8,7])))) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 1199 0 2 0 0 [4,4,2,3,5,7])))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1496 2 1 0 0 [4,1,5,6,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6391 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 6 1)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1318 0 2 0 0 [0,1,3,5,6,7])) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1540 1 2 0 0 [2,0,4,1,6,5])))
]
private theorem sl190_ok : checkNarSlice certNarTbl 6958 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6390 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 8) (DF 2)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 7 0)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1541 1 2 0 0 [2,0,1,5,6,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6391 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1319 0 2 0 0 [0,1,3,5,6,7])) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1119 1 2 0 0 [2,0,1,6,5])))
]
private theorem sl191_ok : checkNarSlice certNarTbl 6961 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6390 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1119 1 2 0 0 [2,0,1,6,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6466 1 0 2 0 [4,5,6,0,2,1,3,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 2 0 1 0 [7,8,0,3,1,2,4,6,5]))))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1825 1 2 0 0 [2,0,3,4,1,1,6])))
]
private theorem sl192_ok : checkNarSlice certNarTbl 6965 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6391 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 6 1)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1400 1 2 0 0 [0,2,4,1,6,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6390 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 7 0)) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1401 1 2 0 0 [0,2,1,5,6,4])))
]
private theorem sl193_ok : checkNarSlice certNarTbl 6968 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6391 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1018 1 2 0 0 [0,2,1,6,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6390 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1018 1 2 0 0 [0,2,1,6,4])))
]
private theorem sl194_ok : checkNarSlice certNarTbl 6972 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])))
]
private theorem sl195_ok : checkNarSlice certNarTbl 6976 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (SB (SW 936 0 1 0 0 [0,1,3,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (SB (SW 1711 0 2 0 0 [0,1,2,3,5,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1436 1 2 0 0 [2,0,3,4,5,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,3,2,4,1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])))
]
private theorem sl196_ok : checkNarSlice certNarTbl 6979 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (SB (SW 1291 0 1 0 0 [7,0,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6389 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])))
]
private theorem sl197_ok : checkNarSlice certNarTbl 6982 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 936 0 1 0 0 [0,1,3,4,6]))) (DF 2) (DF 2) (SB (SW 1311 2 0 0 0 [5,4,6,0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 933 2 1 0 0 [5,1,6,2,0]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7674 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1314 0 2 0 0 [0,1,2,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1711 0 1 0 0 [0,1,3,2,4,6,5]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1308 2 1 0 0 [4,1,6,5,2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7673 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2])))
]
private theorem sl198_ok : checkNarSlice certNarTbl 6985 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6))) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 1 0 0 0 [0,1,0,2])) (DR 4))) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 934 0 1 0 0 [0,6,1,3,5])) (DF 5))
]
private theorem sl199_ok : checkNarSlice certNarTbl 6989 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (SB (SW 934 0 1 0 0 [0,6,1,3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (SB (SW 1316 0 2 0 0 [0,1,2,4,3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1046 1 2 0 0 [1,0,2,4,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 934 0 1 0 0 [0,6,1,3,5]))) (DF 2) (DF 2) (SB (SW 1310 2 0 0 0 [4,3,6,5,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1316 2 1 0 0 [4,6,5,1,0,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7674 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5)) (DL 5)) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 936 0 2 0 0 [0,1,2,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1046 1 2 0 0 [1,0,2,3,4]))) (DF 5) (DF 5) (SB (SW 933 0 1 0 0 [0,5,1,3,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3])))
]
private theorem sl200_ok : checkNarSlice certNarTbl 6992 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1292 0 1 0 0 [7,0,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1314 0 1 0 0 [0,1,3,2,4,6]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1311 2 0 0 0 [5,4,6,0,3,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1309 1 2 0 0 [2,0,3,4,5,1])))
]
private theorem sl201_ok : checkNarSlice certNarTbl 6996 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1130 1 2 0 0 [0,3,2,4,1])))
]
private theorem sl202_ok : checkNarSlice certNarTbl 6999 sl202 = true := rfl

theorem nar_part13_ok : ∀ i, 6500 ≤ i → i < 7000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 6701
  · 
    by_cases h1 : i < 6601
    · 
      by_cases h2 : i < 6550
      · 
        by_cases h3 : i < 6518
        · 
          by_cases h4 : i < 6510
          · 
            by_cases h5 : i < 6506
            · 
              by_cases h6 : i < 6502
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 6502; omega)
              · 
                by_cases h7 : i < 6504
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 6504; omega)
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 6506; omega)
            · 
              by_cases h8 : i < 6507
              · exact (by omega : 6506 = i) ▸ st_6506_ok
              · 
                by_cases h9 : i < 6509
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 6509; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 6510; omega)
          · 
            by_cases h10 : i < 6513
            · 
              by_cases h11 : i < 6511
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 6511; omega)
              · 
                by_cases h12 : i < 6512
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 6512; omega)
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 6513; omega)
            · 
              by_cases h13 : i < 6516
              · 
                by_cases h14 : i < 6515
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 6515; omega)
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 6516; omega)
              · 
                by_cases h15 : i < 6517
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 6517; omega)
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 6518; omega)
        · 
          by_cases h16 : i < 6533
          · 
            by_cases h17 : i < 6523
            · 
              by_cases h18 : i < 6519
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 6519; omega)
              · 
                by_cases h19 : i < 6521
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 6521; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 6523; omega)
            · 
              by_cases h20 : i < 6527
              · 
                by_cases h21 : i < 6525
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 6525; omega)
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 6527; omega)
              · 
                by_cases h22 : i < 6530
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 6530; omega)
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 6533; omega)
          · 
            by_cases h23 : i < 6540
            · 
              by_cases h24 : i < 6535
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 6535; omega)
              · 
                by_cases h25 : i < 6538
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 6538; omega)
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 6540; omega)
            · 
              by_cases h26 : i < 6544
              · 
                by_cases h27 : i < 6542
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 6542; omega)
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 6544; omega)
              · 
                by_cases h28 : i < 6547
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 6547; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 6550; omega)
      · 
        by_cases h29 : i < 6580
        · 
          by_cases h30 : i < 6566
          · 
            by_cases h31 : i < 6557
            · 
              by_cases h32 : i < 6552
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 6552; omega)
              · 
                by_cases h33 : i < 6554
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 6554; omega)
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 6557; omega)
            · 
              by_cases h34 : i < 6561
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 6561; omega)
              · 
                by_cases h35 : i < 6564
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 6564; omega)
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 6566; omega)
          · 
            by_cases h36 : i < 6573
            · 
              by_cases h37 : i < 6569
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 6569; omega)
              · 
                by_cases h38 : i < 6571
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 6571; omega)
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 6573; omega)
            · 
              by_cases h39 : i < 6578
              · 
                by_cases h40 : i < 6576
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 6576; omega)
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 6578; omega)
              · 
                by_cases h41 : i < 6579
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 6579; omega)
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 6580; omega)
        · 
          by_cases h42 : i < 6590
          · 
            by_cases h43 : i < 6583
            · 
              by_cases h44 : i < 6581
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 6581; omega)
              · 
                by_cases h45 : i < 6582
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 6582; omega)
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 6583; omega)
            · 
              by_cases h46 : i < 6587
              · 
                by_cases h47 : i < 6585
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 6585; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 6587; omega)
              · 
                by_cases h48 : i < 6589
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 6589; omega)
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 6590; omega)
          · 
            by_cases h49 : i < 6593
            · 
              by_cases h50 : i < 6591
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 6591; omega)
              · 
                by_cases h51 : i < 6592
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 6592; omega)
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 6593; omega)
            · 
              by_cases h52 : i < 6597
              · 
                by_cases h53 : i < 6595
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 6595; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 6597; omega)
              · 
                by_cases h54 : i < 6599
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 6599; omega)
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 6601; omega)
    · 
      by_cases h55 : i < 6644
      · 
        by_cases h56 : i < 6616
        · 
          by_cases h57 : i < 6608
          · 
            by_cases h58 : i < 6605
            · 
              by_cases h59 : i < 6603
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 6603; omega)
              · 
                by_cases h60 : i < 6604
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 6604; omega)
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 6605; omega)
            · 
              by_cases h61 : i < 6606
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 6606; omega)
              · 
                by_cases h62 : i < 6607
                · exact (by omega : 6606 = i) ▸ st_6606_ok
                · exact (by omega : 6607 = i) ▸ st_6607_ok
          · 
            by_cases h63 : i < 6611
            · 
              by_cases h64 : i < 6609
              · exact (by omega : 6608 = i) ▸ st_6608_ok
              · 
                by_cases h65 : i < 6610
                · exact (by omega : 6609 = i) ▸ st_6609_ok
                · exact (by omega : 6610 = i) ▸ st_6610_ok
            · 
              by_cases h66 : i < 6613
              · 
                by_cases h67 : i < 6612
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 6612; omega)
                · exact (by omega : 6612 = i) ▸ st_6612_ok
              · 
                by_cases h68 : i < 6615
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 6615; omega)
                · exact (by omega : 6615 = i) ▸ st_6615_ok
        · 
          by_cases h69 : i < 6634
          · 
            by_cases h70 : i < 6624
            · 
              by_cases h71 : i < 6619
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 6619; omega)
              · 
                by_cases h72 : i < 6621
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 6621; omega)
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 6624; omega)
            · 
              by_cases h73 : i < 6629
              · 
                by_cases h74 : i < 6626
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 6626; omega)
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 6629; omega)
              · 
                by_cases h75 : i < 6632
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 6632; omega)
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 6634; omega)
          · 
            by_cases h76 : i < 6639
            · 
              by_cases h77 : i < 6637
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 6637; omega)
              · 
                by_cases h78 : i < 6638
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 6638; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 6639; omega)
            · 
              by_cases h79 : i < 6642
              · 
                by_cases h80 : i < 6640
                · exact (by omega : 6639 = i) ▸ st_6639_ok
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 6642; omega)
              · 
                by_cases h81 : i < 6643
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 6643; omega)
                · exact (by omega : 6643 = i) ▸ st_6643_ok
      · 
        by_cases h82 : i < 6668
        · 
          by_cases h83 : i < 6654
          · 
            by_cases h84 : i < 6650
            · 
              by_cases h85 : i < 6645
              · exact (by omega : 6644 = i) ▸ st_6644_ok
              · 
                by_cases h86 : i < 6648
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 6648; omega)
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 6650; omega)
            · 
              by_cases h87 : i < 6652
              · 
                by_cases h88 : i < 6651
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 6651; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 6652; omega)
              · 
                by_cases h89 : i < 6653
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 6653; omega)
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 6654; omega)
          · 
            by_cases h90 : i < 6660
            · 
              by_cases h91 : i < 6656
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 6656; omega)
              · 
                by_cases h92 : i < 6658
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 6658; omega)
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 6660; omega)
            · 
              by_cases h93 : i < 6664
              · 
                by_cases h94 : i < 6662
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 6662; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 6664; omega)
              · 
                by_cases h95 : i < 6666
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 6666; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 6668; omega)
        · 
          by_cases h96 : i < 6680
          · 
            by_cases h97 : i < 6674
            · 
              by_cases h98 : i < 6670
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 6670; omega)
              · 
                by_cases h99 : i < 6672
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 6672; omega)
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 6674; omega)
            · 
              by_cases h100 : i < 6677
              · 
                by_cases h101 : i < 6676
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 6676; omega)
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 6677; omega)
              · 
                by_cases h102 : i < 6678
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 6678; omega)
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 6680; omega)
          · 
            by_cases h103 : i < 6687
            · 
              by_cases h104 : i < 6682
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 6682; omega)
              · 
                by_cases h105 : i < 6684
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 6684; omega)
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 6687; omega)
            · 
              by_cases h106 : i < 6694
              · 
                by_cases h107 : i < 6691
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 6691; omega)
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 6694; omega)
              · 
                by_cases h108 : i < 6697
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 6697; omega)
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 6701; omega)
  · 
    by_cases h109 : i < 6847
    · 
      by_cases h110 : i < 6782
      · 
        by_cases h111 : i < 6739
        · 
          by_cases h112 : i < 6718
          · 
            by_cases h113 : i < 6710
            · 
              by_cases h114 : i < 6704
              · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 6704; omega)
              · 
                by_cases h115 : i < 6707
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 6707; omega)
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 6710; omega)
            · 
              by_cases h116 : i < 6713
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 6713; omega)
              · 
                by_cases h117 : i < 6716
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 6716; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 6718; omega)
          · 
            by_cases h118 : i < 6726
            · 
              by_cases h119 : i < 6720
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 6720; omega)
              · 
                by_cases h120 : i < 6722
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 6722; omega)
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 6726; omega)
            · 
              by_cases h121 : i < 6731
              · 
                by_cases h122 : i < 6728
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 6728; omega)
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 6731; omega)
              · 
                by_cases h123 : i < 6735
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 6735; omega)
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 6739; omega)
        · 
          by_cases h124 : i < 6763
          · 
            by_cases h125 : i < 6748
            · 
              by_cases h126 : i < 6742
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 6742; omega)
              · 
                by_cases h127 : i < 6745
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 6745; omega)
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 6748; omega)
            · 
              by_cases h128 : i < 6756
              · 
                by_cases h129 : i < 6751
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 6751; omega)
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 6756; omega)
              · 
                by_cases h130 : i < 6760
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 6760; omega)
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 6763; omega)
          · 
            by_cases h131 : i < 6770
            · 
              by_cases h132 : i < 6765
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 6765; omega)
              · 
                by_cases h133 : i < 6767
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 6767; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 6770; omega)
            · 
              by_cases h134 : i < 6776
              · 
                by_cases h135 : i < 6773
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 6773; omega)
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 6776; omega)
              · 
                by_cases h136 : i < 6779
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 6779; omega)
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 6782; omega)
      · 
        by_cases h137 : i < 6823
        · 
          by_cases h138 : i < 6800
          · 
            by_cases h139 : i < 6791
            · 
              by_cases h140 : i < 6785
              · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 6785; omega)
              · 
                by_cases h141 : i < 6788
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 6788; omega)
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 6791; omega)
            · 
              by_cases h142 : i < 6794
              · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 6794; omega)
              · 
                by_cases h143 : i < 6797
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 6797; omega)
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 6800; omega)
          · 
            by_cases h144 : i < 6809
            · 
              by_cases h145 : i < 6803
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 6803; omega)
              · 
                by_cases h146 : i < 6806
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 6806; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 6809; omega)
            · 
              by_cases h147 : i < 6816
              · 
                by_cases h148 : i < 6812
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 6812; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 6816; omega)
              · 
                by_cases h149 : i < 6819
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 6819; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 6823; omega)
        · 
          by_cases h150 : i < 6836
          · 
            by_cases h151 : i < 6829
            · 
              by_cases h152 : i < 6827
              · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 6827; omega)
              · 
                by_cases h153 : i < 6828
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 6828; omega)
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 6829; omega)
            · 
              by_cases h154 : i < 6831
              · 
                by_cases h155 : i < 6830
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 6830; omega)
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 6831; omega)
              · 
                by_cases h156 : i < 6833
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 6833; omega)
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 6836; omega)
          · 
            by_cases h157 : i < 6842
            · 
              by_cases h158 : i < 6840
              · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 6840; omega)
              · 
                by_cases h159 : i < 6841
                · exact (by omega : 6840 = i) ▸ st_6840_ok
                · exact (by omega : 6841 = i) ▸ st_6841_ok
            · 
              by_cases h160 : i < 6844
              · 
                by_cases h161 : i < 6843
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 6843; omega)
                · exact (by omega : 6843 = i) ▸ st_6843_ok
              · 
                by_cases h162 : i < 6845
                · exact (by omega : 6844 = i) ▸ st_6844_ok
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 6847; omega)
    · 
      by_cases h163 : i < 6919
      · 
        by_cases h164 : i < 6881
        · 
          by_cases h165 : i < 6861
          · 
            by_cases h166 : i < 6854
            · 
              by_cases h167 : i < 6849
              · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 6849; omega)
              · 
                by_cases h168 : i < 6852
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 6852; omega)
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 6854; omega)
            · 
              by_cases h169 : i < 6856
              · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 6856; omega)
              · 
                by_cases h170 : i < 6858
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 6858; omega)
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 6861; omega)
          · 
            by_cases h171 : i < 6871
            · 
              by_cases h172 : i < 6864
              · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 6864; omega)
              · 
                by_cases h173 : i < 6868
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 6868; omega)
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 6871; omega)
            · 
              by_cases h174 : i < 6877
              · 
                by_cases h175 : i < 6874
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 6874; omega)
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 6877; omega)
              · 
                by_cases h176 : i < 6879
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 6879; omega)
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 6881; omega)
        · 
          by_cases h177 : i < 6899
          · 
            by_cases h178 : i < 6890
            · 
              by_cases h179 : i < 6884
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 6884; omega)
              · 
                by_cases h180 : i < 6887
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 6887; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 6890; omega)
            · 
              by_cases h181 : i < 6895
              · 
                by_cases h182 : i < 6892
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 6892; omega)
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 6895; omega)
              · 
                by_cases h183 : i < 6897
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 6897; omega)
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 6899; omega)
          · 
            by_cases h184 : i < 6908
            · 
              by_cases h185 : i < 6902
              · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 6902; omega)
              · 
                by_cases h186 : i < 6905
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 6905; omega)
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 6908; omega)
            · 
              by_cases h187 : i < 6914
              · 
                by_cases h188 : i < 6911
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 6911; omega)
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 6914; omega)
              · 
                by_cases h189 : i < 6916
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 6916; omega)
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 6919; omega)
      · 
        by_cases h190 : i < 6956
        · 
          by_cases h191 : i < 6941
          · 
            by_cases h192 : i < 6927
            · 
              by_cases h193 : i < 6921
              · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 6921; omega)
              · 
                by_cases h194 : i < 6924
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 6924; omega)
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 6927; omega)
            · 
              by_cases h195 : i < 6934
              · 
                by_cases h196 : i < 6931
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 6931; omega)
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 6934; omega)
              · 
                by_cases h197 : i < 6937
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 6937; omega)
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 6941; omega)
          · 
            by_cases h198 : i < 6947
            · 
              by_cases h199 : i < 6943
              · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 6943; omega)
              · 
                by_cases h200 : i < 6945
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 6945; omega)
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 6947; omega)
            · 
              by_cases h201 : i < 6951
              · 
                by_cases h202 : i < 6949
                · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 6949; omega)
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 6951; omega)
              · 
                by_cases h203 : i < 6953
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 6953; omega)
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 6956; omega)
        · 
          by_cases h204 : i < 6979
          · 
            by_cases h205 : i < 6965
            · 
              by_cases h206 : i < 6958
              · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 6958; omega)
              · 
                by_cases h207 : i < 6961
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 6961; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 6965; omega)
            · 
              by_cases h208 : i < 6972
              · 
                by_cases h209 : i < 6968
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 6968; omega)
                · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 6972; omega)
              · 
                by_cases h210 : i < 6976
                · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 6976; omega)
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 6979; omega)
          · 
            by_cases h211 : i < 6989
            · 
              by_cases h212 : i < 6982
              · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 6982; omega)
              · 
                by_cases h213 : i < 6985
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 6985; omega)
                · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 6989; omega)
            · 
              by_cases h214 : i < 6996
              · 
                by_cases h215 : i < 6992
                · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 6992; omega)
                · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 6996; omega)
              · 
                by_cases h216 : i < 6999
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 6999; omega)
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 7000; omega)

end NarP13

end XYXAvoid
