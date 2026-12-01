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
# Shared Narayana Library Verification Part 19 (states 9500..9999)
-/

@[expose] public section

namespace XYXAvoid

section NarP19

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

private def st_9500 : NState := [(NF [0,0] [[0,1,0,1]] [] [] 6 5),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t1 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9432 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 9433 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9433 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DN (SW 9436 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9433 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DN (SW 9436 1 0 2 0 [4,3,5,1,0,2,7,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9436 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 9621 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DN (SW 179 1 0 0 0 [7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 179 0 0 0 0 [6,0,2])) (DN (SW 179 0 0 0 0 [6,0,2]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1545 0 2 0 0 [3,0,1,2,4,7])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 179 0 0 0 0 [3,0,1])) (DN (SW 179 0 0 0 0 [3,0,1]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t1_ok : checkNarTree certNarTbl st_9500 1 t1 = true := rfl
private def t0 : NarTree := FR 0 t1 (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7])) (DN (SW 179 2 0 0 0 [1,7,5]))) (DL 1)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t0_ok : checkNarTree certNarTbl st_9500 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_9500_ok : ∃ st tr, certNarTbl.get 9500 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9500) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl0 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 9433 0 2 1 0 [0,2,1,6,8,7,3,5,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9433 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 9436 2 0 1 0 [8,6,7,2,0,1,5,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1545 0 2 0 0 [3,0,1,2,4,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 179 0 0 0 0 [3,0,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9433 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7]))) (DL 1))) (DL 0))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl0_ok : checkNarSlice certNarTbl 9501 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9434 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 465 1 0 0 0 [4,3,0]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)) (SB (SW 1003 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9438 1 0 2 0 [4,3,5,1,0,2,7,6,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1123 1 0 0 0 [7,4,5,3,6]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9437 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 9503 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2556 0 2 1 0 [0,2,1,8,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2556 1 2 0 0 [4,5,3,8,0]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2557 2 0 1 0 [8,6,7,0,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1572 0 1 0 0 [6,2,0,1,5,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2556 1 2 0 0 [4,5,3,8,0]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1073 0 1 0 0 [6,0,7,5,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 1073 0 2 0 0 [3,0,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 9506 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9469 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 2556 0 1 2 0 [0,1,2,4,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2556 0 2 1 0 [0,2,1,8,4])) (DN (SW 2557 0 1 2 0 [0,1,2,4,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2556 1 2 0 0 [4,5,3,8,0])) (DN (SW 2557 1 0 2 0 [4,3,5,0,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2557 2 0 1 0 [8,6,7,0,4])) (DN (SW 2581 0 1 2 0 [0,1,2,4,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 9508 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9471 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3325 0 1 2 0 [0,1,2,4,5,8]))) (BP 2 (DN (SW 9470 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9476 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9476 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 8 0))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3330 2 0 1 0 [8,6,7,0,1,4])) (DG 8 0)))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (SB (SW 1264 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (SB (SW 1774 0 1 0 0 [6,6,2,1,7,7,3])) (DF 8) (DF 8) (DF 2)) (SB (SW 1205 0 2 0 0 [3,1,2,4,5,6])) (DF 4) (DF 4) (DF 4) (SB (SW 1267 0 2 0 0 [3,1,2,4,5,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 1205 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (SB (SW 1267 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4599 2 0 1 0 [8,6,7,2,0,1,4]))) (BP 2 (DG 2 1) (DN (SW 9452 2 0 1 0 [8,6,7,2,0,1,5,3,4])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 9455 2 0 1 0 [8,6,7,2,0,1,5,3,4]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 9455 2 1 0 0 [8,7,6,5,4,3,2,1,0])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3315 2 0 1 0 [8,6,7,0,1,4]))))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 1774 0 1 0 0 [6,6,2,1,7,7,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)) (DF 7) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 9509 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9472 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (SB (SW 51 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9446 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 8 0)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 6230 1 0 2 0 [4,3,5,1,0,2,6,8])) (DG 8 0)))) (BP 1 (DG 1 1) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 1267 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DG 1 0)) (DL 3)))) (DF 1) (DF 4) (DF 1) (DF 4)) (DF 5) (SB (SW 1266 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 8) (DF 2)) (SB (SW 78 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 9447 1 0 2 0 [4,3,5,1,0,2,7,6,8]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4593 1 0 2 0 [4,3,5,1,0,2,6]))))) (BP 1 (DG 1 1) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 9511 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9474 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 2566 0 1 2 0 [0,1,2,4,8]))) (BP 2 (DN (SW 9473 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3327 2 1 0 0 [8,7,6,4,3,0])) (DG 8 0))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (SB (SW 883 0 1 0 0 [6,2,1,7,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1027 0 1 0 0 [6,0,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 5) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 1171 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (SB (SW 1390 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4598 2 1 0 0 [8,7,6,4,3,2,0]))) (BP 2 (DG 2 1) (DN (SW 9453 2 0 1 0 [8,6,7,2,0,1,5,3,4])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3312 2 1 0 0 [8,7,6,4,3,0])))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1027 0 1 0 0 [6,0,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 9514 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9475 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6240 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (BP 2 (DN (SW 4608 0 2 1 0 [0,2,1,8,7,5,4])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3326 0 2 1 0 [0,2,1,8,7,4])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4608 0 1 2 0 [0,1,2,4,5,7,8])) (DN (SW 3326 0 1 2 0 [0,1,2,4,5,8]))) (BP 2 (DN (SW 9477 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4612 1 0 2 0 [4,3,5,1,0,6,8])) (DG 8 0))) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (SB (SW 1267 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DG 2 0)) (DL 6)))) (DF 5) (DF 8) (DF 2)) (DF 4) (SB (SW 1267 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DG 1 0)) (DL 3))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 7) (DF 2))) (DF 4) (DF 4) (DF 1)) (SB (SW 1502 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (SB (SW 1513 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 9516 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3317 2 0 1 0 [8,6,7,0,5,4]))) (BP 2 (DG 2 1) (DN (SW 9456 2 0 1 0 [8,6,7,2,0,1,5,3,4])))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4596 2 0 1 0 [8,6,7,2,0,3,4])))) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 7) (DF 1) (DF 1) (DF 5) (DF 4) (DF 4) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9482 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4609 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 7) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 1)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2565 1 0 2 0 [4,3,5,0,8])) (DG 2 1)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,3,6,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 7) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 9518 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2567 0 1 2 0 [0,1,2,4,8])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 6232 1 0 2 0 [4,3,5,1,0,2,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4597 1 0 2 0 [4,3,5,1,0,7,6]))))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9483 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 51 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9445 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 1483 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1130 0 2 0 0 [3,0,1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1583 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1583 2 1 0 0 [1,5,6,0,4,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 9521 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9444 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 1806 1 0 0 0 [7,4,5,3,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 778 0 1 0 0 [6,7,4,5]))) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1806 2 0 0 0 [4,7,6,5,3,2,1])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 778 0 2 0 0 [3,4,7,6]))) (DG 2 0)) (DG 1 0)) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1931 1 2 0 0 [0,3,2,4,1,6,7,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9479 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 9478 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1130 0 1 0 0 [6,0,2,1,7])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1088 0 2 0 0 [3,2,4,7,6])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1088 1 2 0 0 [0,4,1,7,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 9525 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9481 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 9480 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 9480 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 4610 0 1 2 0 [0,1,2,3,4,5,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 1088 0 1 0 0 [6,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1569 0 1 0 0 [6,0,2,1,7,4])) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1088 0 2 0 0 [3,2,4,7,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1569 0 2 0 0 [3,0,1,2,4,7])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 3))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9449 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (SB (SW 1769 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1769 2 0 0 0 [4,4,6,5,3,2,1])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 9527 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4591 1 2 0 0 [4,5,3,7,8,6,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (SB (SW 1390 2 0 0 0 [4,6,5,3,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [3,0])) (DG 2 1)) (DG 2 0)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,4,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9450 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 8 0)))) (DG 1 0)) (DG 0 0)))) (DF 2) (SB (SW 1769 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 8) (DF 2)) (SB (SW 1513 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 1862 0 2 0 0 [3,3,1,2,4,4,5])) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,4,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 9451 1 0 2 0 [4,3,5,1,0,2,7,6,8]))))) (DG 1 0)) (DG 0 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 9529 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9503 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2577 1 2 0 0 [4,5,3,8,0])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4611 0 1 2 0 [0,1,2,3,4,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 0) (SB (SW 688 1 2 0 0 [0,2,4,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,3,4,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl13_ok : checkNarSlice certNarTbl 9532 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9505 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3328 2 1 0 0 [8,7,6,4,2,0])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3329 2 1 0 0 [8,7,6,5,4,0])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3328 0 1 2 0 [0,1,2,4,6,8])) (DN (SW 3329 0 1 2 0 [0,1,2,3,4,8]))) (BP 2 (DN (SW 6242 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0))) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (SB (SW 1390 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [6,0])) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 2) (DF 8) (DF 2)) (DF 0) (SB (SW 1390 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 2 0 0 0 [1,7])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9504 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2569 0 1 2 0 [0,1,2,4,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 9533 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9524 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3331 1 0 2 0 [4,3,5,1,2,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3331 0 1 2 0 [0,1,2,3,5,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3372 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,3,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 9535 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,3,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1)) (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3373 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3373 0 1 2 0 [1,2,3,5,6,7]))) (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0))) (DG 4 0))) (DG 0 0)))) (DF 2) (SB (SW 1513 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,3])) (DF 2) (DF 8) (DF 2)) (DF 1) (SB (SW 1513 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 1862 0 2 0 0 [3,3,1,2,4,4,5])) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1513 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,2,4,1,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 9536 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9525 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3333 0 1 2 0 [0,1,2,3,5,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1806 1 0 0 0 [7,4,5,3,6,1,2])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1806 2 0 0 0 [4,7,6,5,3,2,1])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 9491 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9491 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 5 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,2,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 9537 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9527 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0)))) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1088 0 1 0 0 [6,1,7,4,5])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 0 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1088 0 2 0 0 [3,2,4,7,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3332 2 0 1 0 [8,6,7,2,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9492 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 5 1)) (DG 2 0)))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 9539 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4616 1 2 0 0 [4,5,3,8,6,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9491 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,2,4,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 9526 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3332 1 0 2 0 [4,3,5,1,2,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3332 0 1 2 0 [0,1,2,3,5,6]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,3,5,6,7])))))) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,3,6,6,1])) (DF 8) (DF 2)) (SB (SW 168 2 0 0 0 [4,6,7])) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 9541 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 9526 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 3332 1 0 2 0 [4,3,5,1,2,7])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3332 0 1 2 0 [0,1,2,3,5,6])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3358 1 0 2 0 [3,5,1,2,7,6])))))) (DG 0 0)))) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,3,6,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 1483 0 1 0 0 [6,2,1,7,3,5]))) (BP 1 (DG 4 0) (DG 5 0))) (DG 2 0)) (BP 0 (DG 2 0) (DG 0 0))))) (DF 2)) (DF 7) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 3418 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)))) (DG 0 0)))) (DF 0) (SB (SW 1518 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1)))))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)) (SB (SW 1315 2 0 0 0 [4,6,7,3,1,0])) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1))
]
private theorem sl20_ok : checkNarSlice certNarTbl 9543 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,3,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 1427 0 2 0 0 [3,1,0,2,4,7])) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (SB (SW 1742 1 2 0 0 [0,0,2,4,1,6,5])) (DF 0) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 9526 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3332 1 0 2 0 [4,3,5,1,2,7])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3332 0 1 2 0 [0,1,2,3,5,6])))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,3,5,6,7])))) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,3])) (DF 8) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 9545 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9526 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3332 1 0 2 0 [4,3,5,1,2,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3332 0 1 2 0 [0,1,2,3,5,6])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3375 0 1 2 0 [1,2,3,5,6,7])))) (DG 4 0))) (DG 0 0)))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,3])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,3,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 0 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 9547 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 3418 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3373 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 1) (SB (SW 1727 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 49 0 0 0 0 [3,0]))) (DG 2 0)) (DG 0 0))))) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1727 1 2 0 0 [0,0,2,4,1,6,5])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8))
]
private theorem sl23_ok : checkNarSlice certNarTbl 9548 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (SB (SW 1728 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1728 1 2 0 0 [0,0,2,4,1,6,5])) (DF 0) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,2,4,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 9527 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [3,5,1,2,7,6])))))) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 5) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 9549 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 9527 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1))))) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DN (SW 1088 0 1 0 0 [6,1,7,4,5])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 0 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 5) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 3332 2 0 1 0 [8,6,7,2,1,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 2 0 1 0 [6,7,2,1,5,3]))) (DG 2 0)))) (DG 0 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 49 0 0 0 0 [3,0]))) (DG 2 0)) (DG 0 0))))) (DF 4) (DF 1)) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3332 2 0 1 0 [8,6,7,2,1,5])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 9551 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9527 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3421 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0)))) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1088 0 1 0 0 [6,1,7,4,5])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 0 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1088 0 2 0 0 [3,2,4,7,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (DF 0) (SB (SW 1568 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4))
]
private theorem sl26_ok : checkNarSlice certNarTbl 9554 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1567 2 1 0 0 [1,5,6,0,4,2])) (DF 0) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1577 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,2,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 9556 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 9526 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (BP 2 (DG 8 0) (DN (SW 3332 2 1 0 0 [8,7,6,5,3,2]))))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,7,6,1]))) (BP 2 (DG 5 1) (DN (SW 3374 1 2 0 0 [5,3,7,6,1,2])))))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3358 1 2 0 0 [5,3,7,6,1,2]))))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (BS 2 (DL 1) (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3])))))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 1483 1 2 0 0 [0,2,4,1,6,5]))) (BP 2 (DG 7 0) (DG 5 0)))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 9527 1 0 2 0 [4,3,5,1,0,2,7,6,8]))))) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3419 2 1 0 0 [7,6,5,3,2,1])))))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (DL 1) (BP 2 (DG 7 0) (DN (SW 1088 1 2 0 0 [0,4,1,7,5]))))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl28_ok : checkNarSlice certNarTbl 9558 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 9527 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 2 1)))) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 3421 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 1088 1 0 0 0 [7,3,6,0,2]))) (BP 1 (DG 4 0) (DG 5 0))) (DG 2 0))))) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DG 3 0) (BS 2 (DL 1) (BP 2 (DN (SW 1088 1 2 0 0 [0,4,1,7,5])) (DR 1)))) (BP 1 (DG 3 0) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 3332 2 1 0 0 [8,7,6,5,3,2]))) (DG 2 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3374 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3358 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 7 0) (DG 5 0)) (DL 1))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl29_ok : checkNarSlice certNarTbl 9560 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3332 2 1 0 0 [8,7,6,5,3,2])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3374 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3358 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 9492 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 2 0))) (DG 1 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 2 0)) (DL 0)))) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 9492 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 9562 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9492 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1131 1 2 0 0 [0,2,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3418 1 0 2 0 [3,5,1,2,7,6]))) (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5]))))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 1 2 0 [1,2,3,5,6,7]))) (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2])))))) (DG 0 0)) (DL 0))) (SB (SW 1208 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)) (SB (SW 1208 2 0 0 0 [4,6,5,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)))) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 1052 0 2 0 0 [3,0,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 9565 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3332 0 1 2 0 [0,1,2,3,5,6]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3380 1 0 2 0 [3,5,1,2,7,6])))))) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1255 0 1 0 0 [6,6,2,1,7,3])) (DF 2) (DF 2)) (SB (SW 168 2 0 0 0 [4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)))) (DG 0 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 936 2 0 0 0 [4,6,7,3,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 9568 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))))))) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 3463 0 1 2 0 [1,2,3,5,6,7]))))))))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9431 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (SB (SW 1930 0 1 0 0 [6,0,2,1,7,3,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4]))) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 9573 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9439 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (SB (SW 1478 1 0 0 0 [7,5,3,6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1546 0 1 0 0 [6,0,2,1,7,4]))) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1478 2 0 0 0 [4,6,5,3,0,1])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1546 0 2 0 0 [3,0,1,2,4,7]))) (DG 2 0))) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9435 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4]))) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9440 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1546 0 1 0 0 [6,0,2,1,7,4]))) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1546 0 2 0 0 [3,0,1,2,4,7]))) (DG 2 0))) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 9577 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9443 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (SB (SW 1931 0 1 0 0 [6,0,2,1,7,3,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1573 0 1 0 0 [6,0,2,1,7,4]))) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1931 0 2 0 0 [3,0,1,2,4,5,7,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1573 0 2 0 0 [3,0,1,2,4,7]))) (DG 2 0))) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1931 1 2 0 0 [0,3,2,4,1,6,7,5])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1573 1 2 0 0 [0,3,2,4,1,7]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9508 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1585 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 9580 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9506 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1585 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 1085 0 2 0 0 [3,0,4,7,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1085 1 2 0 0 [0,3,1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9507 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1085 0 1 0 0 [6,0,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1085 0 2 0 0 [3,0,4,7,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1086 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 9526 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3332 1 0 2 0 [4,3,5,1,2,7]))))))) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3332 0 1 2 0 [0,1,2,3,5,6]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,3,5,6,7]))))))))) (DF 8) (DF 8) (DF 2) (DF 2) (DF 8) (TR (D (BS 0 (DL 6) (BP 0 (DG 0 0) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 49 0 0 0 0 [6,0])))))))) (DF 8) (DF 2)) (SB (SW 168 2 0 0 0 [4,6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 168 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 9582 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 3418 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))))) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))))))) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)) (SB (SW 1207 0 2 0 0 [3,1,2,4,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 1207 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 9527 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [3,5,1,2,7,6]))))))))) (DF 5) (DF 8) (DF 2) (DF 2) (DF 8) (DF 5) (DF 8) (DF 2)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 5) (DF 4) (DF 1)) (SB (SW 168 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 3332 2 0 1 0 [8,6,7,2,1,5]))) (DG 2 0))))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0))))))) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (TR (D (BS 0 (DL 3) (BP 0 (DG 0 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 49 0 0 0 0 [3,0]))) (DG 2 0)))))) (DF 4) (DF 1)) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8)) (SB (SW 168 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 9585 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 3463 0 1 2 0 [1,2,3,5,6,7]))))))))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)) (SB (SW 1319 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4619 0 1 2 0 [0,1,2,3,4,5,8])) (DG 8 0))) (DG 4 0)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (DF 2) (SB (SW 906 1 0 0 0 [7,4,6,2,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 4)) (SB (SW 1267 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 9520 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 9588 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3336 0 1 2 0 [0,1,2,4,5,8])) (DG 8 0)))) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 1077 0 1 0 0 [6,2,0,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 1769 1 2 0 0 [0,0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 9521 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3337 0 1 2 0 [0,1,2,4,5,8])) (DG 8 0))) (DG 4 0)))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 2) (SB (SW 1769 0 1 0 0 [6,6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 1) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 1513 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 9496 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 2 0))) (DG 1 0))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 900 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 9592 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9484 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9485 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6244 0 2 1 0 [0,2,1,6,8,7,3,5]))) (DG 2 0)) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 900 0 2 0 0 [3,0,2,4,7])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9486 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9487 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 9596 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9490 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9488 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9493 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9494 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9495 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9497 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 9601 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9498 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9499 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9501 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9500 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9502 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 9607 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 2 0 0 [0,2,6,8])) (DG 8 0)) (BP 2 (DN (SW 6255 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 8 0))) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (SB (SW 1264 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (SB (SW 1774 0 1 0 0 [6,6,2,1,7,7,3])) (DF 8) (DF 8) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,8])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,7])) (DG 8 0)) (BP 2 (DN (SW 4625 0 1 2 0 [0,1,2,3,4,5,8])) (DG 8 0))) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 44 0 0 0 0 [6,0])) (DG 4 0))) (DG 0 0)) (DL 6)))) (DF 5) (DF 8) (DF 2)) (DF 4) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 44 0 0 0 0 [3,0])) (DR 4))) (DG 0 0)) (DL 3))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 7) (DF 2))) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 9612 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 6262 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DG 0 0)))) (DF 8) (SB (SW 1264 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 8) (DF 8) (DF 8) (DF 2)) (DF 4) (SB (SW 10 0 0 0 0 [3,0])) (DF 4) (DF 4) (SB (SW 1267 0 2 0 0 [3,1,2,4,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 10 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 1267 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 4629 0 1 2 0 [0,1,2,3,4,5,8])) (DG 8 0))) (DG 4 0))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)))) (DF 5) (SB (SW 1267 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 8) (DF 5) (DF 8) (DF 2)) (DF 4) (SB (SW 1267 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (SB (SW 66 1 0 0 0 [2,3])) (DF 0) (DF 0) (SB (SW 1513 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 9614 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [0,1,4])) (DG 2 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1)) (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [0,3])) (DG 5 1)) (BP 2 (DN (SW 218 0 1 0 0 [0,3])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [0,6])) (DG 8 0)) (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0))) (DG 4 0))) (DG 0 0)))) (DF 2) (SB (SW 176 0 0 0 0 [6,2,0])) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,3])) (DF 2) (DF 8) (DF 2)) (DF 1) (SB (SW 176 0 0 0 0 [3,1,0])) (DF 1) (DF 1) (SB (SW 1862 0 2 0 0 [3,3,1,2,4,4,5])) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,2,4,1,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 9616 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 496 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 218 0 1 0 0 [0,3])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0))) (DG 4 0))) (DG 0 0)))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [8,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [0,3])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (SB (SW 176 0 0 0 0 [3,1,0])) (DF 1) (DF 1) (SB (SW 45 2 0 0 0 [4,7])) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 45 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 9617 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [8,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 45 2 0 0 0 [4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1577 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (SB (SW 45 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3447 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (SB (SW 179 0 0 0 0 [6,0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 179 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 9619 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0))) (DG 4 0))) (DG 0 0)))) (DF 2) (SB (SW 1513 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (SB (SW 1513 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1513 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (SB (SW 1510 0 2 0 0 [3,1,0,2,6,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1510 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1577 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3447 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 0)))) (DF 2) (SB (SW 179 0 0 0 0 [6,0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 179 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 9622 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9581 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (BP 0 (DG 0 0) (DR 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1585 0 1 0 0 [6,2,1,7,3,5])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (BP 0 (DG 0 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1585 0 2 0 0 [3,1,2,4,5,6])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (BP 0 (DG 0 0) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,2,4,1,6,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9581 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1585 0 1 0 0 [6,2,1,7,3,5])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1585 0 2 0 0 [3,1,2,4,5,6])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,2,4,1,6,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 9626 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9588 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9574 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9573 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9575 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9578 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 9628 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9579 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9580 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (BP 0 (DG 0 0) (DR 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1931 0 1 0 0 [6,0,2,1,7,3,4,5])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (BP 0 (DG 0 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1931 0 2 0 0 [3,0,1,2,4,5,7,6])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (BP 0 (DG 0 0) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1931 1 2 0 0 [0,3,2,4,1,6,7,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 10223 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 9634 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (SB (SW 1146 0 1 0 0 [0,7,3,4,8,5])) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (SB (SW 24 1 0 0 0 [7,5])) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1653 0 1 0 0 [0,1,3,2,7,5,6]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6267 2 1 0 0 [9,8,7,5,4,3,2,1])) (DG 5 1))) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4))
]
private theorem sl52_ok : checkNarSlice certNarTbl 9637 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10231 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (SB (SW 1649 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [6,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4630 1 0 2 0 [4,3,5,1,8,7,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0))))))) (DF 6) (DF 3) (SB (SW 90 0 0 0 0 [0,1,3])) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 1656 0 1 0 0 [0,1,3,2,4,7,5]))) (DF 4) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 6) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 9640 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10216 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5243 0 1 2 0 [0,1,2,3,4,5,7,9])) (DG 5 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1)))))))) (DF 3) (DF 8) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 51 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1658 0 2 0 0 [0,1,2,3,4,7,6]))) (SB (SW 198 1 0 0 0 [4,8,8,6])) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [4,8,6]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1632 0 1 0 0 [0,6,1,2,7,4,5]))) (SB (SW 198 2 0 0 0 [5,4,4,7])) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])))
]
private theorem sl54_ok : checkNarSlice certNarTbl 9643 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7438 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 2 1))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7427 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 2 1))) (DG 5 0)))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0)))))) (DF 2) (SB (SW 1640 0 1 0 0 [0,7,2,1,3,5,6])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 8) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 170 2 0 0 0 [5,4,7])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 288 0 1 0 0 [0,2,4])) (DG 7 0)) (DG 5 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4995 2 1 0 0 [6,9,8,7,5,4,3,1])) (DG 9 0)) (DG 5 0)) (DG 4 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 9) (DF 6) (DF 6) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5544 2 0 1 0 [6,9,7,8,1,5,3,4]))) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 1805 2 1 0 0 [4,7,5,6,0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 2 0 0 0 [5,4])) (DF 2) (DF 2) (DF 2))
]
private theorem sl55_ok : checkNarSlice certNarTbl 9646 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10187 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 7) (DF 2) (DF 7) (DF 2) (DF 9) (DF 2) (DF 2) (DF 7)) (SB (SW 1622 1 2 0 0 [2,0,4,5,6,1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7 1 0 0 0 [0,4])) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7241 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1648 1 0 0 0 [3,5,6,4,0,7,1])) (DF 2) (DF 2) (DF 2)) (SB (SW 883 1 2 0 0 [0,3,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7245 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1648 1 0 0 0 [3,5,6,4,0,7,1])) (DF 2)) (SB (SW 1646 1 2 0 0 [2,4,3,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10188 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)) (SB (SW 1882 1 2 0 0 [2,0,4,3,5,1,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 88 1 0 0 0 [3,7,5])) (DF 2))
]
private theorem sl56_ok : checkNarSlice certNarTbl 9649 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7246 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 2 1))) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 2) (SB (SW 1648 1 0 0 0 [3,5,6,4,0,7,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10189 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (SB (SW 88 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7252 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 805 0 1 0 0 [0,7,1,3,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 688 1 2 0 0 [0,3,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 183 2 0 0 0 [5,4,4,7])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7254 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 805 0 1 0 0 [0,7,1,3,6])) (DF 2)) (SB (SW 1173 1 2 0 0 [2,3,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 172 2 0 0 0 [5,4,7])) (DF 1) (DF 1) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 9653 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10190 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1157 0 2 0 0 [0,3,2,4,7,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1612 1 2 0 0 [2,0,3,5,1,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 183 1 0 0 0 [3,7,7,5])) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10191 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 51 2 0 0 0 [4,6])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 183 1 0 0 0 [3,7,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7265 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 9 0))) (DG 5 0)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0)))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1157 0 2 0 0 [0,3,2,4,7,6])) (DF 1)) (SB (SW 1507 2 1 0 0 [1,8,6,7,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 172 1 0 0 0 [3,7,5])) (DF 2))
]
private theorem sl58_ok : checkNarSlice certNarTbl 9657 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 5164 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 9 0))) (DR 4)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (SB (SW 44 0 0 0 0 [0,2])) (DF 4) (DF 4) (SB (SW 830 0 2 0 0 [0,2,4,6,7])) (DF 4) (DF 4) (DF 4)) (DF 9) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 9) (DF 9) (DF 9) (DF 3)) (DF 0) (SB (SW 6 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 6262 1 0 2 0 [5,4,6,2,1,3,8,9])) (DR 7))) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 7) (SB (SW 533 0 1 0 0 [0,3,7,5])) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (DF 5) (SB (SW 1 2 0 0 0 [5,6])) (DF 5) (DF 5) (SB (SW 49 2 0 0 0 [6,7])) (DF 5) (DF 5) (DF 5)) (DF 0) (SB (SW 1 2 0 0 0 [1,5])) (DF 0) (DF 0) (SB (SW 169 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 7294 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [0,3])) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 203 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 9660 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2852 2 0 1 0 [6,9,7,8,1,4]))) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 905 1 2 0 0 [0,2,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [0,3,2])) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7295 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DR 6))) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 50 2 0 0 0 [4,5])) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 4) (SB (SW 1 2 0 0 0 [4,5])) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [5,7])) (DF 4) (DF 4) (DF 4))
]
private theorem sl60_ok : checkNarSlice certNarTbl 9663 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 303 0 1 0 0 [0,2,4])) (DG 3 1)) (BP 2 (DN (SW 303 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,8])) (DR 7)) (BP 2 (DN (SW 7081 1 2 0 0 [4,5,6,7,9,8,0,3,1])) (DR 7))) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 71 0 0 0 0 [7,0,3])) (DF 3) (DF 3) (SB (SW 26 1 0 0 0 [4,8])) (DF 3) (DF 7) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (SB (SW 71 2 0 0 0 [4,5,7])) (DF 2) (DF 4) (DF 4)) (DF 0) (SB (SW 71 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 5166 0 1 2 0 [0,1,2,3,4,6,7,9])) (DG 9 0)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 830 0 2 0 0 [0,2,4,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 6) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 9) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 9665 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4619 1 0 2 0 [5,4,6,2,1,3,9])) (DR 7)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 6) (SB (SW 237 0 1 0 0 [0,3,7])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 7) (DF 3)) (SB (SW 49 2 0 0 0 [6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 169 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 5168 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 203 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 4190 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 247 2 1 0 0 [4,5,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 82 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4))
]
private theorem sl62_ok : checkNarSlice certNarTbl 9667 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7298 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DR 6)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 49 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7299 0 1 2 0 [0,1,2,3,4,5,6,7,9]))))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 8) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 4629 0 2 1 0 [1,3,2,7,9,8,5])) (DG 9 0))) (DR 4))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DR 4))) (DR 0)))) (DF 4) (SB (SW 830 0 2 0 0 [0,2,4,6,7])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 6) (SB (SW 49 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 9) (DF 6) (DF 9) (DF 3)) (DF 0) (SB (SW 1 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 169 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 5169 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 8) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 203 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 9670 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2898 0 2 1 0 [0,6,7,9,8,4]))) (DG 5 0)) (DG 4 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)))) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 858 2 1 0 0 [4,5,0,1,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (SB (SW 82 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7303 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7320 0 2 1 0 [0,1,3,7,9,8,4,5,6])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 814 0 2 0 0 [0,4,2,3,8])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 88 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7308 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7338 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1176 0 1 0 0 [0,3,4,7,5,6])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 688 0 2 0 0 [0,2,3,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 183 2 0 0 0 [5,1,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 9674 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10193 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 7350 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0)))) (DG 2 0)) (DR 0)))) (DF 7) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1176 0 1 0 0 [0,3,4,7,5,6])) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 1173 0 2 0 0 [0,2,3,6,8,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7316 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 5179 0 1 2 0 [0,1,2,4,5,6,8,9])))) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 7) (SB (SW 814 0 1 0 0 [0,7,3,2,5])) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 88 1 0 0 0 [4,8,5])) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10194 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 7) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1174 0 1 0 0 [0,3,2,7,4,5])) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 9677 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 3921 0 2 1 0 [0,1,3,7,9,8,4])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5196 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 3 1)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1)))) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 1176 0 1 0 0 [0,3,4,7,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7323 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 88 1 0 0 0 [4,8,5])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7317 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 7352 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0)) (DG 7 1))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 9 0)) (DG 7 1))) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (SB (SW 883 2 0 0 0 [4,7,6,3,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 86 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (SB (SW 1639 1 2 0 0 [1,0,2,3,4,7,5])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (DF 9) (DF 6) (DF 7) (DF 6))
]
private theorem sl66_ok : checkNarSlice certNarTbl 9680 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10196 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7351 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0)))) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (SB (SW 1612 0 2 0 0 [0,3,2,5,4,8,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 86 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (SB (SW 1640 1 2 0 0 [1,0,2,3,4,7,5])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 6) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10197 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5197 0 1 2 0 [0,1,2,3,4,5,7,9])) (DG 5 1)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1)))) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10198 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 1647 2 1 0 0 [4,7,5,6,0,3,2])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (DF 9) (DF 6) (DF 7) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl67_ok : checkNarSlice certNarTbl 9683 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7338 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1177 0 1 0 0 [0,3,4,7,5,6])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 183 2 0 0 0 [5,1,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 7350 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0))) (DR 4)) (DG 2 0)) (DR 0)))) (DF 6) (DF 9) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 1177 0 1 0 0 [0,3,4,7,5,6])) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5196 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 1177 0 1 0 0 [0,3,4,7,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 9686 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7352 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0)) (DG 7 1)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 9 0)) (DG 7 1)) (DR 3)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 90 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (SB (SW 1889 2 1 0 0 [4,7,5,6,1,0,3,2])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 5) (DF 5) (DF 9) (DF 6) (DF 7) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7351 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))) (DR 3)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 173 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (SB (SW 1785 2 1 0 0 [4,7,5,1,0,3,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 6) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10199 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1878 2 1 0 0 [4,7,5,6,0,3,2,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 3 0 0 0 0 [0,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 2 2 0 0 0 [5,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl69_ok : checkNarSlice certNarTbl 9689 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5190 0 2 1 0 [0,1,3,2,7,9,8,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7341 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 7344 0 1 2 0 [0,1,2,3,4,5,6,8,9])))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 7) (SB (SW 688 0 1 0 0 [0,3,2,6])) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1175 0 2 0 0 [0,2,3,5,4,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 6264 0 1 2 0 [1,2,3,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1416 0 2 0 0 [0,2,3,4,7,6])) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 9692 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7344 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1473 1 0 0 0 [8,6,5,7,2,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 54 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7343 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 84 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [6,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10206 1 2 0 0 [3,5,4,6,8,9,7,0,2,1])) (DG 9 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 88 2 0 0 0 [5,4,8])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 9) (DF 5) (DF 5) (DF 5))
]
private theorem sl71_ok : checkNarSlice certNarTbl 9695 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10200 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 84 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7347 0 1 2 0 [0,1,2,3,4,5,6,7,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1805 2 1 0 0 [4,7,5,6,0,2,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 3 0 0 0 0 [0,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 2 0 0 0 [5,4])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10201 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1649 2 1 0 0 [4,7,5,6,0,2,1])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 9) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 88 2 0 0 0 [5,4,8])) (DF 2) (DF 2) (DF 2))
]
private theorem sl72_ok : checkNarSlice certNarTbl 9698 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7348 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1810 1 2 0 0 [0,2,1,3,4,7,5])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 172 2 0 0 0 [5,4,8])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4631 1 0 2 0 [4,3,5,1,8,7,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7353 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 7355 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 9 0))))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0))))) (DR 0)))) (DF 6) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1175 0 1 0 0 [0,3,2,4,7,6])) (DF 3)) (DF 4) (SB (SW 1173 0 2 0 0 [0,2,3,6,8,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 2 0 0 0 [6,5,8])) (DF 2)) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 9701 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7355 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 3 1))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1475 0 1 0 0 [7,1,2,8,6,5])) (DG 5 0))) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 54 2 0 0 0 [5,7])) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7354 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5200 0 2 1 0 [0,1,3,2,7,9,5,6])) (DG 3 1))))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))))) (DR 0)))) (DF 3) (SB (SW 1175 0 1 0 0 [0,3,2,4,7,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 8) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7354 0 1 2 0 [0,1,2,3,4,6,7,8,9])) (DG 3 1))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)))) (DF 3) (SB (SW 1416 0 1 0 0 [0,3,2,7,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 51 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 9704 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7356 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 7363 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0)) (DG 7 1)))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 9 0)) (DG 7 1)))) (DR 0)))) (DF 3) (SB (SW 883 2 0 0 0 [4,7,6,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 88 2 0 0 0 [5,4,8])) (DF 2)) (DF 0) (SB (SW 90 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (SB (SW 1650 2 1 0 0 [4,7,5,6,1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 5) (DF 9) (DF 5) (DF 7) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10202 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7362 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))))) (DR 0)))) (DF 3) (SB (SW 1612 0 2 0 0 [0,3,2,5,4,8,7])) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 172 2 0 0 0 [5,4,8])) (DF 2)) (DF 0) (SB (SW 173 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (SB (SW 1823 1 2 0 0 [1,0,2,3,4,7,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5))
]
private theorem sl75_ok : checkNarSlice certNarTbl 9707 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10203 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5205 0 1 2 0 [0,1,2,3,4,5,7,9])) (DG 5 1))))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1))))) (DR 0)))) (DF 3) (DF 8) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 51 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10204 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 5 0)) (DG 4 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 1651 2 1 0 0 [4,7,5,6,0,2,1])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 5) (DF 9) (DF 5) (DF 7) (DF 6)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 88 2 0 0 0 [5,4,8])) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10205 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 4 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 1828 2 1 0 0 [4,7,5,6,0,2,1])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 2 0 0 0 [5,4,8])) (DF 2))
]
private theorem sl76_ok : checkNarSlice certNarTbl 9709 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 2 0 0 0 [9,7,1])) (DG 5 1)) (BP 2 (DN (SW 295 1 0 0 0 [3,0,2])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 2 0 0 0 [9,7,1])) (DG 5 1)) (BP 2 (DN (SW 2216 1 2 0 0 [5,4,8,7])) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 5 1)) (BP 2 (DN (SW 809 2 0 0 0 [6,9,7,0,1])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 5 1)) (BP 2 (DN (SW 809 2 0 0 0 [6,9,7,0,1])) (DG 5 1))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 806 2 0 0 0 [4,4,8,6,1])) (DR 4))) (DR 0))))) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 1409 1 2 0 0 [1,0,3,4,5,7])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 33 1 0 0 0 [1,0])) (DG 3 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 5))
]
private theorem sl77_ok : checkNarSlice certNarTbl 9712 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 295 1 0 0 0 [3,0,2])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2216 1 2 0 0 [5,4,8,7])) (DG 5 1)) (DG 5 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 809 2 0 0 0 [6,9,7,0,1])) (DG 5 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 809 2 0 0 0 [6,9,7,0,1])) (DG 5 1)) (DG 5 0)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 806 2 0 0 0 [4,4,8,6,1])) (DR 4)) (DL 4)) (DR 0))))) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 595 2 1 0 0 [4,5,6,1])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 33 1 0 0 0 [1,0])) (DG 3 1)) (DG 3 0)) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7362 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1083 0 2 0 0 [3,4,6,7,8])) (DG 8 0))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 0) (SB (SW 173 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 54 1 0 0 0 [3,5])) (DF 5))
]
private theorem sl78_ok : checkNarSlice certNarTbl 9713 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5199 0 1 2 0 [0,1,2,4,5,6,7,9])) (DG 9 0)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1652 2 1 0 0 [4,7,5,6,1,0,3])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5204 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 179 1 0 0 0 [7,4,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 51 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 303 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 2 0 0 [0,2,8])) (DR 7)) (BP 2 (DN (SW 3809 1 2 0 0 [3,5,6,9,8,0,1])) (DR 7))) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (SB (SW 71 0 0 0 0 [7,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DN (SW 1 0 0 0 0 [0,7])) (DR 3)) (DG 1 0)) (DR 0))))) (DF 2) (DF 7) (DF 2)) (DF 0) (SB (SW 71 2 0 0 0 [1,6,7])) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 3) (DF 3))
]
private theorem sl79_ok : checkNarSlice certNarTbl 9715 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10207 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 2) (SB (SW 84 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [6,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10208 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 88 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10209 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 5 0))) (DR 0)))) (DF 6) (DF 9) (DF 2) (DF 2) (DF 7) (DF 2) (SB (SW 84 0 0 0 0 [0,7,2])) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 172 2 0 0 0 [5,4,7])) (DF 1))
]
private theorem sl80_ok : checkNarSlice certNarTbl 9718 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10217 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7406 1 2 0 0 [4,6,5,7,8,9,0,3,1])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 7) (SB (SW 85 1 0 0 0 [4,7,6])) (DF 7) (DF 7) (DF 9) (DF 7) (SB (SW 86 1 0 0 0 [4,7,6])) (DF 7)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1622 0 2 0 0 [0,4,1,3,6,5,8])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 0) (SB (SW 7 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 2 0 0 0 [1,7])) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 9721 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7450 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 4) (SB (SW 7 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 24 2 0 0 0 [4,7])) (DF 4)) (DF 9) (SB (SW 7 0 0 0 0 [7,1])) (DF 9) (DF 9) (DF 9) (DF 9) (SB (SW 24 0 0 0 0 [7,1])) (DF 9)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)))))))) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 1885 1 0 0 0 [4,7,6,5,0,2,1,3])) (DF 7)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 4 2 0 0 0 [5,8])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 0) (SB (SW 4 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 2 0 0 0 [1,7])) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 9722 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7406 2 1 0 0 [7,9,8,4,6,5,0,2,1])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7403 2 1 0 0 [7,9,4,6,5,0,3,2,1])) (DR 7)) (BP 2 (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DR 7)))))))) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 7)) (DF 4) (SB (SW 89 0 0 0 0 [0,1,2])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 90 0 0 0 0 [0,1,2])) (DF 4)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))))))) (DF 4) (SB (SW 4 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 38 2 0 0 0 [4,7])) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 3) (DF 9) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 9)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 9724 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)))))))) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 1653 0 1 0 0 [0,1,3,2,7,5,6])) (DF 7)) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10218 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 9726 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10219 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10211 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 7) (DF 9) (DF 3) (DF 3) (DF 7) (DF 7) (SB (SW 1639 1 0 0 0 [4,7,6,5,0,1,3])) (DF 3)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1646 0 2 0 0 [0,1,2,3,6,8,7])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4)) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10220 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10226 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))))))))) (DF 7) (SB (SW 1622 0 1 0 0 [0,7,1,2,4,8,5])) (DF 3) (DF 3) (DF 7) (DF 7) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3)) (DF 4) (SB (SW 89 0 0 0 0 [0,1,2])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 90 0 0 0 0 [0,1,2])) (DF 4)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 9728 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10221 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 4) (SB (SW 42 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 42 2 0 0 0 [4,7])) (DF 4)) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10222 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 7) (DF 9) (DF 3) (DF 3) (DF 7) (DF 7) (SB (SW 1647 0 1 0 0 [0,1,3,2,7,4,5])) (DF 3)) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 9730 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10226 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DR 7)))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1063 0 1 0 0 [7,1,2,8,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 3 0))))) (DF 3)) (DF 4) (SB (SW 160 2 0 0 0 [5,4,7])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 90 0 0 0 0 [0,1,2])) (DF 4)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 10223 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1190 0 1 0 0 [0,7,3,4,8,6])) (DF 3) (DF 3)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10224 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10232 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 3) (SB (SW 1639 1 0 0 0 [4,7,6,5,0,1,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 8) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 9732 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10225 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 7456 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7457 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 3) (SB (SW 1647 0 1 0 0 [0,1,3,2,7,4,5])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 9735 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 7) (DF 3) (SB (SW 86 1 0 0 0 [4,7,6])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 1885 1 0 0 0 [4,7,6,5,0,2,1,3]))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (SB (SW 7 0 0 0 0 [7,1])) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 9) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 9738 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (SB (SW 24 1 0 0 0 [7,5])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 1653 0 1 0 0 [0,1,3,2,7,5,6]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 1885 1 0 0 0 [4,7,6,5,0,2,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DR 7)) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 9741 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 1653 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (BP 2 (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9])) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)))))))) (DF 3) (SB (SW 7 0 0 0 0 [3,1])) (DF 3) (DF 3) (SB (SW 4 2 0 0 0 [4,8])) (DF 3) (SB (SW 24 0 0 0 0 [3,1])) (DF 3)) (DF 0) (SB (SW 58 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 154 2 0 0 0 [4,7,5])) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 1186 1 0 0 0 [3,7,5,0,6,1])) (DF 6))
]
private theorem sl91_ok : checkNarSlice certNarTbl 9744 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10227 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9841 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 9 0)))))))) (DF 3) (SB (SW 7 0 0 0 0 [3,1])) (DF 3) (DF 3) (SB (SW 1726 0 2 0 0 [3,3,1,2,4,8,7])) (DF 3) (SB (SW 24 0 0 0 0 [3,1])) (DF 3)) (DF 0) (SB (SW 59 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 86 1 0 0 0 [1,0,2])) (DF 0)) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 6) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10228 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5234 1 0 2 0 [3,4,5,0,2,1,7,9])) (DG 5 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 8) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl92_ok : checkNarSlice certNarTbl 9747 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (DG 7 1) (DG 5 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9]))) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 6) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 9) (DF 5) (DF 5) (SB (SW 1186 1 0 0 0 [3,7,5,0,6,1]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (DG 7 1) (DG 5 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 1186 1 0 0 0 [3,7,5,0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)))))))) (DF 0) (SB (SW 7 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 1531 1 0 0 0 [7,4,5,3,6,1])) (DF 6)) (DF 4) (SB (SW 7 0 0 0 0 [3,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 24 0 0 0 0 [3,1])) (DF 4))
]
private theorem sl93_ok : checkNarSlice certNarTbl 9749 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10229 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 9 0)))))))) (DF 0) (SB (SW 7 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0)) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 6) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5)) (DF 4) (SB (SW 7 0 0 0 0 [3,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 24 0 0 0 0 [3,1])) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6267 2 1 0 0 [9,8,7,5,4,3,2,1])) (DG 5 1))) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 6) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 9) (DF 5) (DF 5) (SB (SW 1531 1 0 0 0 [7,4,5,3,6,1]))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4))
]
private theorem sl94_ok : checkNarSlice certNarTbl 9752 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0))))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 1531 1 0 0 0 [7,4,5,3,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7))) (DR 4)))))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (SB (SW 1654 0 1 0 0 [0,1,3,2,4,7,6])) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 185 0 0 0 0 [0,4,1,2])) (DF 4)) (DF 0) (SB (SW 4 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 2 0 0 0 [1,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1655 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4)) (DF 6) (DF 9) (DF 6) (DF 3) (DF 9) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 6)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 9755 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10211 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0))) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0))) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0))) (DR 4)))))) (DF 6) (DF 9) (DF 3) (DF 3) (DF 6) (DF 7) (SB (SW 1889 0 1 0 0 [0,1,3,2,4,7,5,6])) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 42 2 0 0 0 [5,8])) (DF 4)) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])))) (DR 4)))))) (DF 6) (SB (SW 4 1 0 0 0 [8,5])) (DF 3) (DF 3) (DF 6) (DF 7) (SB (SW 38 1 0 0 0 [8,5])) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1656 0 2 0 0 [0,1,2,3,5,4,6])) (DF 4)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 9758 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DR 7))) (DR 4)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (DG 3 0))))) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1657 0 2 0 0 [0,1,2,3,5,4,6])) (DF 4)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10232 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)))))) (DF 3) (SB (SW 1889 0 1 0 0 [0,1,3,2,4,7,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1]))) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)))))) (DF 7) (DF 3) (SB (SW 90 0 0 0 0 [0,1,3])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 1654 0 1 0 0 [0,1,3,2,4,7,6]))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 2 0 0 0 [6,5,7])) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 9760 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0)) (DR 4)))))) (DF 7) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (SB (SW 7 0 0 0 0 [7,1])) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1658 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4)) (DF 9) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3]))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (DG 5 0)))))) (DF 7) (DF 3) (SB (SW 38 1 0 0 0 [7,5])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 1655 0 1 0 0 [0,1,3,2,7,5,6]))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 105 2 0 0 0 [6,5,7])) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 9763 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)))))) (DF 3) (DF 3) (SB (SW 1654 0 1 0 0 [0,1,3,2,4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DR 7)) (DG 3 0)) (DR 4)))))) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1659 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4)) (DF 3) (DF 3) (SB (SW 185 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 9766 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0)) (DG 5 0)))))) (DF 3) (DF 3) (SB (SW 1655 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (BP 2 (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6))) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2])) (DF 3)) (DF 0) (SB (SW 58 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 154 2 0 0 0 [4,7,5])) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1644 0 1 0 0 [0,6,1,2,3,7,5])) (DF 5))
]
private theorem sl100_ok : checkNarSlice certNarTbl 9769 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9841 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))) (DR 3)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 9 0))) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 42 2 0 0 0 [4,8])) (DF 3)) (DF 0) (SB (SW 59 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 173 2 0 0 0 [4,7,5])) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 6) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9]))) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 6) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 9) (DF 5) (DF 5) (SB (SW 1644 0 1 0 0 [0,6,1,2,3,7,5])))
]
private theorem sl101_ok : checkNarSlice certNarTbl 9771 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9])) (DG 5 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 1644 0 1 0 0 [0,6,1,2,3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6))) (DG 4 0)))))) (DF 0) (SB (SW 4 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,2])) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1111 0 1 0 0 [6,1,7,4,5])) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2])) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 4 0)))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 6) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 9) (DF 5) (DF 5) (SB (SW 1111 0 1 0 0 [6,1,7,4,5]))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 4))
]
private theorem sl102_ok : checkNarSlice certNarTbl 9773 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0)) (DG 4 0)))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 1111 0 1 0 0 [6,1,7,4,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10230 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 7) (DF 9) (DF 3) (DF 3) (DF 7) (DF 6) (SB (SW 1649 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3)) (DF 2) (SB (SW 24 0 0 0 0 [4,1])) (DF 2) (DF 2) (SB (SW 88 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10231 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (SB (SW 1649 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [6,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 9776 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7460 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5)) (DF 2) (SB (SW 24 0 0 0 0 [3,1])) (DF 2) (DF 2) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4630 1 0 2 0 [4,3,5,1,8,7,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10233 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10237 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0))))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 6) (DF 9) (DF 3) (DF 3) (DF 7) (DF 6) (SB (SW 1650 0 1 0 0 [0,1,3,2,4,7,6])) (DF 3)) (DF 4) (SB (SW 1646 0 2 0 0 [0,1,2,3,6,8,7])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 88 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 9779 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10234 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 1651 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2)) (DF 6) (DF 9) (DF 3) (DF 3) (DF 9) (DF 6) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10237 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1456 0 1 0 0 [7,1,2,8,6,5])) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (DG 3 0))))) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 54 2 0 0 0 [5,7])) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 10235 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 1652 0 2 0 0 [0,1,2,3,5,4,6])) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 9782 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10236 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10242 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 3 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 3) (SB (SW 1650 0 1 0 0 [0,1,3,2,4,7,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 8) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 51 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9647 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DG 3 1))) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 3) (SB (SW 1651 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 51 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0))))))) (DF 6) (DF 3) (SB (SW 90 0 0 0 0 [0,1,3])) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 1656 0 1 0 0 [0,1,3,2,4,7,5]))) (DF 4) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 6) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 9785 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 6 1)) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 1656 0 1 0 0 [0,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 6) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))))))) (DF 3) (SB (SW 4 2 0 0 0 [4,8])) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 38 2 0 0 0 [4,8])) (DF 2)) (DF 0) (SB (SW 58 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 154 2 0 0 0 [4,7,5])) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (SB (SW 1187 1 0 0 0 [3,7,0,6,2,1])) (DF 5))
]
private theorem sl107_ok : checkNarSlice certNarTbl 9788 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10238 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9842 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0)))))))) (DF 3) (SB (SW 1726 0 2 0 0 [3,3,1,2,4,8,7])) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2)) (DF 0) (SB (SW 59 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 173 2 0 0 0 [4,7,5])) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10239 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5254 0 1 2 0 [0,1,2,3,4,5,7,9])) (DG 5 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1)))))))) (DF 3) (DF 8) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 51 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl108_ok : checkNarSlice certNarTbl 9790 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (DG 7 1) (DG 5 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1187 1 0 0 0 [3,7,0,6,2,1]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (DG 7 1) (DG 5 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))))))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 1187 1 0 0 0 [3,7,0,6,2,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10240 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 4 0))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 4 0)))))) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2))
]
private theorem sl109_ok : checkNarSlice certNarTbl 9792 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10242 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 1065 0 2 0 0 [4,1,3,5,8])) (DG 3 1))) (DG 1 0)) (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 0))))) (DF 2)) (DF 3) (SB (SW 54 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0)) (DR 4)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 0)) (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 6) (DF 3) (SB (SW 90 0 0 0 0 [0,1,3])) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 1657 0 1 0 0 [0,1,3,2,4,7,5]))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 6 1)) (DG 3 0)) (DR 4)))))) (DF 3) (DF 3) (SB (SW 1657 0 1 0 0 [0,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 9795 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DR 3)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 8 0) (DR 4)) (DG 6 1)) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DG 8 0) (DR 4)) (DG 6 1)) (DG 2 0))))) (DF 2)) (DF 0) (SB (SW 58 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 154 2 0 0 0 [4,7,5])) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1196 0 1 0 0 [0,6,1,2,3,7])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9842 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))) (DR 3)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1457 0 2 0 0 [3,1,4,6,7,8])) (DG 8 0))) (DG 1 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DG 6 0) (DG 8 0))) (DG 2 0))))) (DF 2)) (DF 0) (SB (SW 59 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 173 2 0 0 0 [4,7,5])) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 54 1 0 0 0 [3,5])) (DF 5))
]
private theorem sl111_ok : checkNarSlice certNarTbl 9798 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 6 1) (DL 4)) (DG 1 0)) (BP 0 (BS 2 (DG 6 1) (DL 4)) (DG 2 0))))) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1196 0 1 0 0 [0,6,1,2,3,7]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DR 3)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 5) (SB (SW 1196 0 1 0 0 [0,6,1,2,3,7])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 7462 0 1 2 0 [0,1,2,3,4,6,7,8,9])) (DG 3 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (SB (SW 1652 0 1 0 0 [0,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 10241 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5))
]
private theorem sl112_ok : checkNarSlice certNarTbl 9800 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [4,7,6]))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [6,5,7]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1658 0 2 0 0 [0,1,2,3,4,7,6]))) (DF 9) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [4,8,6]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DR 7)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [4,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 9804 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1659 0 2 0 0 [0,1,2,3,4,7,6]))) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [4,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 1658 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)))) (DG 2 0))))) (DF 3) (DF 2) (SB (SW 24 0 0 0 0 [3,1])) (DF 2) (SB (SW 7 0 0 0 0 [3,1])) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 6))
]
private theorem sl114_ok : checkNarSlice certNarTbl 9808 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0))) (DG 2 0))))) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 5) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0))))) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 105 1 0 0 0 [3,7,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)))) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 1632 0 1 0 0 [0,6,1,2,7,4,5])) (DF 6)) (DF 4) (DF 2) (SB (SW 24 0 0 0 0 [3,1])) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2])))
]
private theorem sl115_ok : checkNarSlice certNarTbl 9811 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 5) (SB (SW 1632 0 1 0 0 [0,6,1,2,7,4,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1632 0 1 0 0 [0,6,1,2,7,4,5]))) (DF 4) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 1659 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 9814 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6))) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [3,7,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6))) (DG 4 0)) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1633 0 1 0 0 [0,6,1,2,7,4,5])) (DF 5)) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl117_ok : checkNarSlice certNarTbl 9818 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0)) (DG 4 0)) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 5) (SB (SW 1633 0 1 0 0 [0,6,1,2,7,4,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 4 0)) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1633 0 1 0 0 [0,6,1,2,7,4,5]))) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 996 0 1 0 0 [0,1,2,3,4])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 300 0 1 0 0 [0,1,2])) (DG 5 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1)))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 149 2 0 0 0 [4,4,8])) (DF 2) (DF 2) (DF 3) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl118_ok : checkNarSlice certNarTbl 9822 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 563 2 1 0 0 [6,9,8,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 245 1 2 0 0 [3,5,9])) (DG 5 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 8) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 87 0 0 0 0 [0,3,1])) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 2 0 0 0 [9,7,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6255 2 1 0 0 [9,8,7,6,5,3,2,1])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 5) (DF 5) (DF 4) (DF 2) (SB (SW 1212 0 2 0 0 [0,2,1,3,4,7])) (DF 2) (DF 5) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 9) (DF 9)) (DF 0) (SB (SW 1262 2 1 0 0 [1,5,7,6,0,3])) (DF 0) (DF 0) (SB (SW 1774 2 1 0 0 [1,1,5,6,0,0,4])) (DF 0) (DF 1) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 9825 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 995 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5354 2 1 0 0 [7,9,8,4,5,3,2,1])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (SB (SW 1683 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 44 1 0 0 0 [0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 0)) (DF 3) (SB (SW 25 1 0 0 0 [8,5])) (DF 3) (DF 3) (SB (SW 1457 1 0 0 0 [8,5,7,2,3,1])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 4) (DF 2) (SB (SW 1214 0 2 0 0 [0,2,1,4,5,7])) (DF 2) (DF 5) (DF 4))
]
private theorem sl120_ok : checkNarSlice certNarTbl 9827 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,3])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 4625 2 1 0 0 [9,8,7,5,4,3,1])) (DG 9 0)) (DG 5 0)) (DG 4 0))) (DG 1 0)))) (DF 0) (SB (SW 176 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 2) (SB (SW 176 0 0 0 0 [3,2,1])) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 44 2 0 0 0 [4,8])) (DR 4)) (DL 4)) (DG 1 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))) (DF 2) (DF 4) (DF 2)) (DF 9) (DF 9) (DF 6) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 9) (DF 6))
]
private theorem sl121_ok : checkNarSlice certNarTbl 9828 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 2 1)) (BP 2 (DN (SW 7403 0 2 1 0 [0,2,7,8,9,3,4,6,5])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7))) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 180 2 0 0 0 [4,5,4,7])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 7 0) (DR 5)) (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DR 5))))))) (DF 3)) (DF 6) (DF 7) (DF 6) (DF 2) (DF 7) (DF 2) (SB (SW 1886 0 1 0 0 [0,7,2,1,3,4,5,6])) (DF 6)) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (SB (SW 38 1 0 0 0 [0,4])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 7403 0 2 1 0 [0,2,7,8,9,3,4,6,5]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0)) (DR 3)))))) (DF 7) (DF 2) (SB (SW 154 1 0 0 0 [3,5,6])) (DF 2) (DF 9) (DF 2) (DF 2) (SB (SW 1886 0 1 0 0 [0,7,2,1,3,4,5,6]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1636 0 2 0 0 [0,3,1,2,5,4,7])) (DF 3))
]
private theorem sl122_ok : checkNarSlice certNarTbl 9829 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 7403 0 1 2 0 [0,1,3,4,5,6,7,8,9]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10280 2 0 1 0 [6,9,7,8,0,2,1,3,4,5]))) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1887 0 2 0 0 [0,3,1,2,4,5,7,6])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 2) (SB (SW 38 1 0 0 0 [7,5])) (DF 2) (DF 9) (DF 2) (DF 2) (SB (SW 1635 0 1 0 0 [0,6,2,1,3,7,5]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7403 0 2 1 0 [0,2,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)))))) (DF 2) (DF 2) (SB (SW 1886 0 1 0 0 [0,7,2,1,3,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1637 0 2 0 0 [0,3,1,2,5,4,7])) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7403 0 1 2 0 [0,1,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DR 6)) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1638 0 2 0 0 [0,3,1,2,4,5,6])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (SB (SW 1635 0 1 0 0 [0,6,2,1,3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6))
]
private theorem sl123_ok : checkNarSlice certNarTbl 9831 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10243 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10212 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0)))))) (DF 6) (DF 9) (DF 2) (DF 2) (DF 7) (DF 6) (SB (SW 1640 0 1 0 0 [0,7,2,1,3,5,6])) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 1507 1 2 0 0 [0,4,3,5,8,7])) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (DF 0)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 172 2 0 0 0 [5,4,7])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7464 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 2 1))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7427 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 2 1))) (DG 5 0)))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0)))))) (DF 2) (SB (SW 1640 0 1 0 0 [0,7,2,1,3,5,6])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 8) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 170 2 0 0 0 [5,4,7])) (DF 1))
]
private theorem sl124_ok : checkNarSlice certNarTbl 9834 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7465 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 2 1))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7428 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 2 1))) (DG 5 0)))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0)))))) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 51 2 0 0 0 [4,6])) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 7) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 172 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 2 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 7403 0 2 1 0 [0,2,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DF 7) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1887 0 1 0 0 [0,7,2,1,3,4,5,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 6) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1636 0 2 0 0 [0,3,1,2,5,4,7]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7403 0 2 1 0 [0,2,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1887 0 1 0 0 [0,7,2,1,3,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 6) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1637 0 2 0 0 [0,3,1,2,5,4,7])))
]
private theorem sl125_ok : checkNarSlice certNarTbl 9836 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 8 1) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7403 0 1 2 0 [0,1,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10280 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DR 6)) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 8) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1638 0 2 0 0 [0,3,1,2,4,5,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (SB (SW 1636 0 1 0 0 [0,6,2,1,3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 0 2 1 0 [0,2,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1638 0 1 0 0 [0,7,2,1,3,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (SB (SW 1637 0 2 0 0 [0,3,1,2,5,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 995 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5354 2 1 0 0 [7,9,8,4,5,3,2,1])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1457 1 0 0 0 [8,5,7,2,3,1])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 2) (SB (SW 1299 2 0 0 0 [4,5,7,6,2,1])) (DF 2) (DF 4) (DF 4)) (DF 1) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 1) (DF 1) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 9839 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 661 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 995 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 651 2 0 0 0 [7,8,3,1])) (DG 3 1)) (BP 2 (DN (SW 5384 1 2 0 0 [4,5,6,7,9,8,2,1])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (SB (SW 1457 1 0 0 0 [8,5,7,2,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [8,5])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 2) (DF 9) (DF 2) (DF 4) (DF 4)) (DF 1) (DF 8) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 661 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 995 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 651 2 0 0 0 [7,8,3,1])) (DG 3 1)) (BP 2 (DN (SW 5384 1 2 0 0 [4,5,6,7,9,8,2,1])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (SB (SW 1457 1 0 0 0 [8,5,7,2,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [8,5])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 8) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 44 1 0 0 0 [0,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (SB (SW 98 1 0 0 0 [0,4,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 1) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 4) (DF 2) (DF 9) (DF 2) (DF 5) (DF 4))
]
private theorem sl127_ok : checkNarSlice certNarTbl 9842 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9721 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9682 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4746 1 0 2 0 [4,5,6,0,1,3,7,9])) (DN (SW 9697 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9675 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9676 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4707 0 2 1 0 [0,1,3,2,7,9,4,6])) (DN (SW 9692 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 7) (SB (SW 98 1 0 0 0 [4,7,6])) (DF 7) (DF 7) (DF 7) (DF 7) (SB (SW 80 1 0 0 0 [7,4,6]))) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 127 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 2 0 0 0 [1,5,7])))
]
private theorem sl128_ok : checkNarSlice certNarTbl 9844 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9722 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9727 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 9685 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 9700 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6397 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DN (SW 6408 0 1 2 0 [0,1,2,3,4,5,6,7,9]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6409 0 2 1 0 [0,1,3,2,7,9,4,6,5])) (DN (SW 7105 0 1 2 0 [0,1,2,3,4,6,7,8,9]))) (BP 2 (DG 9 0) (DG 9 0)))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 901 0 2 0 0 [0,2,3,4,7])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 533 2 0 0 0 [4,7,0,2]))) (SB (SW 1622 0 1 0 0 [7,0,3,2,8,4,6])) (DF 9) (SB (SW 127 0 0 0 0 [7,0,1])) (DF 9) (DF 9) (DF 9) (DF 9) (SB (SW 82 0 0 0 0 [7,0,1]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3])))
]
private theorem sl129_ok : checkNarSlice certNarTbl 9845 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9682 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 9697 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9676 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 9692 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 7) (SB (SW 80 1 0 0 0 [7,4,6])) (DF 3) (DF 7) (DF 3) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4746 2 0 1 0 [7,8,9,0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 9697 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4707 0 1 2 0 [0,1,2,3,4,5,7,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 9692 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 7) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 7) (DF 3) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl130_ok : checkNarSlice certNarTbl 9846 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9727 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 9700 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6408 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 7105 0 1 2 0 [0,1,2,3,4,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1)))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 9) (DF 9) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 9) (DF 3) (DF 9) (DF 9)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9685 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 9700 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6409 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 7105 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (DL 7))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 7) (SB (SW 533 1 0 0 0 [7,5,0,3])) (DF 3) (DF 7) (DF 3) (DF 7) (DF 7)) (SB (SW 4 2 0 0 0 [6,7])) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl131_ok : checkNarSlice certNarTbl 9848 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9723 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 1 0 0 [7,9,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,9]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 1 0 0 [7,9,8]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7)) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 131 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 2 0 0 0 [1,5,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 9689 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6412 0 1 2 0 [0,1,2,4,5,6,7,8,9]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 9686 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7)) (DF 4) (DF 4) (SB (SW 196 2 0 0 0 [5,4,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 163 2 0 0 0 [4,5,7]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3])))
]
private theorem sl132_ok : checkNarSlice certNarTbl 9850 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 1 0 0 [9,8,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [9,7,3]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [9,7,3]))) (BP 2 (DG 3 1) (DG 9 0)))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 902 0 2 0 0 [0,2,3,4,7])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 905 0 2 0 0 [0,2,3,4,7]))) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9)) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9726 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 1 0 0 [7,9,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,9]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 1 0 0 [7,9,8]))) (DL 7))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7)) (SB (SW 39 2 0 0 0 [6,7])) (DF 5) (SB (SW 127 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (SB (SW 131 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,3,5])))
]
private theorem sl133_ok : checkNarSlice certNarTbl 9852 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9649 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 9650 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6353 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 9655 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1676 0 1 0 0 [0,7,1,2,4,8,5])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9728 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9734 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 6487 1 0 2 0 [4,5,6,0,2,1,7,8,9])) (DN (SW 9718 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9677 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6443 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DN (SW 9696 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DL 4))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 9) (DF 3)) (DF 4) (DF 4) (SB (SW 71 2 0 0 0 [6,5,8])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [5,8]))) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])))
]
private theorem sl134_ok : checkNarSlice certNarTbl 9854 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9729 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9735 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9707 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DN (SW 6453 1 2 0 0 [4,5,6,7,9,8,0,2,1]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9678 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9681 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 9693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6442 0 1 2 0 [0,1,2,3,4,5,7,8,9]))))) (DL 4))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (SB (SW 1676 0 1 0 0 [0,7,1,2,4,8,5])) (DF 3)) (DF 4) (DF 4) (SB (SW 175 2 0 0 0 [5,4,7])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 169 2 0 0 0 [4,5,7]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3])))
]
private theorem sl135_ok : checkNarSlice certNarTbl 9856 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 9730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9736 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9710 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 6455 1 2 0 0 [4,5,6,8,9,7,0,2,1]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6555 1 2 0 0 [4,5,6,8,9,7,2,3,1])) (DN (SW 6575 1 0 2 0 [4,5,0,2,1,3,8,7,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 9694 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6269 0 1 2 0 [1,2,3,5,6,7,8,9]))))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 903 0 2 0 0 [0,2,3,4,7])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [4,7]))) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])))
]
private theorem sl136_ok : checkNarSlice certNarTbl 9857 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9731 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9777 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9778 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9679 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6410 0 1 2 0 [0,1,2,3,4,5,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6440 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DN (SW 4726 0 1 2 0 [0,1,2,3,5,7,8,9]))))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 9) (DF 3)) (SB (SW 1646 0 2 0 0 [4,2,1,3,5,7,8])) (DF 5) (SB (SW 71 2 0 0 0 [6,5,8])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 49 2 0 0 0 [5,8]))) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])))
]
private theorem sl137_ok : checkNarSlice certNarTbl 9858 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9734 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9718 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 9696 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1639 1 0 0 0 [4,7,6,5,0,1,3])) (DN (SW 84 1 0 0 0 [4,7,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1176 0 1 0 0 [0,3,4,7,5,6])) (DN (SW 84 1 0 0 0 [4,7,6]))) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl138_ok : checkNarSlice certNarTbl 9859 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9735 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 6453 1 2 0 0 [4,5,6,7,9,8,0,2,1])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9681 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6442 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,7,1])) (DN (SW 88 0 0 0 0 [0,7,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 88 1 0 0 0 [4,8,5])) (DN (SW 84 0 0 0 0 [0,7,3]))) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl139_ok : checkNarSlice certNarTbl 9860 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 9736 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 6455 1 2 0 0 [4,5,6,8,9,7,0,2,1])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6575 1 0 2 0 [4,5,0,2,1,3,8,7,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6269 0 1 2 0 [1,2,3,5,6,7,8,9])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,7,1])) (DN (SW 88 0 0 0 0 [0,7,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 88 1 0 0 0 [4,8,5])) (DN (SW 84 0 0 0 0 [0,7,3]))) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl140_ok : checkNarSlice certNarTbl 9861 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9778 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6410 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4726 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1647 0 1 0 0 [0,1,3,2,7,4,5])) (DN (SW 1649 0 1 0 0 [0,1,3,2,7,5,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1174 0 1 0 0 [0,3,2,7,4,5])) (DN (SW 537 0 1 0 0 [0,3,2,7]))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0)))) (DF 3)) (DF 8) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 9732 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6450 1 2 0 0 [4,5,6,7,9,8,0,2,1]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6414 0 1 2 0 [0,1,2,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9695 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 4) (DF 4) (SB (SW 202 2 0 0 0 [5,5,4,7])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 203 2 0 0 0 [5,5,4,7]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,2,3])))
]
private theorem sl141_ok : checkNarSlice certNarTbl 9862 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9733 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9715 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6415 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6441 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (SB (SW 1676 0 1 0 0 [0,7,1,2,4,8,5])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9738 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (SB (SW 80 1 0 0 0 [7,4,6])) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9739 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 621 0 2 0 0 [0,1,3,8]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl142_ok : checkNarSlice certNarTbl 9864 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9740 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9741 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (SB (SW 533 1 0 0 0 [7,5,0,3])) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1885 1 0 0 0 [4,7,6,5,0,2,1,3])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl143_ok : checkNarSlice certNarTbl 9867 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 185 0 0 0 0 [0,7,1,3])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 9) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 185 0 0 0 0 [0,7,1,3])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9745 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1653 0 1 0 0 [0,1,3,2,7,5,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl144_ok : checkNarSlice certNarTbl 9870 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9675 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 4707 2 0 1 0 [6,9,7,8,0,1,3,4])) (DG 5 1)) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9676 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 9692 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (DL 6))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 6) (DF 6) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9746 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 1 0 0 [6,9,8]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DL 6))) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 127 0 0 0 0 [3,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 82 0 0 0 0 [3,0,1]))) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,1,2]))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6))
]
private theorem sl145_ok : checkNarSlice certNarTbl 9873 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9747 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9748 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6487 1 0 2 0 [3,4,5,0,2,1,6,8,9])) (DN (SW 9719 1 0 2 0 [3,4,5,0,2,1,6,8,7,9]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9683 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9684 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6443 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 9698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 71 2 0 0 0 [5,4,8])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 49 2 0 0 0 [4,8]))) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,1,2]))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 9) (DF 5))
]
private theorem sl146_ok : checkNarSlice certNarTbl 9875 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9748 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9719 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (DG 5 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9684 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DN (SW 88 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DN (SW 84 1 0 0 0 [3,7,5]))) (DL 3))) (DL 0)))) (DF 5)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9749 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 851 0 2 0 0 [0,1,6,7,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl147_ok : checkNarSlice certNarTbl 9876 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9750 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1186 1 0 0 0 [3,7,5,0,6,1])) (DG 5 0)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9751 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 1 0 0 [6,9,8]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DL 6))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 1371 1 2 0 0 [0,2,1,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,2,4]))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (SB (SW 39 2 0 0 0 [5,7])) (DF 4) (SB (SW 127 0 0 0 0 [3,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [3,0,1])))
]
private theorem sl148_ok : checkNarSlice certNarTbl 9878 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9752 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9753 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9779 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9780 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6418 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DN (SW 6419 0 1 2 0 [0,1,2,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 830 1 2 0 0 [0,2,4,7,5]))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 9) (DF 5)) (SB (SW 1882 0 2 0 0 [3,0,2,1,4,5,7,8])) (DF 4) (SB (SW 71 2 0 0 0 [5,4,8])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [4,8])))
]
private theorem sl149_ok : checkNarSlice certNarTbl 9880 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9753 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9780 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6419 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DN (SW 88 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DN (SW 183 0 0 0 0 [0,6,6,1]))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0)))) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 8) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9754 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 1 2 0 0 [4,5,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5))
]
private theorem sl150_ok : checkNarSlice certNarTbl 9881 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9755 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1531 1 0 0 0 [7,4,5,3,6,1])) (DG 5 0)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9697 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9692 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (DF 7) (DF 6)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9700 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7105 0 1 2 0 [0,1,2,3,4,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 6) (DF 9) (DF 6) (DF 3) (DF 9) (DF 3) (DF 9) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9689 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9686 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DL 7)) (DG 2 1)) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 4) (DF 4) (SB (SW 163 2 0 0 0 [4,5,7])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl151_ok : checkNarSlice certNarTbl 9883 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9650 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9655 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1677 0 1 0 0 [0,7,1,2,8,4,5])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 6487 1 0 2 0 [4,5,6,0,2,1,7,8,9])) (DN (SW 9718 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6443 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DN (SW 9696 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 7) (DF 9) (DF 3)) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [5,8])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9707 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DN (SW 6453 1 2 0 0 [4,5,6,7,9,8,0,2,1])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6442 0 1 2 0 [0,1,2,3,4,5,7,8,9])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 7) (SB (SW 1677 0 1 0 0 [0,7,1,2,8,4,5])) (DF 3)) (DF 4) (DF 4) (SB (SW 169 2 0 0 0 [4,5,7])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl152_ok : checkNarSlice certNarTbl 9887 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9710 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 6455 1 2 0 0 [4,5,6,8,9,7,0,2,1])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9694 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6269 0 1 2 0 [1,2,3,5,6,7,8,9])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [4,7])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 6) (DF 9) (DF 3) (DF 3) (DF 6) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9777 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9778 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6440 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DN (SW 4726 0 1 2 0 [0,1,2,3,5,7,8,9])))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 7) (DF 9) (DF 3)) (DF 5) (DF 5) (SB (SW 49 2 0 0 0 [5,8])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9718 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9696 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 1 0 0 0 [4,7,6])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 84 1 0 0 0 [4,7,6])) (DG 2 1)) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl153_ok : checkNarSlice certNarTbl 9890 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 6453 1 2 0 0 [4,5,6,7,9,8,0,2,1])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6442 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,7,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,7,3])) (DG 2 1)) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 6455 1 2 0 0 [4,5,6,8,9,7,0,2,1])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6269 0 1 2 0 [1,2,3,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 9) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,7,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,7,3])) (DG 2 1)) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl154_ok : checkNarSlice certNarTbl 9893 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9778 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4726 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1649 0 1 0 0 [0,1,3,2,7,5,6])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 537 0 1 0 0 [0,3,2,7])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0)))) (DF 3)) (DF 5) (DF 5) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6450 1 2 0 0 [4,5,6,7,9,8,0,2,1])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9695 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 4) (DF 4) (SB (SW 203 2 0 0 0 [5,5,4,7])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9715 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6441 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (SB (SW 1677 0 1 0 0 [0,7,1,2,8,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl155_ok : checkNarSlice certNarTbl 9895 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4707 2 0 1 0 [6,9,7,8,0,1,3,4])) (DG 5 1)) (DL 6)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9692 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (DL 6)) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6487 1 0 2 0 [3,4,5,0,2,1,6,8,9])) (DN (SW 9719 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6443 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 9698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 49 2 0 0 0 [4,8])) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 9) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9719 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 84 1 0 0 0 [3,7,5])) (DG 2 1)) (DL 3))) (DL 0)))) (DF 5)) (DF 3) (DF 3) (DF 5) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl156_ok : checkNarSlice certNarTbl 9898 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9779 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9780 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 9) (DF 5)) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [4,8])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9780 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0)))) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4))
]
private theorem sl157_ok : checkNarSlice certNarTbl 9901 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10251 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 24 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DG 7 0)) (BP 2 (DR 1) (DN (SW 180 2 0 0 0 [1,5,1,7]))))) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DG 7 0)) (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))))))))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 874 0 2 0 0 [0,4,3,6,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9)) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1531 2 1 0 0 [1,7,5,6,0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9756 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,9]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 131 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 2 0 0 0 [1,5,7])))
]
private theorem sl158_ok : checkNarSlice certNarTbl 9903 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 462 2 0 0 0 [9,7,3]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 9)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9758 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 9687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9688 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 6) (DF 9) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])))
]
private theorem sl159_ok : checkNarSlice certNarTbl 9906 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9759 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 463 1 2 0 0 [5,6,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 327 0 1 0 0 [0,2,5])) (DN (SW 327 0 1 0 0 [0,2,5]))))) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 6) (SB (SW 131 1 0 0 0 [8,4,5])) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 9688 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1889 0 1 0 0 [0,1,3,2,4,7,5,6]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1177 0 1 0 0 [0,3,4,7,5,6]))) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl160_ok : checkNarSlice certNarTbl 9908 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9760 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 327 0 1 0 0 [0,2,5]))))) (DL 4))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,3]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10251 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 686 0 1 0 0 [0,3,2,4]))) (BP 1 (DG 2 1) (DN (SW 71 1 0 0 0 [7,4,6]))))) (DL 0))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 180 2 0 0 0 [1,5,1,7]))) (DL 1))) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 448 0 2 0 0 [4,3,7])))
]
private theorem sl161_ok : checkNarSlice certNarTbl 9910 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 176 2 0 0 0 [1,5,7]))) (DL 1))))))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9762 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (SB (SW 163 1 0 0 0 [7,4,6])) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl162_ok : checkNarSlice certNarTbl 9912 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 621 0 2 0 0 [0,1,3,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9765 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (SB (SW 905 0 1 0 0 [0,3,2,7,5])) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9766 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1654 0 1 0 0 [0,1,3,2,4,7,6]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl163_ok : checkNarSlice certNarTbl 9915 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9767 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 185 0 0 0 0 [0,7,1,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 9) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 185 0 0 0 0 [0,7,1,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9769 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1655 0 1 0 0 [0,1,3,2,7,5,6]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl164_ok : checkNarSlice certNarTbl 9919 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 9 0)) (DG 7 1))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 9 0)) (BP 2 (DG 7 0) (DN (SW 10251 1 2 0 0 [3,5,4,6,8,9,7,0,2,1]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 9 0)) (BP 2 (DG 5 1) (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 112 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 5 0) (DG 7 0)) (BP 2 (DG 5 0) (DN (SW 686 2 1 0 0 [4,5,6,1]))))) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DN (SW 71 1 0 0 0 [0,1,2]))))))))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 315 2 0 0 0 [4,6,3]))) (DF 6) (DF 7) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 9)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6412 2 0 1 0 [6,9,7,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9686 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (DG 5 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DG 5 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (SB (SW 196 1 0 0 0 [1,0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,1,2]))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl165_ok : checkNarSlice certNarTbl 9922 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4760 0 1 2 0 [0,1,2,3,4,5,7,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9690 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6428 0 1 2 0 [0,1,2,3,4,5,6,7,9]))))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,1,2]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9772 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 851 0 2 0 0 [0,1,6,7,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9773 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1644 0 1 0 0 [0,6,1,2,3,7,5]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7))
]
private theorem sl166_ok : checkNarSlice certNarTbl 9925 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 9 0)) (BP 2 (DG 5 1) (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DN (SW 176 1 0 0 0 [0,1,2]))))))))) (DF 6) (DF 7) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9774 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 669 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 247 1 2 0 0 [0,2,4]))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9775 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 465 1 2 0 0 [4,5,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4))
]
private theorem sl167_ok : checkNarSlice certNarTbl 9928 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9776 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1111 0 1 0 0 [6,1,7,4,5]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9651 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DN (SW 9653 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9656 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DN (SW 6351 1 0 2 0 [4,5,6,0,1,3,7,8,9])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 6) (DF 9) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1698 0 2 0 0 [0,1,2,3,6,8,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9653 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6351 1 0 2 0 [4,5,6,0,1,3,7,8,9])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1648 0 1 0 0 [0,1,3,2,4,7,5])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 805 1 0 0 0 [4,7,5,0,3])) (DG 2 1)) (DL 4))) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [6,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl168_ok : checkNarSlice certNarTbl 9931 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6353 1 2 0 0 [3,5,6,8,9,7,0,2,1])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9655 1 2 0 0 [3,5,4,6,8,9,7,0,2,1])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1679 0 2 0 0 [0,3,1,4,5,6,8])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9652 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (DN (SW 9654 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9657 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (DN (SW 9658 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])))) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1895 0 2 0 0 [0,3,1,2,5,4,8,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9654 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9658 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (DG 5 1))) (DG 2 1)) (DL 3))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DG 2 1)) (DL 3))) (DL 0)))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl169_ok : checkNarSlice certNarTbl 9934 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9781 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9785 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4762 0 1 2 0 [0,1,2,4,5,6,7,9])) (DN (SW 6558 0 1 2 0 [0,1,2,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9705 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4729 0 1 2 0 [0,1,2,4,5,6,7,9])) (DN (SW 6454 0 1 2 0 [0,1,2,4,5,6,7,8,9]))))))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 7) (DF 6) (DF 9) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 1698 0 2 0 0 [0,1,2,3,6,8,7])) (DF 2)) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])))
]
private theorem sl170_ok : checkNarSlice certNarTbl 9937 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 9782 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6224 0 1 2 0 [1,2,3,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9786 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 6225 0 2 1 0 [1,3,2,7,9,8,6,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10284 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6456 0 2 1 0 [0,1,3,7,9,8,4,6,5])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 9706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 6270 0 2 1 0 [1,3,2,7,9,8,6,5]))))))) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 6) (DF 9) (DF 3) (DF 3) (DF 9) (DF 6) (DF 9) (DF 3)) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3])))
]
private theorem sl171_ok : checkNarSlice certNarTbl 9938 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9785 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 6558 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9705 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6454 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1650 0 1 0 0 [0,1,3,2,4,7,6])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1175 0 1 0 0 [0,3,2,4,7,6])) (DN (SW 51 1 0 0 0 [4,6]))))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 55 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl172_ok : checkNarSlice certNarTbl 9939 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 6224 0 1 2 0 [1,2,3,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 6225 0 2 1 0 [1,3,2,7,9,8,6,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6456 0 2 1 0 [0,1,3,7,9,8,4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6270 0 2 1 0 [1,3,2,7,9,8,6,5])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 88 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 172 1 0 0 0 [4,8,5])) (DN (SW 51 1 0 0 0 [4,6]))))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl173_ok : checkNarSlice certNarTbl 9940 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9786 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 6225 0 1 2 0 [1,2,3,4,5,6,8,9])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9706 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6270 0 1 2 0 [1,2,3,4,5,6,8,9])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1651 0 1 0 0 [0,1,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1416 0 1 0 0 [0,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6]))))) (DL 0)))) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 9783 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9795 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9704 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6449 0 2 1 0 [0,1,3,2,7,8,9,4,5]))))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3])))
]
private theorem sl174_ok : checkNarSlice certNarTbl 9941 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9784 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9802 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6447 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4728 0 2 1 0 [0,1,3,2,7,9,4,5])) (DG 3 1)))))) (DL 0))) (DF 3) (SB (SW 1698 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 9787 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (SB (SW 169 1 0 0 0 [7,4,6])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9788 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1656 0 1 0 0 [0,1,3,2,4,7,5])) (DG 6 0))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl175_ok : checkNarSlice certNarTbl 9943 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 9 0) (DN (SW 9824 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DN (SW 5044 0 1 2 0 [0,1,2,5,6,7,8,9]))))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (SB (SW 1053 0 2 0 0 [3,4,6,7,8])) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (SB (SW 66 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 6) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9824 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5044 0 1 2 0 [0,1,2,5,6,7,8,9])) (DG 5 1)))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 8) (DF 3) (DF 2) (DF 2) (SB (SW 160 2 0 0 0 [4,4,8])) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 9678 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 9681 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 5 1)) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9693 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 6442 2 0 1 0 [6,9,7,8,0,1,3,5,4])) (DG 5 1)) (DL 6))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 1679 0 2 0 0 [0,3,1,4,5,6,8])) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl176_ok : checkNarSlice certNarTbl 9946 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9789 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 463 2 1 0 0 [9,8,5]))) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DL 6))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 131 2 0 0 0 [4,5,8])) (DF 2)) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 169 1 0 0 0 [0,1,2]))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9790 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9791 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4762 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 6558 0 1 2 0 [0,1,2,3,4,5,6,8,9])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9708 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9709 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4729 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,8,9]))))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 1895 0 2 0 0 [0,3,1,2,5,4,8,7])) (DF 2)) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 169 1 0 0 0 [0,1,2]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5))
]
private theorem sl177_ok : checkNarSlice certNarTbl 9949 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9791 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6558 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9709 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 5 1)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DN (SW 51 1 0 0 0 [3,5]))))) (DL 0)))) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 55 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 9792 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 851 0 2 0 0 [0,1,6,7,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl178_ok : checkNarSlice certNarTbl 9951 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9793 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1187 1 0 0 0 [3,7,0,6,2,1])) (DG 5 0))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 6555 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 6575 0 2 1 0 [0,1,6,7,9,8,3,5,4])) (DG 5 1)) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9694 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 6269 2 0 1 0 [9,7,8,1,2,5,3,4])) (DG 5 1)) (DL 6))))) (DL 0))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 5) (SB (SW 49 1 0 0 0 [7,4])) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2))
]
private theorem sl179_ok : checkNarSlice certNarTbl 9953 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9794 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6556 0 1 2 0 [0,1,2,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6559 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 6560 0 1 2 0 [0,1,2,3,4,5,6,8,9])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9711 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6448 0 1 2 0 [0,1,2,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6456 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2))
]
private theorem sl180_ok : checkNarSlice certNarTbl 9955 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6556 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6560 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6448 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DN (SW 88 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DN (SW 179 1 0 0 0 [7,4,5]))))) (DL 0)))) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9795 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6449 0 2 1 0 [0,1,3,2,7,8,9,4,5])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7]))))) (DL 0)))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl181_ok : checkNarSlice certNarTbl 9956 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9802 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4728 0 2 1 0 [0,1,3,2,7,9,4,5])) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1652 0 2 0 0 [0,1,2,3,5,4,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 538 0 2 0 0 [0,2,3,5])) (DG 3 1)))) (DL 0)))) (DF 2)) (DF 3) (SB (SW 55 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 9681 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 5 1)) (DL 6)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6442 2 0 1 0 [6,9,7,8,0,1,3,5,4])) (DG 5 1)) (DL 6)) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 88 0 0 0 0 [0,3,1])) (DR 4)) (DL 5)) (BS 2 (BP 2 (DN (SW 84 0 0 0 0 [0,3,2])) (DR 4)) (DL 5))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl182_ok : checkNarSlice certNarTbl 9958 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6575 0 2 1 0 [0,1,6,7,9,8,3,5,4])) (DG 5 1)) (DL 6)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6269 2 0 1 0 [9,7,8,1,2,5,3,4])) (DG 5 1)) (DL 6)) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 88 0 0 0 0 [0,3,1])) (DR 4)) (DL 5)) (BS 2 (BP 2 (DN (SW 84 0 0 0 0 [0,3,2])) (DR 4)) (DL 5))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6559 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 6560 0 1 2 0 [0,1,2,3,4,5,6,8,9])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6456 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 88 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7])))) (BS 2 (DL 4) (BP 2 (DN (SW 172 2 0 0 0 [5,4,8])) (DN (SW 51 2 0 0 0 [5,7]))))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5))
]
private theorem sl183_ok : checkNarSlice certNarTbl 9960 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6560 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 88 0 0 0 0 [0,6,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 179 1 0 0 0 [7,4,5])) (DG 2 1)))) (DL 0)))) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 51 2 0 0 0 [5,7])) (DR 4))) (BS 2 (DL 4) (BP 2 (DN (SW 51 2 0 0 0 [5,7])) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 6 1) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1786 2 1 0 0 [4,7,5,6,1,0,3]))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1035 0 1 0 0 [0,6,1,3,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9796 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (SB (SW 203 1 0 0 0 [4,4,7,6])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl184_ok : checkNarSlice certNarTbl 9962 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9797 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 1657 0 1 0 0 [0,1,3,2,4,7,5])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1191 1 2 0 0 [1,0,3,4,7,5]))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1016 0 1 0 0 [0,6,1,7,3]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1418 1 2 0 0 [1,0,3,4,7,5]))) (DF 5) (DF 5) (SB (SW 1016 0 1 0 0 [0,6,1,7,3])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 9713 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 518 1 2 0 0 [1,4,6,5]))) (SB (SW 1016 0 1 0 0 [0,6,1,7,3])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl185_ok : checkNarSlice certNarTbl 9965 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 9 0)) (DG 7 1)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 9 0)) (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 112 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DG 5 0) (DG 7 0)) (BP 2 (DG 5 0) (DN (SW 1409 1 2 0 0 [1,0,3,4,5,7]))))))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 6) (DF 7) (DF 7) (DF 5) (DF 7) (DF 5) (DF 7) (DF 9)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1191 1 2 0 0 [1,0,3,4,7,5]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6414 2 0 1 0 [6,9,7,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9695 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl186_ok : checkNarSlice certNarTbl 9969 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9798 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 336 2 0 0 0 [6,9,7]))) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 202 1 0 0 0 [1,1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 203 1 0 0 0 [1,1,0,2]))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9799 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4761 0 1 2 0 [0,1,2,3,4,5,7,9])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9714 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4727 0 1 2 0 [0,1,2,3,4,5,7,9]))))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 203 1 0 0 0 [1,1,0,2]))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9800 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 851 0 2 0 0 [0,1,6,7,9]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 82 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl187_ok : checkNarSlice certNarTbl 9972 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9801 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 1196 0 1 0 0 [0,6,1,2,3,7])))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 6415 2 0 1 0 [6,9,7,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6441 2 0 1 0 [6,9,7,8,0,1,3,5,4])) (DG 5 1)) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 1679 0 2 0 0 [0,3,1,4,5,6,8])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9803 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6557 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6451 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DN (SW 6452 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 1895 0 2 0 0 [0,3,1,2,5,4,8,7])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5))
]
private theorem sl188_ok : checkNarSlice certNarTbl 9975 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DG 9 0) (DN (SW 7111 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DN (SW 4764 0 1 2 0 [0,1,2,3,4,5,6,9])))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 1053 0 2 0 0 [3,4,6,7,8])) (DF 2) (DF 2) (DF 2) (DF 3) (SB (SW 206 2 0 0 0 [5,4,7,8])) (DF 2)) (DF 0) (DF 0) (SB (SW 66 2 0 0 0 [7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9825 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4764 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 5 1))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 160 2 0 0 0 [4,4,8])) (DF 2) (DF 2) (DF 2) (DF 3) (SB (SW 151 2 0 0 0 [4,5,7])) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1281 0 2 0 0 [0,2,3,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 198 0 0 0 0 [0,7,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,8,6]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1437 1 2 0 0 [2,0,4,1,7,5])))
]
private theorem sl189_ok : checkNarSlice certNarTbl 9978 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1281 0 2 0 0 [0,2,3,4,7,6]))) (SB (SW 198 0 0 0 0 [0,7,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1130 2 1 0 0 [1,7,5,6,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 10282 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3753 2 0 1 0 [7,9,0,3,1,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 105 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10046 2 0 1 0 [7,8,9,0,3,1,2,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 121 2 0 0 0 [5,4,7]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 2 0 0 0 [5,1,6])))
]
private theorem sl190_ok : checkNarSlice certNarTbl 9981 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7678 0 1 2 0 [0,1,2,3,4,5,6,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1282 0 2 0 0 [0,2,3,4,7,6]))) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1254 1 2 0 0 [2,0,3,4,1,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6911 2 0 1 0 [7,9,0,3,1,2,6,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1281 0 1 0 0 [0,3,2,7,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 198 0 0 0 0 [0,4,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 197 2 0 0 0 [5,1,1,7]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 9 0)) (BP 2 (DG 5 1) (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 9))
]
private theorem sl191_ok : checkNarSlice certNarTbl 9985 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6462 1 0 2 0 [3,4,5,0,2,1,6,7,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 9 0)) (BP 2 (DG 5 1) (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DN (SW 176 1 0 0 0 [0,1,2]))))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1445 2 1 0 0 [4,5,6,0,2,1]))) (DF 5) (DF 5) (SB (SW 1130 1 0 0 0 [7,4,5,3,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 198 0 0 0 0 [0,3,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])))
]
private theorem sl192_ok : checkNarSlice certNarTbl 9988 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6897 2 0 1 0 [6,9,7,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1356 2 1 0 0 [4,5,6,0,2,1]))) (SB (SW 1130 1 0 0 0 [7,4,5,3,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 198 0 0 0 0 [0,3,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3756 1 0 2 0 [4,5,0,2,1,3,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 121 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3752 1 0 2 0 [4,5,0,2,1,3,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1282 0 2 0 0 [0,2,3,4,7,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 197 1 0 0 0 [2,0,0,3])))
]
private theorem sl193_ok : checkNarSlice certNarTbl 9991 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 4940 2 0 1 0 [6,9,7,0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 1 0 0 0 [1,0,2]))) (SB (SW 121 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6898 2 0 1 0 [6,9,7,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1913 2 1 0 0 [4,7,5,6,0,3,2,1]))) (SB (SW 1254 0 1 0 0 [0,6,1,2,7,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9804 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9805 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl194_ok : checkNarSlice certNarTbl 9994 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9806 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [4,7,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9807 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [4,8,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl195_ok : checkNarSlice certNarTbl 9998 sl195 = true := rfl

theorem nar_part19_ok : ∀ i, 9500 ≤ i → i < 10000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 9760
  · 
    by_cases h1 : i < 9622
    · 
      by_cases h2 : i < 9548
      · 
        by_cases h3 : i < 9527
        · 
          by_cases h4 : i < 9511
          · 
            by_cases h5 : i < 9506
            · 
              by_cases h6 : i < 9501
              · exact (by omega : 9500 = i) ▸ st_9500_ok
              · 
                by_cases h7 : i < 9503
                · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 9503; omega)
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 9506; omega)
            · 
              by_cases h8 : i < 9508
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 9508; omega)
              · 
                by_cases h9 : i < 9509
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 9509; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 9511; omega)
          · 
            by_cases h10 : i < 9518
            · 
              by_cases h11 : i < 9514
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 9514; omega)
              · 
                by_cases h12 : i < 9516
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 9516; omega)
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 9518; omega)
            · 
              by_cases h13 : i < 9521
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 9521; omega)
              · 
                by_cases h14 : i < 9525
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 9525; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 9527; omega)
        · 
          by_cases h15 : i < 9537
          · 
            by_cases h16 : i < 9533
            · 
              by_cases h17 : i < 9529
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 9529; omega)
              · 
                by_cases h18 : i < 9532
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 9532; omega)
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 9533; omega)
            · 
              by_cases h19 : i < 9535
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 9535; omega)
              · 
                by_cases h20 : i < 9536
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 9536; omega)
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 9537; omega)
          · 
            by_cases h21 : i < 9543
            · 
              by_cases h22 : i < 9539
              · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 9539; omega)
              · 
                by_cases h23 : i < 9541
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 9541; omega)
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 9543; omega)
            · 
              by_cases h24 : i < 9545
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 9545; omega)
              · 
                by_cases h25 : i < 9547
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 9547; omega)
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 9548; omega)
      · 
        by_cases h26 : i < 9580
        · 
          by_cases h27 : i < 9560
          · 
            by_cases h28 : i < 9554
            · 
              by_cases h29 : i < 9549
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 9549; omega)
              · 
                by_cases h30 : i < 9551
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 9551; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 9554; omega)
            · 
              by_cases h31 : i < 9556
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 9556; omega)
              · 
                by_cases h32 : i < 9558
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 9558; omega)
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 9560; omega)
          · 
            by_cases h33 : i < 9568
            · 
              by_cases h34 : i < 9562
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 9562; omega)
              · 
                by_cases h35 : i < 9565
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 9565; omega)
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 9568; omega)
            · 
              by_cases h36 : i < 9573
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 9573; omega)
              · 
                by_cases h37 : i < 9577
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 9577; omega)
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 9580; omega)
        · 
          by_cases h38 : i < 9601
          · 
            by_cases h39 : i < 9588
            · 
              by_cases h40 : i < 9582
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 9582; omega)
              · 
                by_cases h41 : i < 9585
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 9585; omega)
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 9588; omega)
            · 
              by_cases h42 : i < 9592
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 9592; omega)
              · 
                by_cases h43 : i < 9596
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 9596; omega)
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 9601; omega)
          · 
            by_cases h44 : i < 9614
            · 
              by_cases h45 : i < 9607
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 9607; omega)
              · 
                by_cases h46 : i < 9612
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 9612; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 9614; omega)
            · 
              by_cases h47 : i < 9617
              · 
                by_cases h48 : i < 9616
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 9616; omega)
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 9617; omega)
              · 
                by_cases h49 : i < 9619
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 9619; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 9622; omega)
    · 
      by_cases h50 : i < 9698
      · 
        by_cases h51 : i < 9663
        · 
          by_cases h52 : i < 9643
          · 
            by_cases h53 : i < 9634
            · 
              by_cases h54 : i < 9626
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 9626; omega)
              · 
                by_cases h55 : i < 9628
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 9628; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 9634; omega)
            · 
              by_cases h56 : i < 9637
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 9637; omega)
              · 
                by_cases h57 : i < 9640
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 9640; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 9643; omega)
          · 
            by_cases h58 : i < 9653
            · 
              by_cases h59 : i < 9646
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 9646; omega)
              · 
                by_cases h60 : i < 9649
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 9649; omega)
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 9653; omega)
            · 
              by_cases h61 : i < 9657
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 9657; omega)
              · 
                by_cases h62 : i < 9660
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 9660; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 9663; omega)
        · 
          by_cases h63 : i < 9680
          · 
            by_cases h64 : i < 9670
            · 
              by_cases h65 : i < 9665
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 9665; omega)
              · 
                by_cases h66 : i < 9667
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 9667; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 9670; omega)
            · 
              by_cases h67 : i < 9674
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 9674; omega)
              · 
                by_cases h68 : i < 9677
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 9677; omega)
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 9680; omega)
          · 
            by_cases h69 : i < 9689
            · 
              by_cases h70 : i < 9683
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 9683; omega)
              · 
                by_cases h71 : i < 9686
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 9686; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 9689; omega)
            · 
              by_cases h72 : i < 9692
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 9692; omega)
              · 
                by_cases h73 : i < 9695
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 9695; omega)
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 9698; omega)
      · 
        by_cases h74 : i < 9726
        · 
          by_cases h75 : i < 9713
          · 
            by_cases h76 : i < 9707
            · 
              by_cases h77 : i < 9701
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 9701; omega)
              · 
                by_cases h78 : i < 9704
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 9704; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 9707; omega)
            · 
              by_cases h79 : i < 9709
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 9709; omega)
              · 
                by_cases h80 : i < 9712
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 9712; omega)
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 9713; omega)
          · 
            by_cases h81 : i < 9721
            · 
              by_cases h82 : i < 9715
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 9715; omega)
              · 
                by_cases h83 : i < 9718
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 9718; omega)
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 9721; omega)
            · 
              by_cases h84 : i < 9722
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 9722; omega)
              · 
                by_cases h85 : i < 9724
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 9724; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 9726; omega)
        · 
          by_cases h86 : i < 9741
          · 
            by_cases h87 : i < 9732
            · 
              by_cases h88 : i < 9728
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 9728; omega)
              · 
                by_cases h89 : i < 9730
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 9730; omega)
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 9732; omega)
            · 
              by_cases h90 : i < 9735
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 9735; omega)
              · 
                by_cases h91 : i < 9738
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 9738; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 9741; omega)
          · 
            by_cases h92 : i < 9749
            · 
              by_cases h93 : i < 9744
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 9744; omega)
              · 
                by_cases h94 : i < 9747
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 9747; omega)
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 9749; omega)
            · 
              by_cases h95 : i < 9755
              · 
                by_cases h96 : i < 9752
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 9752; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 9755; omega)
              · 
                by_cases h97 : i < 9758
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 9758; omega)
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 9760; omega)
  · 
    by_cases h98 : i < 9875
    · 
      by_cases h99 : i < 9828
      · 
        by_cases h100 : i < 9792
        · 
          by_cases h101 : i < 9776
          · 
            by_cases h102 : i < 9769
            · 
              by_cases h103 : i < 9763
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 9763; omega)
              · 
                by_cases h104 : i < 9766
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 9766; omega)
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 9769; omega)
            · 
              by_cases h105 : i < 9771
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 9771; omega)
              · 
                by_cases h106 : i < 9773
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 9773; omega)
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 9776; omega)
          · 
            by_cases h107 : i < 9785
            · 
              by_cases h108 : i < 9779
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 9779; omega)
              · 
                by_cases h109 : i < 9782
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 9782; omega)
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 9785; omega)
            · 
              by_cases h110 : i < 9788
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 9788; omega)
              · 
                by_cases h111 : i < 9790
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 9790; omega)
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 9792; omega)
        · 
          by_cases h112 : i < 9811
          · 
            by_cases h113 : i < 9800
            · 
              by_cases h114 : i < 9795
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 9795; omega)
              · 
                by_cases h115 : i < 9798
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 9798; omega)
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 9800; omega)
            · 
              by_cases h116 : i < 9804
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 9804; omega)
              · 
                by_cases h117 : i < 9808
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 9808; omega)
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 9811; omega)
          · 
            by_cases h118 : i < 9822
            · 
              by_cases h119 : i < 9814
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 9814; omega)
              · 
                by_cases h120 : i < 9818
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 9818; omega)
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 9822; omega)
            · 
              by_cases h121 : i < 9825
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 9825; omega)
              · 
                by_cases h122 : i < 9827
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 9827; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 9828; omega)
      · 
        by_cases h123 : i < 9852
        · 
          by_cases h124 : i < 9842
          · 
            by_cases h125 : i < 9834
            · 
              by_cases h126 : i < 9829
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 9829; omega)
              · 
                by_cases h127 : i < 9831
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 9831; omega)
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 9834; omega)
            · 
              by_cases h128 : i < 9836
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 9836; omega)
              · 
                by_cases h129 : i < 9839
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 9839; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 9842; omega)
          · 
            by_cases h130 : i < 9846
            · 
              by_cases h131 : i < 9844
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 9844; omega)
              · 
                by_cases h132 : i < 9845
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 9845; omega)
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 9846; omega)
            · 
              by_cases h133 : i < 9848
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 9848; omega)
              · 
                by_cases h134 : i < 9850
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 9850; omega)
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 9852; omega)
        · 
          by_cases h135 : i < 9860
          · 
            by_cases h136 : i < 9857
            · 
              by_cases h137 : i < 9854
              · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 9854; omega)
              · 
                by_cases h138 : i < 9856
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 9856; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 9857; omega)
            · 
              by_cases h139 : i < 9858
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 9858; omega)
              · 
                by_cases h140 : i < 9859
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 9859; omega)
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 9860; omega)
          · 
            by_cases h141 : i < 9864
            · 
              by_cases h142 : i < 9861
              · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 9861; omega)
              · 
                by_cases h143 : i < 9862
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 9862; omega)
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 9864; omega)
            · 
              by_cases h144 : i < 9870
              · 
                by_cases h145 : i < 9867
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 9867; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 9870; omega)
              · 
                by_cases h146 : i < 9873
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 9873; omega)
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 9875; omega)
    · 
      by_cases h147 : i < 9938
      · 
        by_cases h148 : i < 9903
        · 
          by_cases h149 : i < 9887
          · 
            by_cases h150 : i < 9880
            · 
              by_cases h151 : i < 9876
              · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 9876; omega)
              · 
                by_cases h152 : i < 9878
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 9878; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 9880; omega)
            · 
              by_cases h153 : i < 9881
              · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 9881; omega)
              · 
                by_cases h154 : i < 9883
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 9883; omega)
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 9887; omega)
          · 
            by_cases h155 : i < 9895
            · 
              by_cases h156 : i < 9890
              · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 9890; omega)
              · 
                by_cases h157 : i < 9893
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 9893; omega)
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 9895; omega)
            · 
              by_cases h158 : i < 9898
              · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 9898; omega)
              · 
                by_cases h159 : i < 9901
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 9901; omega)
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 9903; omega)
        · 
          by_cases h160 : i < 9919
          · 
            by_cases h161 : i < 9910
            · 
              by_cases h162 : i < 9906
              · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 9906; omega)
              · 
                by_cases h163 : i < 9908
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 9908; omega)
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 9910; omega)
            · 
              by_cases h164 : i < 9912
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 9912; omega)
              · 
                by_cases h165 : i < 9915
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 9915; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 9919; omega)
          · 
            by_cases h166 : i < 9928
            · 
              by_cases h167 : i < 9922
              · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 9922; omega)
              · 
                by_cases h168 : i < 9925
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 9925; omega)
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 9928; omega)
            · 
              by_cases h169 : i < 9934
              · 
                by_cases h170 : i < 9931
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 9931; omega)
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 9934; omega)
              · 
                by_cases h171 : i < 9937
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 9937; omega)
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 9938; omega)
      · 
        by_cases h172 : i < 9960
        · 
          by_cases h173 : i < 9949
          · 
            by_cases h174 : i < 9941
            · 
              by_cases h175 : i < 9939
              · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 9939; omega)
              · 
                by_cases h176 : i < 9940
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 9940; omega)
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 9941; omega)
            · 
              by_cases h177 : i < 9943
              · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 9943; omega)
              · 
                by_cases h178 : i < 9946
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 9946; omega)
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 9949; omega)
          · 
            by_cases h179 : i < 9955
            · 
              by_cases h180 : i < 9951
              · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 9951; omega)
              · 
                by_cases h181 : i < 9953
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 9953; omega)
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 9955; omega)
            · 
              by_cases h182 : i < 9956
              · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 9956; omega)
              · 
                by_cases h183 : i < 9958
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 9958; omega)
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 9960; omega)
        · 
          by_cases h184 : i < 9978
          · 
            by_cases h185 : i < 9969
            · 
              by_cases h186 : i < 9962
              · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 9962; omega)
              · 
                by_cases h187 : i < 9965
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 9965; omega)
                · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 9969; omega)
            · 
              by_cases h188 : i < 9972
              · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 9972; omega)
              · 
                by_cases h189 : i < 9975
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 9975; omega)
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 9978; omega)
          · 
            by_cases h190 : i < 9988
            · 
              by_cases h191 : i < 9981
              · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 9981; omega)
              · 
                by_cases h192 : i < 9985
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 9985; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 9988; omega)
            · 
              by_cases h193 : i < 9994
              · 
                by_cases h194 : i < 9991
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 9991; omega)
                · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 9994; omega)
              · 
                by_cases h195 : i < 9998
                · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 9998; omega)
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 10000; omega)

end NarP19

end XYXAvoid
