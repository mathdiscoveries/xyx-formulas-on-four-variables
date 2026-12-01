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
# Shared Narayana Library Verification Part 12 (states 6000..6499)
-/

@[expose] public section

namespace XYXAvoid

section NarP12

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
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DG 6 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (DG 7 1) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DL 6)) (BS 2 (DG 6 1) (DL 6))) (DG 2 0))))) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 6) (DF 6) (SB (SW 49 0 0 0 0 [6,1])) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 6000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))))))) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1839 0 1 0 0 [6,0,1,2,3,4,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (DG 7 1) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DL 6)) (BS 2 (DG 6 1) (DL 6))) (DG 2 0))))) (SB (SW 49 0 0 0 0 [6,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 6002 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 5471 1 2 0 0 [3,5,6,4,7,0,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4486 1 2 0 0 [3,5,6,4,7,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4410 1 2 0 0 [3,5,6,4,7,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5471 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4486 1 2 0 0 [3,5,6,4,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5471 2 1 0 0 [4,7,6,5,3,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4486 2 1 0 0 [4,7,6,5,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl2_ok : checkNarSlice certNarTbl 6004 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4127 0 2 1 0 [0,2,1,4,5,7,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4410 2 1 0 0 [4,7,6,5,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4131 1 2 0 0 [2,4,5,3,6,7,0])) (DG 7 0)) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4485 1 2 0 0 [2,4,5,3,6,7,1])) (DG 7 0)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4143 1 2 0 0 [2,5,3,7,6,0,1])) (DG 6 0)) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4487 1 2 0 0 [2,4,5,3,7,6,1])) (DG 6 0)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4131 1 2 0 0 [2,4,5,3,6,7,0]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4485 1 2 0 0 [2,4,5,3,6,7,1]))) (DG 5 0))) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl3_ok : checkNarSlice certNarTbl 6008 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4143 1 2 0 0 [2,5,3,7,6,0,1]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4487 1 2 0 0 [2,4,5,3,7,6,1]))) (DG 5 0))) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5471 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4486 1 2 0 0 [3,5,6,4,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4410 1 2 0 0 [3,5,6,4,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4131 1 2 0 0 [2,4,5,3,6,7,0])) (DG 7 0)) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4485 1 2 0 0 [2,4,5,3,6,7,1])) (DG 7 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl4_ok : checkNarSlice certNarTbl 6012 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4143 1 2 0 0 [2,5,3,7,6,0,1])) (DG 6 0)) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4487 1 2 0 0 [2,4,5,3,7,6,1])) (DG 6 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4131 1 2 0 0 [2,4,5,3,6,7,0]))) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4485 1 2 0 0 [2,4,5,3,6,7,1]))) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4143 1 2 0 0 [2,5,3,7,6,0,1]))) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4487 1 2 0 0 [2,4,5,3,7,6,1]))) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 5801 2 0 1 0 [6,7,0,3,1,2,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 4497 0 2 1 0 [0,1,3,2,7,4,6]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 6016 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 4496 0 2 1 0 [0,1,3,2,7,6,4]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5801 2 0 1 0 [6,7,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 4497 0 2 1 0 [0,1,3,2,7,4,6])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 4496 0 2 1 0 [0,1,3,2,7,6,4])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 5972 2 0 1 0 [5,7,6,0,1,2,3,4]))) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5972 2 0 1 0 [5,7,6,0,1,2,3,4])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 6021 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 5801 2 0 1 0 [6,7,0,3,1,2,4,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5801 2 0 1 0 [6,7,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 5972 2 0 1 0 [5,7,6,0,1,2,3,4]))) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5972 2 0 1 0 [5,7,6,0,1,2,3,4])) (DG 4 1)) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 5970 2 0 1 0 [4,7,5,6,0,1,2,3]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5970 2 0 1 0 [4,7,5,6,0,1,2,3])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl7_ok : checkNarSlice certNarTbl 6027 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 5800 1 2 0 0 [4,5,6,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,7]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4393 1 0 2 0 [4,5,0,1,3,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 159 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4393 2 0 1 0 [6,7,0,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3206 2 0 1 0 [6,7,0,1,2,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5800 2 1 0 0 [6,7,4,5,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 159 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 6033 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1])) (DG 6 0)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [5,7,6,0,1])) (DG 6 0)) (DL 5))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 105 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1]))) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 1121 2 0 0 0 [5,7,6,0,1]))) (DL 5))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (SB (SW 105 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4393 1 0 2 0 [4,5,0,1,3,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5800 1 2 0 0 [4,5,6,7,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 6037 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [5,7,6,0,1])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 159 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1]))) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 1121 2 0 0 0 [5,7,6,0,1]))) (DL 5)) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (SB (SW 159 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 5973 2 0 1 0 [5,7,6,0,1,2,4,3]))) (DG 4 0)) (DG 3 0))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 5973 2 0 1 0 [5,7,6,0,1,2,4,3])) (DG 4 1)) (DG 4 0)) (DG 3 0))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3])) (DG 5 0)) (DL 4)) (DG 3 0))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5))
]
private theorem sl10_ok : checkNarSlice certNarTbl 6041 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3]))) (DL 4)) (DG 3 0))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 5973 2 0 1 0 [5,7,6,0,1,2,4,3]))) (DG 4 0)))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 5973 2 0 1 0 [5,7,6,0,1,2,4,3])) (DG 4 1)) (DG 4 0)))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3])) (DG 5 0)) (DL 4)))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DR 4) (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3]))) (DL 4)))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 5973 2 1 0 0 [5,7,6,3,4,0,2,1]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl11_ok : checkNarSlice certNarTbl 6046 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5973 2 1 0 0 [5,7,6,3,4,0,2,1])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 5968 2 0 1 0 [4,7,5,6,0,2,1,3]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5968 2 0 1 0 [4,7,5,6,0,2,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 5965 1 2 0 0 [3,5,6,4,7,0,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 5783 1 2 0 0 [3,5,6,4,7,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5965 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5783 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl12_ok : checkNarSlice certNarTbl 6052 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 5965 2 1 0 0 [4,7,6,5,3,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 5783 2 1 0 0 [4,7,6,5,3,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 159 2 0 0 0 [1,3,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 5801 1 2 0 0 [2,3,4,6,7,5,0,1]))))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (DL 4) (DG 5 1))) (DG 1 0))))) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5969 1 0 2 0 [2,4,3,5,0,1,7,6]))))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (DG 5 0) (DG 6 1))) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4])) (DG 7 0)) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 3207 2 0 1 0 [6,7,0,2,3,4])) (DG 7 0)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl13_ok : checkNarSlice certNarTbl 6057 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1])) (DG 6 0)) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4480 1 2 0 0 [2,4,5,3,7,6,0])) (DG 6 0)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 3207 2 0 1 0 [6,7,0,2,3,4]))) (DG 5 0))) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4480 1 2 0 0 [2,4,5,3,7,6,0]))) (DG 5 0))) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5972 1 2 0 0 [2,3,4,5,7,6,0,1]))))) (DG 1 0)) (BS 1 (BP 1 (DR 2) (BS 2 (DG 4 0) (DG 6 1))) (DG 1 0))))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl14_ok : checkNarSlice certNarTbl 6061 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4150 0 1 2 0 [0,1,2,3,5,6,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (DG 6 1))) (DG 1 0))))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5965 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5783 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 5801 1 2 0 0 [2,3,4,6,7,5,0,1])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DL 4) (DG 5 1)) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4])) (DG 7 0)) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3207 2 0 1 0 [6,7,0,2,3,4])) (DG 7 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl15_ok : checkNarSlice certNarTbl 6065 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1])) (DG 6 0)) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4480 1 2 0 0 [2,4,5,3,7,6,0])) (DG 6 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4]))) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3207 2 0 1 0 [6,7,0,2,3,4]))) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1]))) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4480 1 2 0 0 [2,4,5,3,7,6,0]))) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5972 1 2 0 0 [2,3,4,5,7,6,0,1])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 6 1)) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl16_ok : checkNarSlice certNarTbl 6069 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4150 0 1 2 0 [0,1,2,3,5,6,7])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 6 1)) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 5801 2 0 1 0 [6,7,0,3,1,2,4,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 4497 0 2 1 0 [0,1,3,2,7,4,6]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 4496 0 2 1 0 [0,1,3,2,7,6,4]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5801 2 0 1 0 [6,7,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 4497 0 2 1 0 [0,1,3,2,7,4,6])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 6073 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 4496 0 2 1 0 [0,1,3,2,7,6,4])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 4868 2 0 1 0 [6,7,0,3,1,2,4,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 4501 0 2 1 0 [0,1,3,2,7,4,6]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 4500 0 2 1 0 [0,1,3,2,7,6,4]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 5972 2 0 1 0 [5,7,6,0,1,2,3,4]))) (DG 4 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5972 2 0 1 0 [5,7,6,0,1,2,3,4])) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 6079 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 5984 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 4 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 5970 2 0 1 0 [4,7,5,6,0,1,2,3]))) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5970 2 0 1 0 [4,7,5,6,0,1,2,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 5800 1 2 0 0 [4,5,6,7,0,2,3,1]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4393 1 0 2 0 [4,5,0,1,3,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,4,5])) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 6085 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4393 2 0 1 0 [6,7,0,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5800 2 1 0 0 [6,7,4,5,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,4,5])) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1])) (DG 6 0)) (DL 5))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,1,2])) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1]))) (DL 5))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,1,2])) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 4498 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 4 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 49 1 0 0 0 [0,1]))) (DG 2 0))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl20_ok : checkNarSlice certNarTbl 6090 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4393 1 0 2 0 [4,5,0,1,3,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,4,5])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5800 1 2 0 0 [4,5,6,7,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,2,3])) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,2])) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 5799 1 2 0 0 [3,4,5,7,6,0,2,1]))) (DL 5)) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,2])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4499 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 1 0 0 0 [0,2,3])) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 6095 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 5973 2 0 1 0 [5,7,6,0,1,2,4,3]))) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 5973 2 0 1 0 [5,7,6,0,1,2,4,3])) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 4202 1 2 0 0 [3,4,5,7,6,1,2]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 4 1) (DN (SW 4398 1 2 0 0 [3,5,7,6,0,1,2]))) (DG 2 0))))))) (SB (SW 42 0 0 0 0 [0,1])) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,4,6])) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4202 1 2 0 0 [3,4,5,7,6,1,2])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4398 1 2 0 0 [3,5,7,6,0,1,2])) (DG 2 1)) (DG 2 0))))))) (SB (SW 42 0 0 0 0 [0,1])) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DR 5) (DN (SW 4470 2 0 1 0 [5,6,7,0,2,1,3]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 6100 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 5968 2 0 1 0 [4,7,5,6,0,2,1,3]))) (DG 2 0)) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5968 2 0 1 0 [4,7,5,6,0,2,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 5965 1 2 0 0 [3,5,6,4,7,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5965 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 5965 2 1 0 0 [4,7,6,5,3,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,3,6])) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl23_ok : checkNarSlice certNarTbl 6105 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (DG 5 0) (BP 2 (DN (SW 5969 1 0 2 0 [2,4,3,5,0,1,7,6])) (DG 6 0)))) (DG 1 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 105 1 0 0 0 [7,2,4])) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4])) (DG 7 0)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1])) (DG 6 0)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4]))) (DG 5 0))) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1]))) (DG 5 0))) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl24_ok : checkNarSlice certNarTbl 6110 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5965 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,2,4])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4])) (DG 7 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1])) (DG 6 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4395 2 0 1 0 [6,7,0,1,2,3,4]))) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5963 1 2 0 0 [2,4,5,3,7,6,0,1]))) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl25_ok : checkNarSlice certNarTbl 6115 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4151 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 126 1 0 0 0 [0,2,4])) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4465 0 1 2 0 [0,1,2,3,4,5,6])) (DN (SW 2607 0 1 2 0 [1,2,4,5,6]))) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 203 0 0 0 0 [0,0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3427 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3260 0 2 1 0 [0,2,1,7,3,4]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 213 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4469 0 2 1 0 [0,2,1,6,7,3,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl26_ok : checkNarSlice certNarTbl 6120 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5936 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5940 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5942 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5943 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5944 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 6125 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5945 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)))))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5946 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4190 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0))))) (SB (SW 91 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 91 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)) (SB (SW 906 1 2 0 0 [0,3,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 3091 0 2 1 0 [0,2,1,5,7,6])) (DG 2 1)) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,3,4,5,6,7])) (DG 4 1)) (DG 2 0))))))) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (SB (SW 159 2 0 0 0 [3,4,6])) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl28_ok : checkNarSlice certNarTbl 6130 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6004 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6005 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6006 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6007 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6008 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DG 3 0)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6009 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (DR 2)) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl29_ok : checkNarSlice certNarTbl 6134 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6010 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (DR 2)) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6011 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 5 0)) (DR 2)) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6012 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 5 0)) (DR 2)) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6013 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6014 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6015 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl30_ok : checkNarSlice certNarTbl 6140 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6016 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6017 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6018 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 5 0))) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3154 0 1 2 0 [0,1,2,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 2468 0 1 2 0 [0,1,4,5,6])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2468 2 1 0 0 [6,7,4,3,0])) (DG 2 1)) (BP 2 (DN (SW 2589 1 0 2 0 [3,5,1,2,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2605 0 1 2 0 [1,2,3,5,7])) (DG 2 1))))) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl31_ok : checkNarSlice certNarTbl 6146 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 374 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 2591 1 2 0 0 [5,3,6,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1090 0 2 0 0 [0,1,3,6,7])) (DR 6)) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 7 0)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])))
]
private theorem sl32_ok : checkNarSlice certNarTbl 6150 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 1091 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,5]))) (DG 2 0))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DR 3) (DN (SW 49 0 0 0 0 [0,2]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1091 2 0 0 0 [5,7,6,0,1])) (DR 5)) (DG 4 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4)) (DL 3))) (DL 0))))) (DF 4) (DF 4) (TR (FR 1 (D (BS 0 (BP 0 (DR 5) (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,4]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [3,4])) (DR 3)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))))
]
private theorem sl33_ok : checkNarSlice certNarTbl 6154 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1091 1 2 0 0 [2,3,4,5,7])) (DR 5)) (DG 4 0)) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4)) (DG 3 0)) (DR 1)) (DL 0))))) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (DR 5) (BS 1 (BP 1 (DN (SW 49 1 0 0 0 [2,4])) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [0,1])) (DR 3)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 383 2 1 0 0 [4,7,6])) (DG 6 0)) (DL 4))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 736 2 1 0 0 [4,7,6,3])) (DG 6 0)) (DL 4)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 1576 2 0 0 0 [3,6,5,4,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 6156 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,6,7,3,4])) (DG 4 1)) (DG 2 0))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1256 2 0 0 0 [4,4,7,6,3,2])) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 5829 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 4 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DR 3) (DN (SW 1022 2 0 0 0 [4,3,5,0,2]))) (DL 3))) (DL 0))))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 1 (D (BS 0 (BP 0 (DR 5) (BS 1 (BP 1 (DG 2 1) (DN (SW 1022 0 1 0 0 [0,5,2,3,4]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1022 1 2 0 0 [1,0,2,3,4]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 5830 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DL 6))) (DG 2 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1389 1 0 0 0 [6,3,5,4,0,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])))
]
private theorem sl35_ok : checkNarSlice certNarTbl 6159 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 5831 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 6 1))) (DG 2 0))) (DL 0))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1389 1 0 0 0 [6,3,5,4,0,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4409 2 0 1 0 [4,7,5,6,0,1,3]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (SB (SW 106 2 0 0 0 [4,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 5836 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 105 1 0 0 0 [2,6,5]))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,2,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 754 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 404 0 1 0 0 [0,2,5]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 106 0 0 0 0 [0,4,0])) (DF 2) (DF 2) (SB (SW 106 0 0 0 0 [0,4,0])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl36_ok : checkNarSlice certNarTbl 6162 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4409 0 2 1 0 [0,1,3,2,6,7,4]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 106 0 0 0 0 [0,4,0])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1107 0 2 0 0 [0,1,3,5,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 408 2 1 0 0 [5,7,4])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 1 2 0 0 [3,5,7])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3217 0 2 1 0 [0,2,1,6,7,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 404 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 106 0 0 0 0 [0,3,0])) (DF 1) (DF 1) (SB (SW 106 0 0 0 0 [0,3,0])) (DF 1) (DF 1) (DF 1))
]
private theorem sl37_ok : checkNarSlice certNarTbl 6166 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1107 1 0 0 0 [3,5,4,0,1])) (DN (SW 408 0 2 0 0 [0,2,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 407 0 1 0 0 [0,1,3])) (DN (SW 407 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1107 1 0 0 0 [3,5,4,0,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 407 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3216 2 0 1 0 [4,7,5,6,0,2])) (DG 6 0)) (DL 4)) (BS 2 (BP 2 (DN (SW 469 0 1 0 0 [1,2,3])) (DG 6 0)) (DL 4))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 1576 2 0 0 0 [3,6,5,4,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 461 1 0 0 0 [4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 486 0 1 0 0 [1,2,4]))) (DG 5 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl38_ok : checkNarSlice certNarTbl 6170 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3381 0 2 1 0 [2,1,6,7,3,4])) (DG 4 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (SB (SW 30 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4406 2 0 1 0 [4,7,5,6,0,1,3])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 753 2 1 0 0 [4,7,6,3])) (DG 3 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 751 2 1 0 0 [4,7,6,3])) (DG 3 1)) (DG 3 0)) (DG 2 0))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 99 2 0 0 0 [3,2,6])) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [4,5,1])) (DN (SW 392 0 2 0 0 [0,3,7]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 392 1 0 0 0 [4,5,1])) (DN (SW 392 0 2 0 0 [0,3,7]))) (BP 2 (DG 7 0) (DG 7 0)))) (DL 4)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 6174 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1091 0 1 0 0 [0,1,2,3,4])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 49 1 0 0 0 [3,5])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4)) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 742 0 1 0 0 [0,1,3,4])) (DN (SW 392 0 2 0 0 [0,2,7]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,1,5])) (DN (SW 392 0 1 0 0 [0,1,5]))) (BP 2 (DG 7 0) (DG 7 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4396 0 1 2 0 [0,1,3,4,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3208 0 1 2 0 [0,1,3,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 105 2 0 0 0 [3,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl40_ok : checkNarSlice certNarTbl 6177 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1256 0 2 0 0 [0,3,1,2,4,5])) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4396 0 1 2 0 [0,1,3,4,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [3,4,6])) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 4399 0 1 2 0 [0,2,3,4,5,6,7])) (DN (SW 3210 0 1 2 0 [0,2,3,4,5,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 5 1))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 4) (SB (SW 105 1 0 0 0 [6,2,3])) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 105 1 0 0 0 [6,2,3])) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4399 0 1 2 0 [0,2,3,4,5,6,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 5 1))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 105 1 0 0 0 [6,2,3])) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl41_ok : checkNarSlice certNarTbl 6180 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5919 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DL 4)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 754 0 1 0 0 [0,1,2,4])) (DG 7 0)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 404 0 1 0 0 [0,2,5])) (DN (SW 404 0 1 0 0 [0,2,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 404 2 1 0 0 [6,7,5])) (DN (SW 486 1 0 0 0 [5,4,1]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 30 0 0 0 0 [4,0])) (DF 2) (DF 2) (SB (SW 30 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3217 0 2 1 0 [0,2,1,6,7,3])) (DG 5 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 404 0 1 0 0 [0,1,4])) (DN (SW 404 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 404 2 1 0 0 [6,7,4])) (DN (SW 411 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 30 0 0 0 0 [3,0])) (DF 1) (DF 1) (SB (SW 30 0 0 0 0 [3,0])) (DF 1) (DF 1) (DF 1))
]
private theorem sl42_ok : checkNarSlice certNarTbl 6184 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5971 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 1))) (BS 2 (DG 3 0) (DG 6 0)))) (DG 1 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5971 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (DG 6 0)))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5971 0 2 1 0 [0,1,3,2,5,7,6,4])))) (BS 2 (DG 3 0) (DG 6 1)))) (DG 1 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4482 0 2 1 0 [0,1,3,2,7,6,5])) (DG 6 1)) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5])) (DG 6 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4481 0 2 1 0 [0,1,3,2,7,6,5])) (DG 6 0)) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl43_ok : checkNarSlice certNarTbl 6187 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4482 0 2 1 0 [0,1,3,2,7,6,5]))) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4481 0 2 1 0 [0,1,3,2,7,6,5]))) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5971 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5])) (DG 6 1)) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5])) (DG 6 0)) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl44_ok : checkNarSlice certNarTbl 6192 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5]))) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5]))) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5971 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 1))) (BS 2 (DG 3 0) (DG 6 0))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 105 0 0 0 0 [7,0,1])) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5971 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (DG 6 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 6197 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4482 0 2 1 0 [0,1,3,2,7,6,5])) (DG 6 1)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5])) (DG 6 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4481 0 2 1 0 [0,1,3,2,7,6,5])) (DG 6 0)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4482 0 2 1 0 [0,1,3,2,7,6,5]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4481 0 2 1 0 [0,1,3,2,7,6,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 6201 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5971 0 1 2 0 [0,1,2,3,4,5,6,7]))))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5])) (DG 6 1)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5])) (DG 6 0)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5966 0 2 1 0 [0,1,3,2,7,4,6,5]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5964 0 2 1 0 [0,1,3,2,7,6,4,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 6205 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 4) (DN (SW 6175 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 126 2 0 0 0 [2,3,6])) (DF 1) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 4563 0 1 2 0 [0,1,3,4,5,6,7]))) (DG 3 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 126 2 0 0 0 [2,3,6])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6163 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 106 2 0 0 0 [4,3,4])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6166 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 106 0 0 0 0 [0,4,0])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6167 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 6210 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6174 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 2 2 0 0 0 [4,5])) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3300 2 0 1 0 [5,7,6,0,2,4])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4556 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 5 0))) (DL 4)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6170 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 6 0))) (DL 3)) (DR 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6171 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 6 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1))
]
private theorem sl49_ok : checkNarSlice certNarTbl 6215 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1132 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 125 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1132 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 125 0 0 0 0 [4,0,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 779 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 125 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 779 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 125 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 4633 2 0 1 0 [7,5,6,2,0,1,3])) (DG 2 1))) (DG 3 0))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 3 0)))))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 179 2 0 0 0 [3,6,5])) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 1350 0 1 0 0 [5,0,1,6,3,4])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))
]
private theorem sl50_ok : checkNarSlice certNarTbl 6220 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 4635 1 0 2 0 [4,3,5,1,0,2,7])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 179 1 0 0 0 [6,4,5])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (SB (SW 179 2 0 0 0 [4,6,5])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0))))) (SB (SW 1804 0 1 0 0 [6,0,2,1,7,3,5])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1110 0 1 0 0 [6,0,2,1,7]))) (SB (SW 1804 0 2 0 0 [3,0,1,2,4,5,6])) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1110 0 2 0 0 [3,0,1,2,4]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3309 1 2 0 0 [4,5,3,7,6,0]))) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6269 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1086 0 1 0 0 [5,0,2,1,6])) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 6225 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6245 1 0 2 0 [4,3,5,1,0,2,6,7]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1462 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 460 2 1 0 0 [7,6,4])) (DN (SW 485 1 0 0 0 [4,3,1])))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 5) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6270 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 179 1 0 0 0 [6,4,5])) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 179 2 0 0 0 [4,6,5])) (DG 2 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 6229 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6225 1 0 2 0 [4,3,5,1,0,2,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6270 1 0 2 0 [4,3,5,1,0,2,6,7])) (DG 2 1)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 179 0 0 0 0 [6,0,2])) (DN (SW 179 0 0 0 0 [6,0,2]))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 179 2 0 0 0 [1,6,5])) (DR 1))) (BS 2 (DL 1) (BP 2 (DN (SW 179 2 0 0 0 [1,6,5])) (DR 1)))) (BP 1 (DG 3 0) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4593 1 0 2 0 [4,3,5,1,0,2,6]))))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4618 1 2 0 0 [4,5,3,7,6,1,0]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3334 1 2 0 0 [4,5,3,7,6,0])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 6232 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4597 1 0 2 0 [4,3,5,1,0,7,6])))))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3325 1 2 0 0 [4,5,3,7,6,0])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 55 0 0 0 0 [6,0])) (DF 2) (DF 7) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 55 0 0 0 0 [3,0])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3326 1 2 0 0 [4,5,3,7,6,0])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 55 0 0 0 0 [6,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 55 0 0 0 0 [3,0])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3329 2 1 0 0 [7,6,5,4,3,0])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 55 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))
]
private theorem sl54_ok : checkNarSlice certNarTbl 6236 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6226 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 2) (DF 2) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1804 0 1 0 0 [6,0,2,1,7,3,5])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1804 0 2 0 0 [3,0,1,2,4,5,6])) (DR 4)) (DG 2 0)) (DG 1 0)) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6227 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (BP 2 (DG 7 0) (DG 5 1))) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DG 5 1))) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 5) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 782 0 1 0 0 [0,1,3,4])) (DN (SW 463 1 2 0 0 [4,5,6]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 463 1 0 0 0 [4,3,1])) (DN (SW 463 1 0 0 0 [4,3,1]))))) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 5) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl55_ok : checkNarSlice certNarTbl 6240 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 466 0 2 0 0 [0,2,5]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 687 0 1 0 0 [5,0,6,3])) (DF 2) (DF 2) (SB (SW 49 0 0 0 0 [5,0])) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3367 0 1 2 0 [1,2,3,5,6,7]))) (BP 2 (DG 2 1) (DN (SW 3366 0 1 2 0 [1,2,3,5,6,7])))) (BS 2 (DG 5 0) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 49 0 0 0 0 [6,0])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3308 0 2 1 0 [0,2,1,7,6,3])) (DG 5 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 461 0 1 0 0 [0,1,4])) (DN (SW 461 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 461 2 1 0 0 [7,6,4])) (DN (SW 486 1 0 0 0 [4,3,0]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 1061 0 2 0 0 [3,0,2,4,6])) (DF 1) (DF 1) (SB (SW 46 0 0 0 0 [3,0])) (DF 1) (DF 1) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 6243 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3381 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (SB (SW 46 0 0 0 0 [3,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 0 2 0 0 [0,2,5])) (DN (SW 469 0 2 0 0 [0,2,7]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 594 0 1 0 0 [5,0,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4605 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 266 1 0 0 0 [6,5,1])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3316 2 1 0 0 [7,6,5,3,2,0]))) (BP 2 (DG 2 1) (DN (SW 3313 2 1 0 0 [7,6,5,4,3,0])))) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [5,0])) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 6246 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 3332 2 0 1 0 [7,5,6,2,1,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3358 2 0 1 0 [5,6,2,1,4,3]))) (DG 2 0)))) (DG 0 0)))) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 49 0 0 0 0 [3,0]))) (DG 2 0)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 0 0))))) (DF 1)) (DF 4) (DF 2) (DF 7) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3332 2 0 1 0 [7,5,6,2,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3375 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)))) (DG 0 0)))) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 3419 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (DG 2 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 6 0) (DG 4 0)) (DL 1)))) (DF 0)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7))
]
private theorem sl58_ok : checkNarSlice certNarTbl 6250 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)))) (DG 0 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1131 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0)))) (DG 0 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1256 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DN (SW 2548 0 1 2 0 [0,1,2,4,7]))))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 59 2 0 0 0 [5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [3,0]))) (DF 7) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (SB (SW 59 2 0 0 0 [4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3308 0 2 1 0 [0,2,1,7,6,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 461 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1003 0 2 0 0 [3,0,2,4,6])) (DF 1) (DF 1) (SB (SW 976 0 2 0 0 [3,0,2,4,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 6253 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4592 0 1 2 0 [0,1,2,3,4,5,7])))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6228 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4592 0 1 2 0 [0,1,2,3,4,5,7])))) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6231 0 1 2 0 [0,1,2,3,4,5,6,7]))))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4602 0 1 2 0 [0,1,2,3,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4595 0 1 2 0 [0,1,2,3,4,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,3,4,1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl60_ok : checkNarSlice certNarTbl 6257 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DN (SW 2565 0 1 2 0 [0,1,2,4,7]))))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 56 0 0 0 0 [6,0])) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (SB (SW 90 0 0 0 0 [3,1,0])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 90 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2560 0 1 2 0 [0,1,2,3,7])) (DG 7 0))) (DG 3 0)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 176 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 44 1 0 0 0 [0,2])) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 176 2 0 0 0 [3,5,6])) (DF 1) (DF 1) (DF 3)) (DF 2) (SB (SW 904 1 0 0 0 [6,3,5,2,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 2561 0 1 2 0 [0,1,2,3,7])) (DG 7 0)))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 176 2 0 0 0 [3,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 176 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1076 0 1 0 0 [5,2,0,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))
]
private theorem sl61_ok : checkNarSlice certNarTbl 6262 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3322 0 1 2 0 [0,1,2,4,5,7])) (DG 7 0))) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 176 1 0 0 0 [6,5,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,2,4,1,1,5])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 176 2 0 0 0 [4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3323 0 1 2 0 [0,1,2,3,4,7])))) (DG 3 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 476 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4613 0 1 2 0 [0,1,2,3,4,5,7])) (DG 7 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 1774 1 2 0 0 [0,0,2,4,1,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3338 0 1 2 0 [0,1,2,3,4,7])))) (DG 3 0)))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 3 0)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl62_ok : checkNarSlice certNarTbl 6265 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 4631 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 179 2 0 0 0 [3,6,5])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1086 0 1 0 0 [5,0,2,1,6])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 4632 0 1 2 0 [0,1,2,3,4,5,7])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DG 0 0)))) (DF 2) (SB (SW 179 1 0 0 0 [6,4,5])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 179 2 0 0 0 [4,6,5])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7239 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 1586 0 2 0 0 [0,4,1,2,3,6,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 6269 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 7432 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 7) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 4) (SB (SW 88 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7459 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 88 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7376 1 0 2 0 [3,4,5,0,2,1,6,7,8])) (DG 8 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 6) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 84 1 0 0 0 [3,6,5])) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 24 0 0 0 0 [3,1])) (DF 2) (DF 2) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7321 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DG 5 1)) (DG 5 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 6272 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 7434 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 4) (SB (SW 88 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5252 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 179 1 0 0 0 [6,4,5])) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl65_ok : checkNarSlice certNarTbl 6276 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7671 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 6 0)) (DR 4)) (DL 4)) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DN (SW 842 0 1 0 0 [0,7,2,4,6])) (DR 4)) (DL 4)) (DG 1 0))))) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DN (SW 1192 0 2 0 0 [0,4,1,2,3,5])) (DR 5)) (DL 5)) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3))) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1348 1 2 0 0 [0,2,3,4,1,6])) (DG 4 1)) (DG 4 0)) (DR 2)) (DL 2))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 122 1 0 0 0 [0,1,3])) (DR 1)) (DL 1)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 2 (BP 2 (DN (SW 22 2 0 0 0 [0,1])) (DR 1)) (DL 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 6278 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7301 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7312 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7313 2 1 0 0 [5,8,7,6,3,4,0,2,1])) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 7349 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1)) (BP 2 (DN (SW 2634 2 0 1 0 [5,8,6,7,0,1])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (BP 2 (DG 4 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (SB (SW 86 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1676 0 1 0 0 [5,0,2,1,6,3,4])) (DN (SW 869 0 1 0 0 [5,0,6,3,4]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 869 1 0 0 0 [6,3,5,0,2])) (DN (SW 688 0 1 0 0 [0,2,1,4]))) (DL 6))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 1211 0 2 0 0 [0,1,2,4,3,6])) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1181 1 2 0 0 [2,0,3,4,1,5])) (DF 0) (DF 2) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 6279 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7435 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5301 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5301 1 0 2 0 [3,4,5,0,1,2,8,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4081 0 1 2 0 [0,1,2,4,5,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 8) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 7) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4681 2 0 1 0 [6,7,8,0,2,1,5,4])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 109 0 0 0 0 [0,6,6])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 6280 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7243 2 0 1 0 [6,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7253 2 1 0 0 [6,8,7,2,5,4,3,0,1]))) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 5) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 1679 0 2 0 0 [2,0,1,4,3,5,6]))) (DL 3)) (BS 2 (BP 2 (DR 3) (DN (SW 607 0 2 0 0 [2,1,3,5]))) (DL 3))) (DL 2)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 670 2 1 0 0 [5,6,7,2])) (DF 0) (DF 1) (DF 0)) (SB (SW 1181 0 1 0 0 [0,6,1,2,7,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 300 2 0 0 0 [5,8,6])) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 300 2 0 0 0 [5,8,6])) (DG 2 1)) (BP 2 (DN (SW 3579 2 0 1 0 [5,8,6,7,0,2,1])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (BP 2 (DG 4 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 4 0)) (BS 2 (DG 2 0) (BP 2 (DG 4 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (SB (SW 462 0 2 0 0 [1,2,5])) (DF 4) (DF 1) (DF 1) (SB (SW 92 2 0 0 0 [4,3,7])) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 795 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl69_ok : checkNarSlice certNarTbl 6282 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6592 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 4785 2 0 1 0 [6,7,8,0,2,1,5,4]))) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))))))) (DF 5) (DF 2) (SB (SW 86 0 0 0 0 [0,6,2])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1910 0 1 0 0 [0,6,2,1,3,7,4,5]))) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (DF 5) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 6284 sl70 = true := rfl

private def st_6285 : NState := [(NF [0] [] [] [] 1 1),(NF [0,1,0] [[0],[0]] [] [] 7 1),(NF [0,2,0] [[0,1],[0]] [] [] 7 1),(NF [1] [] [] [] 7 1),(NF [1,0,1] [[0],[0]] [] [] 7 1),(NF [1,2,1] [[0,1],[0]] [] [] 7 1),(NF [2] [] [] [] 2 1),(NF [2,0,2] [[0],[0,1]] [] [] 6 7),(NF [2,1,2] [[0],[0,1]] [] [] 6 7)]
private def t2 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4779 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 6606 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6506 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6608 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6506 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6615 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5])))))))))
private theorem t2_ok : checkNarTree certNarTbl st_6285 3 t2 = true := rfl
private def t1 : NarTree := FR 1 t2 (DF 1) (SB (SW 1598 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,6])) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1)
private theorem t1_ok : checkNarTree certNarTbl st_6285 1 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 0 t1 (DF 0) (SB (SW 1598 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,3,4,1,7])) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)
private theorem t0_ok : checkNarTree certNarTbl st_6285 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_6285_ok : ∃ st tr, certNarTbl.get 6285 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6285) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7273 2 0 1 0 [6,7,8,0,2,1,3,5,4]))) (BP 2 (DG 2 1) (DN (SW 4658 2 0 1 0 [6,7,8,0,2,1,5,4])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (SB (SW 1054 0 1 0 0 [6,2,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 344 0 1 0 0 [6,1,7])) (DG 1 1)) (DL 7)) (BS 1 (DG 1 0) (DL 7))) (DL 6)))) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 8) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 7) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7439 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3982 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7267 1 2 0 0 [3,5,4,6,8,7,0,1,2]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 2 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 2 2 0 0 0 [5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 6286 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7445 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 2 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 1134 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 301 1 2 0 0 [3,5,8])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 1367 0 2 0 0 [3,3,1,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 300 1 0 0 0 [2,4,3]))) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (SB (SW 87 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl72_ok : checkNarSlice certNarTbl 6289 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 300 1 0 0 0 [2,4,3])) (DN (SW 300 1 0 0 0 [2,4,3]))) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3579 1 2 0 0 [2,4,5,3,6,8,7]))) (DG 5 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (SB (SW 1874 0 1 0 0 [0,6,1,2,7,3,4,5])) (DF 5) (DF 5) (DF 6) (SB (SW 92 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 5)) (DF 1) (SB (SW 1590 0 2 0 0 [0,2,1,4,3,5,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3002 2 0 1 0 [6,7,8,0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3587 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2407 2 0 1 0 [6,7,8,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6628 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 1) (SB (SW 1758 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 510 2 0 0 0 [7,6,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1562 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (TR (D (BS 2 (BP 2 (DN (SW 105 2 0 0 0 [1,0,3])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl73_ok : checkNarSlice certNarTbl 6292 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 0 2 1 0 [2,4,5])) (DG 2 1)) (BP 2 (DN (SW 2240 0 2 1 0 [2,7,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6630 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 4781 2 1 0 0 [6,8,7,3,5,4,0,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2240 2 0 1 0 [7,2,5,4])) (DG 2 1)) (BP 2 (DN (SW 2073 0 2 1 0 [2,1,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4781 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,4,5,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1605 1 0 0 0 [7,7,5,4,6,1,2])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1595 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 298 0 2 0 0 [3,2,4])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1605 1 2 0 0 [0,0,3,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 0) (TR (D (BS 2 (BP 2 (DN (SW 126 2 0 0 0 [1,0,3])) (DR 0)) (BP 2 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 2) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 6294 sl74 = true := rfl

private def st_6295 : NState := [(NF [0] [] [] [] 1 1),(NF [0,1,0] [[0,1],[0]] [] [] 7 1),(NF [0,2,0] [[0,1],[0]] [] [] 7 1),(NF [1] [] [] [] 2 1),(NF [1,0,1] [[0],[0,1]] [] [] 6 1),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 1),(NF [2] [] [] [] 2 1),(NF [2,0,2] [[0],[0,1]] [] [] 6 1),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 1)]
private def t5 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4779 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 6608 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6506 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6608 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6615 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6615 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1594 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)))))))
private theorem t5_ok : checkNarTree certNarTbl st_6295 3 t5 = true := rfl
private def t4 : NarTree := FR 1 t5 (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,7,6,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))
private theorem t4_ok : checkNarTree certNarTbl st_6295 1 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private def t3 : NarTree := FR 0 t4 (DF 0) (SB (SW 1577 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,4,1,7])) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0)
private theorem t3_ok : checkNarTree certNarTbl st_6295 0 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private theorem st_6295_ok : ∃ st tr, certNarTbl.get 6295 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_6295) (tr := t3) rfl (checkNarRoot_of rfl t3_ok)

private def sl75 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3380 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 4780 1 2 0 0 [3,5,4,6,8,7,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DG 4 1) (DN (SW 1090 1 2 0 0 [0,3,4,1,7]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (SB (SW 340 1 2 0 0 [0,4,1])) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1559 0 1 0 0 [6,2,1,7,4,5]))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1559 0 2 0 0 [3,1,2,4,6,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4780 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1559 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1560 0 2 0 0 [3,1,2,4,6,7]))) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,6,7,0,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 7) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 6296 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6302 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1745 1 2 0 0 [0,2,3,4,1,5,7])) (DF 0) (DF 0) (SB (SW 1055 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3564 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3378 1 2 0 0 [5,4,8,7,1,2])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1686 1 2 0 0 [2,0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1055 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7442 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5462 1 2 0 0 [3,5,4,6,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (SB (SW 1483 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1783 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1783 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 6298 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7443 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3949 0 1 2 0 [0,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3949 2 1 0 0 [6,3,5,4,0,2,1])) (DG 2 1)) (BP 2 (DN (SW 3000 0 1 2 0 [0,1,2,3,4,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1783 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1419 1 0 0 0 [3,7,5,4,0,6])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1419 1 2 0 0 [2,0,3,4,5,1])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1565 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1))
]
private theorem sl77_ok : checkNarSlice certNarTbl 6301 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5229 1 0 2 0 [3,4,5,0,1,2,6,8])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7469 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 26 1 0 0 0 [3,7]))) (BP 1 (DG 1 1) (DN (SW 769 1 0 0 0 [7,4,6,2])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 26 1 0 0 0 [2,0])) (DR 1)) (DG 4 0))) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 769 1 2 0 0 [0,4,1,6])) (DR 1)) (DG 4 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl78_ok : checkNarSlice certNarTbl 6302 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7444 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3575 2 0 1 0 [6,7,8,0,2,1,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3575 1 0 2 0 [3,4,5,0,1,2,6])) (DG 2 1)) (BP 2 (DN (SW 2269 1 2 0 0 [3,5,4,6,0])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3575 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 2269 0 2 1 0 [0,2,1,6,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2269 0 1 2 0 [0,1,2,3,6])) (DG 2 1)) (BP 2 (DN (SW 3449 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1565 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1565 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1585 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1565 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 6303 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 659 0 2 0 0 [0,2,6,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 242 1 2 0 0 [3,5,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 242 0 2 0 0 [0,2,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 242 0 2 0 0 [0,2,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (SB (SW 1565 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1565 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 7 0) (DR 1)) (BP 2 (DG 5 0) (DR 1))))) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 659 0 2 0 0 [0,2,6,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 242 1 2 0 0 [3,5,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 242 0 2 0 0 [0,2,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 242 0 2 0 0 [0,2,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (SB (SW 1565 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1565 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 7 0) (DR 1)) (BP 2 (DG 5 0) (DR 1))))) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl80_ok : checkNarSlice certNarTbl 6304 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 3465 0 2 1 0 [0,1,3,2,8,5,6]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1602 0 1 0 0 [0,7,1,3,2,4,5]))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 3464 0 2 1 0 [0,1,3,2,7,8,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1602 0 1 0 0 [0,6,1,3,2,4,5]))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6278 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 39 0 0 0 0 [7,1])) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 39 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6278 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 39 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 6306 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6278 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 39 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3467 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DG 2 0))))) (SB (SW 1604 0 1 0 0 [0,7,1,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1603 0 2 0 0 [0,4,1,2,3,5,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5119 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1349 0 1 0 0 [0,6,1,2,7,5]))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)))))) (DF 3) (DF 3) (DF 3)) (SB (SW 91 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 931 2 1 0 0 [1,6,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 2559 2 1 0 0 [8,7,6,3,1]))) (DG 4 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 807 0 1 0 0 [0,5,2,4,3])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5))
]
private theorem sl82_ok : checkNarSlice certNarTbl 6310 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5236 1 0 2 0 [4,5,6,2,1,3,7,8]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0))))) (SB (SW 2 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 692 1 2 0 0 [2,0,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7419 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 693 1 2 0 0 [2,0,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 5238 1 2 0 0 [3,4,5,7,8,6,2,1]))) (DG 6 1)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 6 0)) (DG 6 1)) (DR 3)) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1040 1 2 0 0 [1,0,2,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3926 1 2 0 0 [3,4,5,7,8,6,1]))) (DG 4 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2)) (SB (SW 3 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl83_ok : checkNarSlice certNarTbl 6314 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2138 0 1 2 0 [0,3,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7652 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 2) (SB (SW 1917 1 0 0 0 [7,7,5,4,0,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 1) (SB (SW 1199 0 2 0 0 [3,3,1,2,4,7])) (DF 1) (DF 5) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7278 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7655 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1759 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1759 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 392 1 2 0 0 [0,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 287 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3366 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 1022 2 1 0 0 [1,5,7,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl84_ok : checkNarSlice certNarTbl 6318 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5160 0 2 1 0 [0,2,6,7,8,3,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7656 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 1759 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6303 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 4661 0 2 1 0 [0,2,1,6,8,7,4,5]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 6304 2 0 1 0 [6,7,8,0,2,1,5,3,4]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DN (SW 1565 0 1 0 0 [6,2,1,7,3,5]))))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl85_ok : checkNarSlice certNarTbl 6321 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 3443 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0))))))) (SB (SW 1561 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 6) (DN (SW 3435 0 2 1 0 [2,1,7,8,4,5]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DR 6) (DN (SW 3435 0 2 1 0 [2,1,7,8,3,5]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3443 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))))))) (SB (SW 1561 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 3443 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0))))))) (SB (SW 1561 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 6325 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3887 0 2 1 0 [0,2,1,6,8,3,4]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (SB (SW 91 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 91 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 803 0 2 0 0 [0,3,2,5,4])) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6303 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DR 5) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 6304 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 1565 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl87_ok : checkNarSlice certNarTbl 6330 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7233 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7244 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 7) (DF 2) (DF 7) (DF 2) (SB (SW 1180 1 0 0 0 [3,7,5,4,0,2])) (DF 2) (DF 2) (DF 7)) (SB (SW 1616 1 2 0 0 [2,0,4,3,5,6,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7 1 0 0 0 [0,4])) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7234 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)) (SB (SW 1879 1 2 0 0 [2,0,4,3,5,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7 1 0 0 0 [0,4])) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7244 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 1619 1 2 0 0 [2,0,4,3,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7 1 0 0 0 [0,4])) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3))
]
private theorem sl88_ok : checkNarSlice certNarTbl 6333 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7238 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (SB (SW 1180 1 0 0 0 [3,7,5,4,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 1621 1 2 0 0 [2,0,4,3,5,6,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7239 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 88 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 1880 1 2 0 0 [2,0,4,3,5,6,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7240 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 88 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 1881 1 2 0 0 [2,0,4,3,5,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3))
]
private theorem sl89_ok : checkNarSlice certNarTbl 6336 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7243 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7253 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1679 1 0 0 0 [6,3,4,0,5,1,2])) (DN (SW 607 1 0 0 0 [6,4,5,1]))) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 670 0 2 0 0 [0,1,2,6])) (DF 1) (DF 1) (DF 3)) (SB (SW 1181 1 2 0 0 [2,0,3,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7242 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 868 0 1 0 0 [5,0,6,4,3])) (DG 3 0)) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)) (SB (SW 814 2 1 0 0 [4,1,5,6,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7235 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7237 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (SB (SW 1617 1 2 0 0 [1,0,3,2,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 1621 1 0 0 0 [2,7,4,5,3,0,6])) (DF 6) (DF 7) (DF 6)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1) (DF 1) (DF 2))
]
private theorem sl90_ok : checkNarSlice certNarTbl 6339 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7236 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (SB (SW 1618 1 2 0 0 [1,0,3,2,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7237 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (SB (SW 1620 1 2 0 0 [1,0,3,2,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 7) (DF 6)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7247 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (SB (SW 1178 1 2 0 0 [1,0,3,2,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0)) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 88 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7248 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0))))) (SB (SW 1178 1 2 0 0 [1,0,3,2,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 88 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1) (DF 1) (DF 2))
]
private theorem sl91_ok : checkNarSlice certNarTbl 6342 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7253 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 992 1 0 0 0 [6,4,0,5,1])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7249 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1748 0 1 0 0 [0,5,2,1,3,6,4]))) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (SB (SW 670 0 2 0 0 [0,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 804 1 2 0 0 [2,0,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5148 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,1,7,5]))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 931 2 1 0 0 [1,7,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 91 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl92_ok : checkNarSlice certNarTbl 6346 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5153 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 815 1 2 0 0 [2,0,3,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 84 2 0 0 0 [5,4,6])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7251 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 815 1 2 0 0 [2,0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 0 2 0 0 [0,3,2,4,5])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5152 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 170 2 0 0 0 [4,3,6])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 805 0 1 0 0 [0,6,1,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl93_ok : checkNarSlice certNarTbl 6349 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7255 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7258 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1677 2 0 0 0 [3,4,6,5,0,2,1])) (DN (SW 597 2 0 0 0 [3,6,5,2]))) (DL 3))) (DL 2)))) (DF 1) (DF 1) (DF 1)) (SB (SW 1211 2 1 0 0 [5,6,7,1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (SB (SW 804 0 1 0 0 [0,6,1,2,5])) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5154 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 814 1 2 0 0 [1,0,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 88 2 0 0 0 [4,3,6])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7256 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 868 0 2 0 0 [2,0,3,5,6])) (DG 6 0)) (DL 3))) (DL 2)))) (DF 1) (DF 1) (DF 1)) (SB (SW 814 1 2 0 0 [1,0,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 6) (DF 8) (DF 5) (DF 5) (DF 5))
]
private theorem sl94_ok : checkNarSlice certNarTbl 6352 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7258 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 597 2 0 0 0 [3,6,5,2])) (DR 3)) (DL 3))) (DL 2)))) (DF 1) (DF 1) (DF 1)) (SB (SW 597 1 2 0 0 [0,2,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5153 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 688 1 2 0 0 [0,2,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 84 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 84 2 0 0 0 [4,3,6])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7257 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 870 0 2 0 0 [2,0,3,5,6])) (DR 3)) (DL 3))) (DL 2)))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 1 2 0 0 [0,2,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 84 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 5))
]
private theorem sl95_ok : checkNarSlice certNarTbl 6355 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7391 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5216 1 0 2 0 [3,4,5,1,2,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1582 1 0 0 0 [7,5,4,6,1,2])) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 769 0 1 0 0 [6,1,7,5])) (DG 1 1)) (DG 1 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1582 2 0 0 0 [4,7,6,3,2,1])) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 769 0 2 0 0 [3,2,4,7])) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1674 1 2 0 0 [2,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5157 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 4 0)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 51 2 0 0 0 [3,5])) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 172 1 0 0 0 [3,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5156 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1))) (DG 4 0)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 170 2 0 0 0 [4,3,6])) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 1157 0 1 0 0 [0,6,1,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl96_ok : checkNarSlice certNarTbl 6358 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2042 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6296 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (SB (SW 349 1 2 0 0 [0,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 341 1 2 0 0 [0,4,6])) (DG 4 1)) (DL 1)) (BS 2 (DG 4 0) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7267 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2 2 0 0 0 [5,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7420 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 693 1 2 0 0 [2,0,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl97_ok : checkNarSlice certNarTbl 6361 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4660 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 2 0))) (DG 1 0))))) (SB (SW 348 1 2 0 0 [0,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 873 1 2 0 0 [2,0,3,4,1]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (SB (SW 1605 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1605 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6297 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1559 0 1 0 0 [6,2,1,7,4,5])) (DG 5 0)) (DG 1 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7420 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1367 1 2 0 0 [0,0,3,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 335 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl98_ok : checkNarSlice certNarTbl 6364 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7441 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7266 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1583 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7468 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 1584 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 6367 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2373 1 0 2 0 [3,4,5,0,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 1584 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7272 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 3 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7270 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 84 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl100_ok : checkNarSlice certNarTbl 6370 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7271 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1086 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 1 2 0 0 [4,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1483 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7293 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1807 2 1 0 0 [1,6,5,0,4,3,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 6373 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3906 0 1 2 0 [0,1,2,3,4,5,7])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 4)) (DG 2 0)) (DR 0)))) (DF 7) (SB (SW 44 0 0 0 0 [0,3])) (DF 7) (DF 7) (SB (SW 828 0 1 0 0 [0,3,2,4,6])) (DF 7) (DF 7) (DF 7)) (DF 4) (SB (SW 6 2 0 0 0 [4,5])) (DF 4) (DF 4) (SB (SW 80 2 0 0 0 [5,4,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 6 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3907 0 2 1 0 [0,1,3,2,7,8,5])) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 4)) (DG 2 0)) (DR 0)))) (DF 8) (SB (SW 6 0 0 0 0 [7,0])) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 8) (DF 8) (DF 8)) (DF 4) (SB (SW 44 0 0 0 0 [0,2])) (DF 4) (DF 4) (SB (SW 533 0 2 0 0 [0,2,4,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 6 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 6376 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3907 0 1 2 0 [0,1,2,3,4,5,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 8) (SB (SW 6 0 0 0 0 [7,0])) (DF 8) (DF 8) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 8) (DF 8) (DF 8)) (DF 5) (SB (SW 6 0 0 0 0 [4,0])) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [0,4,2])) (DF 5) (DF 5) (DF 5)) (DF 0) (SB (SW 10 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 1263 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5162 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 4)) (DG 2 0)) (DR 0)))) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 237 0 2 0 0 [0,2,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5162 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [0,4,2])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 906 1 2 0 0 [0,3,1,5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 6378 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5161 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (SB (SW 533 0 1 0 0 [0,3,6,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6)) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [0,4,2])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 163 2 0 0 0 [4,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5163 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [0,4,2])) (DF 5) (DF 5) (DF 5)) (SB (SW 82 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 906 1 2 0 0 [0,3,1,4,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3908 0 1 2 0 [0,1,2,3,5,6,7])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 3)) (DG 2 0)) (DR 0)))) (DF 6) (SB (SW 6 0 0 0 0 [6,0])) (DF 6) (DF 6) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 6) (DF 6) (DF 6)) (DF 3) (SB (SW 6 2 0 0 0 [3,4])) (DF 3) (DF 3) (SB (SW 80 2 0 0 0 [4,3,6])) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 6 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 6381 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2880 1 2 0 0 [3,5,6,8,7,0]))) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 3)) (DG 2 0)) (DR 0)))) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 237 0 2 0 0 [0,2,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 2852 2 0 1 0 [5,8,6,7,1,4]))) (DG 6 1)) (DR 3)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 3)) (DG 2 0)) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1028 0 2 0 0 [0,2,3,4,5])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 80 0 0 0 0 [0,5,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5165 0 1 2 0 [0,1,2,3,4,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 8)) (SB (SW 237 0 2 0 0 [0,2,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 6384 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7297 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 82 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 8)) (SB (SW 82 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1077 1 2 0 0 [0,2,3,4,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 3 1) (DN (SW 5167 0 1 2 0 [0,1,2,3,4,5,6,8]))))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 6387 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 0 1 0 0 [0,2,4])) (DG 3 1)) (BP 2 (DN (SW 233 2 0 0 0 [7,8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 0 0 0 [4,5,2])) (DG 3 1)) (BP 2 (DN (SW 233 1 0 0 0 [4,5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,8])) (DR 7)) (BP 2 (DN (SW 4664 0 1 2 0 [0,1,2,3,4,5,7,8])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 71 0 0 0 0 [7,0,3])) (DF 3) (DF 3) (SB (SW 180 0 0 0 0 [7,0,7,1])) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 1024 1 2 0 0 [2,0,4,5,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 6389 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 295 2 0 0 0 [7,0,3])) (DG 3 1)) (BP 2 (DN (SW 2081 0 2 1 0 [3,2,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 295 2 0 0 0 [7,0,3])) (DG 3 1)) (BP 2 (DN (SW 233 1 0 0 0 [4,5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 4665 0 1 2 0 [0,1,2,3,4,5,7,8])) (DR 7)) (BP 2 (DN (SW 5423 0 1 2 0 [0,1,2,3,4,5,6,7])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 1602 0 1 0 0 [0,7,1,3,2,4,5])) (DR 4))) (DR 0))))) (DF 3) (DF 7) (DF 3)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl108_ok : checkNarSlice certNarTbl 6390 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 295 2 0 0 0 [6,0,3])) (DG 3 1)) (BP 2 (DN (SW 2091 2 0 1 0 [7,8,2])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 295 2 0 0 0 [6,0,3])) (DG 3 1)) (BP 2 (DN (SW 233 1 0 0 0 [4,5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DR 6)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DR 6))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 4665 0 1 2 0 [0,1,2,3,4,5,6,7])) (DR 6)) (BP 2 (DN (SW 4096 0 1 2 0 [0,1,2,3,6,7,8])) (DR 6))) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1602 0 1 0 0 [0,6,1,3,2,4,5])) (DR 4))) (DR 0))))) (DF 3) (DF 6) (DF 3)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl109_ok : checkNarSlice certNarTbl 6391 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 293 0 1 0 0 [0,2,3])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 230 2 1 0 0 [6,8,3])) (DR 6))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 230 2 0 0 0 [6,7,0])) (DR 6))) (DR 3))) (DR 0)))) (DF 5) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2110 2 1 0 0 [6,8,7,4])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [0,4,1]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 6392 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7301 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7312 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7313 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 7349 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2634 0 1 2 0 [0,1,2,3,4,6]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 86 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1676 1 2 0 0 [0,2,3,4,1,5,6])) (DN (SW 869 1 2 0 0 [0,2,1,5,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 869 2 1 0 0 [1,5,0,2,3])) (DN (SW 688 1 2 0 0 [0,3,4,6]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 3) (DF 3) (DF 7) (SB (SW 1211 1 0 0 0 [4,6,5,0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 1181 2 0 0 0 [6,5,7,0,4,2])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7302 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7315 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 24 2 0 0 0 [1,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 868 1 2 0 0 [0,2,1,5,6])) (DG 6 0)) (DL 1)) (BS 2 (BP 2 (DN (SW 882 2 1 0 0 [1,5,6,0,3])) (DG 6 0)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 814 0 2 0 0 [0,4,2,3,7])) (DF 2) (DF 2) (DF 2))
]
private theorem sl111_ok : checkNarSlice certNarTbl 6394 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7304 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7314 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 24 2 0 0 0 [1,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 868 1 2 0 0 [0,2,1,4,6])) (DG 6 0)) (DL 1)) (BS 2 (BP 2 (DN (SW 882 2 1 0 0 [1,4,6,0,3])) (DG 6 0)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 814 0 2 0 0 [0,4,2,3,7])) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7305 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7306 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 1452 1 2 0 0 [0,3,2,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 6396 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7312 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7349 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2634 0 1 2 0 [0,1,2,3,4,6])) (DG 6 1)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 86 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 869 1 2 0 0 [0,2,1,5,6])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 688 1 2 0 0 [0,3,4,6])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 607 0 2 0 0 [4,2,5,7])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7313 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7349 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2634 0 2 1 0 [0,1,3,2,6,8])) (DR 6)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 86 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 869 1 2 0 0 [0,2,1,4,5])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 688 2 1 0 0 [1,5,6,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 597 0 2 0 0 [4,2,3,5])) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl113_ok : checkNarSlice certNarTbl 6399 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7314 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 882 1 2 0 0 [0,2,3,1,6])) (DR 1)) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7315 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 882 1 2 0 0 [0,2,3,1,5])) (DR 1)) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5174 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7337 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 815 0 2 0 0 [0,4,2,3,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 6401 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7307 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7340 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 870 1 2 0 0 [0,2,1,5,6])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 930 1 2 0 0 [0,3,1,5,6])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 815 0 2 0 0 [0,4,2,3,6])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5174 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7336 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 688 0 2 0 0 [0,2,3,7])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 6404 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7309 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7339 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 870 1 2 0 0 [0,2,1,4,6])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [1,4,5,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 688 0 2 0 0 [0,2,3,6])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5194 0 2 1 0 [0,1,3,7,8,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 985 0 1 0 0 [0,3,4,6,5])) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7310 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 6406 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7311 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1174 0 1 0 0 [0,3,2,6,4,5])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 183 2 0 0 0 [4,1,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5178 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 1174 0 1 0 0 [0,3,2,6,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [4,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7318 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 8) (DF 6) (DF 7) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7320 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 7) (DF 6)) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl117_ok : checkNarSlice certNarTbl 6409 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7319 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5179 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1))) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 978 1 0 0 0 [7,4,6,2,1])) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0))))) (DF 5)) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 7322 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7324 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 6 1)) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 6) (DF 5))
]
private theorem sl118_ok : checkNarSlice certNarTbl 6413 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7325 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 3 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 1454 1 2 0 0 [0,1,2,3,6,4])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 4) (DF 4) (DF 5) (DF 5) (SB (SW 183 0 0 0 0 [0,5,5,1])) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7326 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 3 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 1454 1 2 0 0 [0,1,2,3,6,4])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 4) (DF 4) (DF 5) (DF 5) (SB (SW 183 0 0 0 0 [0,5,5,1])) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7327 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 3 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 183 0 0 0 0 [0,5,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5185 0 2 1 0 [0,1,3,2,8,7,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 335 1 2 0 0 [2,0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 6417 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7349 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2634 0 2 1 0 [0,1,3,2,6,8])) (DR 6)) (DG 3 0)) (BS 2 (DG 8 1) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 181 2 0 0 0 [4,4,1,5])) (DF 0) (DF 0) (SB (SW 1054 2 1 0 0 [1,5,6,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7330 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 2 2 0 0 0 [5,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7331 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 2 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 6421 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7337 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7340 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 930 1 2 0 0 [0,3,1,5,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7336 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 6424 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7339 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1367 1 2 0 0 [0,0,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5197 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1))) (DR 3)) (DG 2 0)) (DR 0)))) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7329 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2 2 0 0 0 [6,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 6427 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1360 0 1 0 0 [0,1,2,4,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 835 0 1 0 0 [0,3,2,4,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 183 2 0 0 0 [5,4,4,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1360 0 1 0 0 [0,1,2,3,3,4])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 1177 0 2 0 0 [0,2,4,3,5,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 7332 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 2 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 2 1 0 0 0 [3,6])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl123_ok : checkNarSlice certNarTbl 6430 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5184 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 836 0 1 0 0 [0,3,2,6,5])) (DF 3) (DF 3) (DF 3)) (SB (SW 3 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 3 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5186 0 2 1 0 [0,1,3,6,8,7,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 3 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 3 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 3 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7333 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 3 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 537 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 3 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 6433 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 5187 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 4 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 3 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 3 1 0 0 0 [3,6])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5190 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 837 0 1 0 0 [0,3,2,4,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 183 2 0 0 0 [5,4,4,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7334 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 537 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 6436 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7335 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1086 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7342 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 172 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 8) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 537 0 1 0 0 [0,3,2,6])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [4,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 5191 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 538 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 6439 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5192 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7345 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 6) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 84 1 0 0 0 [3,6,5])) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 172 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7346 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 183 2 0 0 0 [4,3,3,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [1,0,0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 6442 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5194 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0)) (DG 6 1)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 985 0 2 0 0 [0,2,3,5,6])) (DG 6 0)) (DG 4 1)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [1,0,0,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 946 2 0 0 0 [5,8,6,0,1])) (DG 8 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 21 2 0 0 0 [3,5])) (DG 6 0)) (DL 3)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [1,0,0,2])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 5) (SB (SW 80 0 0 0 0 [0,5,1])) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 5198 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 538 0 2 0 0 [0,2,3,5])) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 6445 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7357 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 3 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (DR 0)))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 51 2 0 0 0 [4,6])) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 183 0 0 0 0 [0,5,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5200 0 2 1 0 [0,1,3,2,7,8,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 729 0 2 0 0 [4,3,5,7])) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 3) (SB (SW 54 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7363 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 7 1)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 8 0)) (DG 7 1)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1064 2 0 0 0 [4,7,6,3,1])) (DG 7 0)) (DG 6 1)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 5) (DF 7) (DF 5) (DF 5) (DF 8) (DF 5) (DF 7) (DF 5)) (DF 0) (SB (SW 90 2 0 0 0 [4,6,5])) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 6448 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 7358 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1829 2 1 0 0 [3,6,4,5,1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 183 0 0 0 0 [0,5,5,1])) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 7359 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 183 0 0 0 0 [0,5,5,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7360 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 88 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5202 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 5) (SB (SW 51 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 51 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl130_ok : checkNarSlice certNarTbl 6451 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7361 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 88 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 179 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5203 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 179 1 0 0 0 [6,4,5])) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 179 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 172 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7364 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 3 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 4 0)) (DG 3 1)) (DR 0)))) (DF 0) (SB (SW 90 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1751 1 2 0 0 [0,1,2,3,4,5,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)) (BP 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (DF 8) (DF 6) (DF 7) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2))
]
private theorem sl131_ok : checkNarSlice certNarTbl 6455 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 714 2 1 0 0 [5,8,7,2]))) (DG 6 1))) (DG 3 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 2) (DG 3 0)) (DG 3 1)) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1003 2 1 0 0 [3,4,5,0,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 80 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 163 1 0 0 0 [2,6,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 7365 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 3 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 2) (DG 3 0)) (DG 3 1)) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1462 1 2 0 0 [0,2,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 183 0 0 0 0 [0,6,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 183 0 0 0 0 [0,2,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 999 1 2 0 0 [3,3,5,6,7])) (DR 7)))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 6) (SB (SW 82 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 6) (DF 6) (DF 7) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 82 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DG 2 1) (DN (SW 5208 0 1 2 0 [0,1,2,3,5,6,7,8])))) (DR 3))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DR 3))) (DR 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 82 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl132_ok : checkNarSlice certNarTbl 6458 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [8,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DR 6)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 809 2 1 0 0 [6,8,7,3,5])) (DR 6)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [5,1])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 530 0 2 0 0 [0,3,2,4])) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DR 6)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 140 2 0 0 0 [4,5,4])) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 140 2 0 0 0 [1,5,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 6462 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 278 1 2 0 0 [3,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 278 0 2 0 0 [0,2,8])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 278 0 2 0 0 [0,2,8])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,3,4,1,6])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl134_ok : checkNarSlice certNarTbl 6464 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2088 0 2 1 0 [2,4,6])) (DG 2 1)) (BP 2 (DN (SW 2079 0 2 1 0 [2,1,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6635 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (BP 2 (DN (SW 4789 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2021 1 0 2 0 [4,6,2])) (DG 2 1)) (BP 2 (DN (SW 2023 1 0 2 0 [4,1,2])) (DG 2 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 4788 1 0 2 0 [3,5,4,6,0,1,2,8])) (DG 2 1)) (BP 2 (DN (SW 2589 1 0 2 0 [4,6,1,2,8])) (DG 2 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 2605 0 1 2 0 [1,2,4,6,8])) (DG 2 1))))) (DR 0)))) (DF 2) (SB (SW 1199 1 0 0 0 [3,7,6,4,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1227 1 0 0 0 [3,7,6,4,0,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1645 1 2 0 0 [0,0,4,3,5,1,7])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1891 1 2 0 0 [0,0,4,3,5,1,1,7])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1162 0 2 0 0 [0,3,1,2,4,6])) (DF 1))
]
private theorem sl135_ok : checkNarSlice certNarTbl 6465 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2088 0 2 1 0 [2,4,6])) (DG 2 1)) (BP 2 (DN (SW 2079 0 2 1 0 [2,1,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6635 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (BP 2 (DN (SW 4789 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2021 1 0 2 0 [4,6,2])) (DG 2 1)) (BP 2 (DN (SW 2023 1 0 2 0 [4,1,2])) (DG 2 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 4788 1 0 2 0 [3,5,4,6,0,1,2,8])) (DG 2 1)) (BP 2 (DN (SW 2589 1 0 2 0 [4,6,1,2,8])) (DG 2 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 2605 0 1 2 0 [1,2,4,6,8])) (DG 2 1))))) (DR 0)))) (DF 2) (SB (SW 1199 1 0 0 0 [7,7,6,4,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1227 1 0 0 0 [3,7,6,4,0,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1645 1 2 0 0 [0,0,4,3,5,1,7])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1891 1 2 0 0 [0,0,4,3,5,1,1,7])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1162 0 2 0 0 [0,3,1,2,4,6])) (DF 1))
]
private theorem sl136_ok : checkNarSlice certNarTbl 6466 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2088 0 2 1 0 [2,4,5])) (DG 2 1)) (BP 2 (DN (SW 2021 1 2 0 0 [5,4,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6648 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 3369 2 1 0 0 [8,7,5,4,2,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2021 1 0 2 0 [4,5,2])) (DG 2 1)) (BP 2 (DN (SW 2023 1 0 2 0 [4,1,2])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1965 0 2 1 0 [2,1])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3369 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 2589 1 0 2 0 [4,5,1,2,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2605 0 1 2 0 [1,2,4,5,8])) (DG 2 1))))) (DR 0)))) (DF 2) (SB (SW 1514 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1228 1 0 0 0 [3,7,5,4,6,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1514 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1228 1 2 0 0 [0,0,3,4,1,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 430 0 2 0 0 [3,2,4])) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1))
]
private theorem sl137_ok : checkNarSlice certNarTbl 6467 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2088 0 2 1 0 [2,3,5])) (DG 2 1)) (BP 2 (DN (SW 2021 1 2 0 0 [5,3,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7369 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3369 2 1 0 0 [8,7,5,3,2,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2021 1 0 2 0 [3,5,2])) (DG 2 1)) (BP 2 (DN (SW 2023 1 0 2 0 [3,1,2])) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3369 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 2589 1 0 2 0 [3,5,1,2,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2605 0 1 2 0 [1,2,3,5,8])) (DG 2 1))))) (DR 0)))) (DF 2) (SB (SW 1514 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1228 1 0 0 0 [7,7,5,3,6,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1514 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1228 1 2 0 0 [0,0,2,4,1,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1))
]
private theorem sl138_ok : checkNarSlice certNarTbl 6468 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7370 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 3369 2 1 0 0 [8,7,5,3,2,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3369 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 2589 1 0 2 0 [3,5,1,2,8])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (SB (SW 1514 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1228 1 0 0 0 [7,7,5,3,6,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1514 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1228 1 2 0 0 [0,0,2,4,1,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 5210 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 4 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl139_ok : checkNarSlice certNarTbl 6469 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 295 0 1 0 0 [0,3,4])) (DG 2 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 2 0 0 [3,5,7])) (DG 2 1)) (BP 2 (DN (SW 6329 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2081 1 0 2 0 [4,5,6])) (DG 2 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 2 0 0 [3,5,7])) (DG 2 1)) (BP 2 (DN (SW 3366 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 33 0 0 0 0 [0,3])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1561 1 2 0 0 [0,3,4,1,6,5])) (DR 1))) (DR 0)))) (DF 0) (SB (SW 71 2 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1 1 0 0 0 [3,7])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2))
]
private theorem sl140_ok : checkNarSlice certNarTbl 6471 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,8])) (DG 2 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DG 2 1)) (BP 2 (DN (SW 3492 1 2 0 0 [3,5,6,4,8,0,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,8])) (DG 2 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DG 2 1)) (BP 2 (DN (SW 4096 1 2 0 0 [3,5,6,4,0,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 176 2 0 0 0 [4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 33 0 0 0 0 [0,3])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 71 1 0 0 0 [7,3,6])) (DF 2) (DF 2) (SB (SW 180 1 0 0 0 [7,3,7,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1413 1 2 0 0 [0,4,5,1,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 6472 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 5211 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 5438 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1859 1 2 0 0 [0,0,4,5,1,6,7])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 1 0 0 0 [7,3,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1410 0 2 0 0 [0,3,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 295 0 1 0 0 [0,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3587 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2156 2 0 1 0 [6,7,8,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4062 2 1 0 0 [6,8,7,5,4,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1562 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DL 1)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1758 2 0 0 0 [4,4,7,6,3,2,1])) (DF 1) (DF 1) (SB (SW 140 2 0 0 0 [4,5,4])) (DF 1) (DF 1) (DF 1))
]
private theorem sl142_ok : checkNarSlice certNarTbl 6473 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 295 0 1 0 0 [0,3,4])) (DG 2 1)) (BP 2 (DN (SW 295 0 1 0 0 [0,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6364 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (BP 2 (DN (SW 4685 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 295 2 1 0 0 [6,3,5])) (DG 2 1)) (BP 2 (DN (SW 2073 0 2 1 0 [2,1,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4685 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,4,5,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1605 1 0 0 0 [3,7,5,4,6,1,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 33 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1605 1 2 0 0 [0,0,3,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 0) (TR (D (BS 2 (BP 2 (DN (SW 126 2 0 0 0 [1,0,3])) (DR 0)) (BP 2 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 6475 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7367 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 6123 2 1 0 0 [6,8,7,5,4,3,2,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3405 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,3,5,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1490 1 0 0 0 [7,5,3,6,1,2])) (DG 1 1))) (DR 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1605 1 2 0 0 [0,0,2,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1162 2 0 0 0 [5,4,7,6,3,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl144_ok : checkNarSlice certNarTbl 6476 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,8])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,7])) (DG 6 0)) (BP 2 (DN (SW 3492 1 2 0 0 [2,4,5,3,8,0,1])) (DG 6 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,8])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,7])) (DG 6 0)) (BP 2 (DN (SW 2963 1 2 0 0 [2,4,5,8,6,0])) (DG 6 0))) (DG 1 1))) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 806 1 2 0 0 [0,0,3,4,7])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 176 2 0 0 0 [3,5,6])) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 33 0 0 0 0 [0,2])) (DR 3))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 1) (DF 1)) (DF 5) (SB (SW 71 1 0 0 0 [7,2,5])) (DF 5) (DF 5) (SB (SW 180 1 0 0 0 [7,2,7,4])) (DF 5) (DF 6) (DF 5))
]
private theorem sl145_ok : checkNarSlice certNarTbl 6477 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 2 0 1 0 [7,5,3])) (DG 5 1)) (BP 2 (DN (SW 652 0 1 0 0 [0,1,3,4])) (DG 5 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6311 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DR 6)) (BP 2 (DN (SW 4454 2 1 0 0 [6,8,7,5,4,3,1])) (DR 6))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2077 2 0 1 0 [7,8,1])) (DG 5 1)) (BP 2 (DN (SW 2073 2 0 1 0 [7,8,5])) (DG 5 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3925 2 1 0 0 [6,8,7,5,4,3,1])) (DR 6)) (BP 2 (DN (SW 2600 2 1 0 0 [8,7,5,3,1])) (DR 6))) (DG 1 1))) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1604 1 2 0 0 [0,0,3,2,4,5,6])) (DR 5)) (BP 2 (DG 6 0) (DR 5))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1603 1 0 0 0 [2,7,4,5,3,0,6])) (DG 1 1))) (DR 0)) (DL 6))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))) (DF 5) (DF 6) (DF 5)) (DF 1) (SB (SW 1162 2 0 0 0 [4,3,6,5,2,1])) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 33 0 0 0 0 [0,2])) (DR 3)) (BP 2 (DG 6 0) (DR 3))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3))) (DF 1) (DF 1) (DF 1))
]
private theorem sl146_ok : checkNarSlice certNarTbl 6478 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6635 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (BP 2 (DN (SW 4789 1 2 0 0 [3,5,6,4,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4788 1 0 2 0 [3,5,4,6,0,1,2,8])) (DG 2 1)) (BP 2 (DN (SW 2589 1 0 2 0 [4,6,1,2,8])) (DG 2 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 2605 0 1 2 0 [1,2,4,6,8])) (DG 2 1)))) (DG 1 0)) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1226 1 0 0 0 [3,7,6,4,0,2])) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1227 1 0 0 0 [3,7,6,4,0,2])) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 728 2 1 0 0 [1,7,0,3])) (DR 1)) (BP 2 (DN (SW 1890 1 2 0 0 [0,0,4,3,5,1,1,7])) (DR 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1504 1 2 0 0 [0,4,3,1,1,7])) (DR 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1891 1 2 0 0 [0,0,4,3,5,1,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (SB (SW 1162 0 2 0 0 [0,3,1,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1412 0 2 0 0 [0,3,1,2,4,6])))
]
private theorem sl147_ok : checkNarSlice certNarTbl 6479 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4665 1 2 0 0 [3,5,6,4,7,8,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4096 1 2 0 0 [3,5,6,4,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1602 1 2 0 0 [0,0,4,3,5,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4665 1 2 0 0 [2,4,5,3,6,8,0,1])) (DR 6)) (DG 5 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5423 1 2 0 0 [2,4,5,3,6,8,7,0])) (DR 6)) (DG 5 0)) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1602 1 2 0 0 [0,0,3,2,4,5,7])) (DR 5)) (DG 4 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7371 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7375 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 7) (DF 2) (DF 2) (DF 7) (SB (SW 1178 1 0 0 0 [3,7,5,6,4,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl148_ok : checkNarSlice certNarTbl 6480 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7372 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7375 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7373 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 88 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7374 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 88 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl149_ok : checkNarSlice certNarTbl 6483 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7376 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 6) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 84 0 0 0 0 [0,6,2])) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7377 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7380 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 1880 1 0 0 0 [2,7,4,5,3,0,6,1])) (DF 6) (DF 7) (DF 6)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7378 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 6) (DF 8) (DF 8) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl150_ok : checkNarSlice certNarTbl 6487 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7380 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 7) (DF 6)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7379 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 88 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7389 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 335 1 2 0 0 [2,0,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 3 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7385 0 2 1 0 [0,2,1,5,6,8,7,3,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 84 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl151_ok : checkNarSlice certNarTbl 6490 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6833 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1575 1 0 0 0 [7,5,4,6,1,2]))) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1575 1 2 0 0 [0,3,4,1,7,6])) (DR 1)) (DG 4 0))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 926 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (SB (SW 1674 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7383 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1585 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 84 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 84 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7382 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (SB (SW 3 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 2 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl152_ok : checkNarSlice certNarTbl 6494 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7384 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 84 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7386 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 84 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7388 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 3 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 3 2 0 0 0 [5,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 3 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl153_ok : checkNarSlice certNarTbl 6497 sl153 = true := rfl

theorem nar_part12_ok : ∀ i, 6000 ≤ i → i < 6500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 6298
  · 
    by_cases h1 : i < 6174
    · 
      by_cases h2 : i < 6085
      · 
        by_cases h3 : i < 6037
        · 
          by_cases h4 : i < 6012
          · 
            by_cases h5 : i < 6004
            · 
              by_cases h6 : i < 6002
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 6002; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 6004; omega)
            · 
              by_cases h7 : i < 6008
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 6008; omega)
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 6012; omega)
          · 
            by_cases h8 : i < 6021
            · 
              by_cases h9 : i < 6016
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 6016; omega)
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 6021; omega)
            · 
              by_cases h10 : i < 6027
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 6027; omega)
              · 
                by_cases h11 : i < 6033
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 6033; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 6037; omega)
        · 
          by_cases h12 : i < 6061
          · 
            by_cases h13 : i < 6046
            · 
              by_cases h14 : i < 6041
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 6041; omega)
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 6046; omega)
            · 
              by_cases h15 : i < 6052
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 6052; omega)
              · 
                by_cases h16 : i < 6057
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 6057; omega)
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 6061; omega)
          · 
            by_cases h17 : i < 6069
            · 
              by_cases h18 : i < 6065
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 6065; omega)
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 6069; omega)
            · 
              by_cases h19 : i < 6073
              · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 6073; omega)
              · 
                by_cases h20 : i < 6079
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 6079; omega)
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 6085; omega)
      · 
        by_cases h21 : i < 6134
        · 
          by_cases h22 : i < 6110
          · 
            by_cases h23 : i < 6095
            · 
              by_cases h24 : i < 6090
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 6090; omega)
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 6095; omega)
            · 
              by_cases h25 : i < 6100
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 6100; omega)
              · 
                by_cases h26 : i < 6105
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 6105; omega)
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 6110; omega)
          · 
            by_cases h27 : i < 6120
            · 
              by_cases h28 : i < 6115
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 6115; omega)
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 6120; omega)
            · 
              by_cases h29 : i < 6125
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 6125; omega)
              · 
                by_cases h30 : i < 6130
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 6130; omega)
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 6134; omega)
        · 
          by_cases h31 : i < 6156
          · 
            by_cases h32 : i < 6146
            · 
              by_cases h33 : i < 6140
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 6140; omega)
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 6146; omega)
            · 
              by_cases h34 : i < 6150
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 6150; omega)
              · 
                by_cases h35 : i < 6154
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 6154; omega)
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 6156; omega)
          · 
            by_cases h36 : i < 6162
            · 
              by_cases h37 : i < 6159
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 6159; omega)
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 6162; omega)
            · 
              by_cases h38 : i < 6166
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 6166; omega)
              · 
                by_cases h39 : i < 6170
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 6170; omega)
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 6174; omega)
    · 
      by_cases h40 : i < 6250
      · 
        by_cases h41 : i < 6210
        · 
          by_cases h42 : i < 6187
          · 
            by_cases h43 : i < 6180
            · 
              by_cases h44 : i < 6177
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 6177; omega)
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 6180; omega)
            · 
              by_cases h45 : i < 6184
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 6184; omega)
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 6187; omega)
          · 
            by_cases h46 : i < 6197
            · 
              by_cases h47 : i < 6192
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 6192; omega)
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 6197; omega)
            · 
              by_cases h48 : i < 6201
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 6201; omega)
              · 
                by_cases h49 : i < 6205
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 6205; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 6210; omega)
        · 
          by_cases h50 : i < 6232
          · 
            by_cases h51 : i < 6220
            · 
              by_cases h52 : i < 6215
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 6215; omega)
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 6220; omega)
            · 
              by_cases h53 : i < 6225
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 6225; omega)
              · 
                by_cases h54 : i < 6229
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 6229; omega)
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 6232; omega)
          · 
            by_cases h55 : i < 6240
            · 
              by_cases h56 : i < 6236
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 6236; omega)
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 6240; omega)
            · 
              by_cases h57 : i < 6243
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 6243; omega)
              · 
                by_cases h58 : i < 6246
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 6246; omega)
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 6250; omega)
      · 
        by_cases h59 : i < 6280
        · 
          by_cases h60 : i < 6269
          · 
            by_cases h61 : i < 6257
            · 
              by_cases h62 : i < 6253
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 6253; omega)
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 6257; omega)
            · 
              by_cases h63 : i < 6262
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 6262; omega)
              · 
                by_cases h64 : i < 6265
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 6265; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 6269; omega)
          · 
            by_cases h65 : i < 6276
            · 
              by_cases h66 : i < 6272
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 6272; omega)
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 6276; omega)
            · 
              by_cases h67 : i < 6278
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 6278; omega)
              · 
                by_cases h68 : i < 6279
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 6279; omega)
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 6280; omega)
        · 
          by_cases h69 : i < 6289
          · 
            by_cases h70 : i < 6284
            · 
              by_cases h71 : i < 6282
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 6282; omega)
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 6284; omega)
            · 
              by_cases h72 : i < 6285
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 6285; omega)
              · 
                by_cases h73 : i < 6286
                · exact (by omega : 6285 = i) ▸ st_6285_ok
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 6289; omega)
          · 
            by_cases h74 : i < 6294
            · 
              by_cases h75 : i < 6292
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 6292; omega)
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 6294; omega)
            · 
              by_cases h76 : i < 6295
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 6295; omega)
              · 
                by_cases h77 : i < 6296
                · exact (by omega : 6295 = i) ▸ st_6295_ok
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 6298; omega)
  · 
    by_cases h78 : i < 6404
    · 
      by_cases h79 : i < 6355
      · 
        by_cases h80 : i < 6321
        · 
          by_cases h81 : i < 6304
          · 
            by_cases h82 : i < 6302
            · 
              by_cases h83 : i < 6301
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 6301; omega)
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 6302; omega)
            · 
              by_cases h84 : i < 6303
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 6303; omega)
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 6304; omega)
          · 
            by_cases h85 : i < 6310
            · 
              by_cases h86 : i < 6306
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 6306; omega)
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 6310; omega)
            · 
              by_cases h87 : i < 6314
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 6314; omega)
              · 
                by_cases h88 : i < 6318
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 6318; omega)
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 6321; omega)
        · 
          by_cases h89 : i < 6339
          · 
            by_cases h90 : i < 6330
            · 
              by_cases h91 : i < 6325
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 6325; omega)
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 6330; omega)
            · 
              by_cases h92 : i < 6333
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 6333; omega)
              · 
                by_cases h93 : i < 6336
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 6336; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 6339; omega)
          · 
            by_cases h94 : i < 6346
            · 
              by_cases h95 : i < 6342
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 6342; omega)
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 6346; omega)
            · 
              by_cases h96 : i < 6349
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 6349; omega)
              · 
                by_cases h97 : i < 6352
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 6352; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 6355; omega)
      · 
        by_cases h98 : i < 6384
        · 
          by_cases h99 : i < 6370
          · 
            by_cases h100 : i < 6361
            · 
              by_cases h101 : i < 6358
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 6358; omega)
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 6361; omega)
            · 
              by_cases h102 : i < 6364
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 6364; omega)
              · 
                by_cases h103 : i < 6367
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 6367; omega)
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 6370; omega)
          · 
            by_cases h104 : i < 6376
            · 
              by_cases h105 : i < 6373
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 6373; omega)
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 6376; omega)
            · 
              by_cases h106 : i < 6378
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 6378; omega)
              · 
                by_cases h107 : i < 6381
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 6381; omega)
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 6384; omega)
        · 
          by_cases h108 : i < 6392
          · 
            by_cases h109 : i < 6389
            · 
              by_cases h110 : i < 6387
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 6387; omega)
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 6389; omega)
            · 
              by_cases h111 : i < 6390
              · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 6390; omega)
              · 
                by_cases h112 : i < 6391
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 6391; omega)
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 6392; omega)
          · 
            by_cases h113 : i < 6396
            · 
              by_cases h114 : i < 6394
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 6394; omega)
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 6396; omega)
            · 
              by_cases h115 : i < 6399
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 6399; omega)
              · 
                by_cases h116 : i < 6401
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 6401; omega)
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 6404; omega)
    · 
      by_cases h117 : i < 6464
      · 
        by_cases h118 : i < 6433
        · 
          by_cases h119 : i < 6417
          · 
            by_cases h120 : i < 6409
            · 
              by_cases h121 : i < 6406
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 6406; omega)
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 6409; omega)
            · 
              by_cases h122 : i < 6413
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 6413; omega)
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 6417; omega)
          · 
            by_cases h123 : i < 6424
            · 
              by_cases h124 : i < 6421
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 6421; omega)
              · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 6424; omega)
            · 
              by_cases h125 : i < 6427
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 6427; omega)
              · 
                by_cases h126 : i < 6430
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 6430; omega)
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 6433; omega)
        · 
          by_cases h127 : i < 6448
          · 
            by_cases h128 : i < 6439
            · 
              by_cases h129 : i < 6436
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 6436; omega)
              · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 6439; omega)
            · 
              by_cases h130 : i < 6442
              · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 6442; omega)
              · 
                by_cases h131 : i < 6445
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 6445; omega)
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 6448; omega)
          · 
            by_cases h132 : i < 6455
            · 
              by_cases h133 : i < 6451
              · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 6451; omega)
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 6455; omega)
            · 
              by_cases h134 : i < 6458
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 6458; omega)
              · 
                by_cases h135 : i < 6462
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 6462; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 6464; omega)
      · 
        by_cases h136 : i < 6476
        · 
          by_cases h137 : i < 6469
          · 
            by_cases h138 : i < 6466
            · 
              by_cases h139 : i < 6465
              · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 6465; omega)
              · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 6466; omega)
            · 
              by_cases h140 : i < 6467
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 6467; omega)
              · 
                by_cases h141 : i < 6468
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 6468; omega)
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 6469; omega)
          · 
            by_cases h142 : i < 6472
            · 
              by_cases h143 : i < 6471
              · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 6471; omega)
              · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 6472; omega)
            · 
              by_cases h144 : i < 6473
              · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 6473; omega)
              · 
                by_cases h145 : i < 6475
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 6475; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 6476; omega)
        · 
          by_cases h146 : i < 6483
          · 
            by_cases h147 : i < 6478
            · 
              by_cases h148 : i < 6477
              · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 6477; omega)
              · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 6478; omega)
            · 
              by_cases h149 : i < 6479
              · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 6479; omega)
              · 
                by_cases h150 : i < 6480
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 6480; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 6483; omega)
          · 
            by_cases h151 : i < 6490
            · 
              by_cases h152 : i < 6487
              · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 6487; omega)
              · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 6490; omega)
            · 
              by_cases h153 : i < 6494
              · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 6494; omega)
              · 
                by_cases h154 : i < 6497
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 6497; omega)
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 6500; omega)

end NarP12

end XYXAvoid
