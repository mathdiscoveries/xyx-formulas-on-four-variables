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
# Shared Narayana Library Verification Part 7 (states 3500..3999)
-/

@[expose] public section

namespace XYXAvoid

section NarP07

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
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 516 1 2 0 0 [3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 6 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2792 1 0 2 0 [3,4,5,0,2,6]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3684 1 0 2 0 [3,4,5,0,1,2,6]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 803 0 2 0 0 [0,3,2,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 751 1 0 0 0 [3,5,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 99 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl0_ok : checkNarSlice certNarTbl 3500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3427 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DL 6))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2136 0 1 2 0 [0,1,2,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 87 2 0 0 0 [4,3,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 87 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 293 0 1 0 0 [0,2,3]))) (DG 4 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 6 0)) (DG 4 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (DR 3))) (DR 0)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 80 0 0 0 0 [0,5,1]))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 360 2 0 0 0 [3,5,2])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3913 0 1 2 0 [0,1,2,3,4,5,6])) (DR 6))))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2))
]
private theorem sl1_ok : checkNarSlice certNarTbl 3505 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 3914 0 1 2 0 [0,1,2,3,4,5,6])))))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2785 1 0 2 0 [4,5,6,2,1,3]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 535 0 2 0 0 [0,2,3,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 658 1 2 0 0 [2,0,4,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 293 2 0 0 0 [5,6,0])) (DG 4 1)) (DG 4 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 180 0 0 0 0 [5,0,5,1])) (DF 4) (DF 4) (DF 4)) (SB (SW 536 0 2 0 0 [0,2,3,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 629 1 2 0 0 [1,0,2,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 295 1 0 0 0 [3,0,2])) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 1977 1 2 0 0 [3,4,6])) (DG 4 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 230 2 0 0 0 [5,6,0])) (DG 4 1))) (DR 3)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 230 2 0 0 0 [5,6,0])) (DG 4 1))) (DR 3))) (DR 0)))) (DF 4) (SB (SW 180 0 0 0 0 [5,0,5,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 3509 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 6 0)) (BP 2 (DG 2 1) (DN (SW 293 0 1 0 0 [0,1,3])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 437 2 0 0 0 [3,4,1])) (DF 1) (DF 3) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 293 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 71 2 0 0 0 [4,3,5])) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 293 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl3_ok : checkNarSlice certNarTbl 3513 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 293 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (SB (SW 536 0 1 0 0 [0,2,3,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 634 2 0 0 0 [4,3,2,1])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 372 2 1 0 0 [1,5,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 0 1 0 0 [0,1,2])) (DG 4 1)) (BP 2 (DN (SW 293 0 1 0 0 [0,1,2])) (DG 4 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DR 2))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DG 5 0) (DR 3))) (DR 0))))) (DF 1) (DF 2) (DF 1)) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 83 0 0 0 0 [0,5,5])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 293 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 2))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 71 2 0 0 0 [3,2,5])) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl4_ok : checkNarSlice certNarTbl 3516 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 292 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2766 2 0 1 0 [6,0,2,3,5,4])) (DG 2 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 292 0 1 0 0 [0,1,4]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (SB (SW 1031 0 1 0 0 [0,2,3,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 292 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3476 1 0 2 0 [3,4,5,0,1,2,6])) (DG 2 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (SB (SW 83 0 0 0 0 [0,3,3])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3924 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl5_ok : checkNarSlice certNarTbl 3519 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 290 1 0 0 0 [2,3,0])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2118 2 0 1 0 [5,6,2,3])) (DR 5)) (DG 4 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 26 2 0 0 0 [4,3])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 497 1 2 0 0 [3,4,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2013 0 1 2 0 [1,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 497 1 2 0 0 [3,4,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2007 0 1 2 0 [1,2,4])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (DN (SW 33 0 0 0 0 [0,5])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 3523 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 0 2 1 0 [2,3,4])) (DG 2 1)) (BP 2 (DN (SW 2077 0 2 1 0 [2,1,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3411 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3405 2 1 0 0 [6,5,4,3,2,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2077 2 0 1 0 [5,6,1])) (DG 2 1)) (BP 2 (DN (SW 2073 0 2 1 0 [2,1,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3405 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,3,4,6])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1490 1 0 0 0 [6,4,3,5,1,2])) (DG 1 1))) (DR 0)) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1162 0 2 0 0 [0,3,1,2,4,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 33 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1490 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (TR (D (BS 2 (BP 2 (DN (SW 121 2 0 0 0 [1,0,2])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 3525 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [6,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 230 1 0 0 0 [3,4,0])) (DR 5)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 530 0 2 0 0 [0,3,2,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2246 0 2 1 0 [2,1,3,5])) (DG 2 1)) (BP 2 (DN (SW 1971 0 1 2 0 [0,3,6])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2027 1 0 2 0 [3,5,2])) (DG 2 1)) (BP 2 (DN (SW 2229 1 0 2 0 [3,5,1,2])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 33 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 650 0 1 0 0 [0,1,4,5])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 9 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 3526 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 609 1 0 0 0 [3,4,0,1])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3760 1 0 2 0 [3,4,0,1,2,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 30 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 3) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 609 1 0 0 0 [3,4,0,1])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3761 1 0 2 0 [3,4,0,1,2,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 30 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 3) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 650 0 1 0 0 [0,1,4,5])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 21 1 0 0 0 [3,6])) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3))
]
private theorem sl9_ok : checkNarSlice certNarTbl 3529 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 650 0 1 0 0 [0,1,3,4])) (DG 6 0)) (DG 5 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 6) (DF 6) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 21 1 0 0 0 [2,5])) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 6)))) (DF 5) (DF 6) (DF 6)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 2) (DF 1) (SB (SW 99 0 0 0 0 [2,0,1])) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 650 0 1 0 0 [0,1,3,4])) (DR 5)) (DG 6 1)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (SB (SW 9 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 2) (DF 1) (SB (SW 99 0 0 0 0 [2,0,1])) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 650 0 1 0 0 [0,1,3,4])) (DG 5 0)) (DG 5 1)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 30 1 0 0 0 [2,6])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 2) (DF 1) (SB (SW 99 0 0 0 0 [2,0,1])) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2306 1 2 0 0 [3,5,4,6,1]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (SB (SW 528 0 1 0 0 [0,6,1,3])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 3532 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2728 2 0 1 0 [5,6,0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2117 1 2 0 0 [2,4,3,6])) (DG 6 0)) (BP 2 (DN (SW 2141 0 1 2 0 [0,1,2,6])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DG 6 0) (DG 6 0))) (DR 2)) (DG 1 0)) (DR 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 83 0 0 0 0 [0,5,5])) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 919 1 0 0 0 [3,5,4,0,1]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (SB (SW 535 0 1 0 0 [0,2,1,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 633 1 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2784 1 0 2 0 [3,4,5,0,1,2]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 658 1 2 0 0 [2,0,4,1])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 3536 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 0) (DN (SW 919 1 0 0 0 [2,4,3,0,1]))) (DL 5))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 0) (DN (SW 12 1 0 0 0 [1,0]))) (DL 4))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 857 0 1 0 0 [0,5,1,6,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 6) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 4 0)))))) (SB (SW 1179 0 1 0 0 [0,6,1,2,4,5])) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 7 0 0 0 0 [6,1])) (DF 3) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 5) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 4 0)))))) (DF 3) (SB (SW 24 0 0 0 0 [6,1])) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 5) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (DF 6) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 3540 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (DG 4 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4 2 0 0 0 [3,5])) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 996 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 300 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 87 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 532 0 2 0 0 [4,1,3,5])) (DF 2) (DF 2) (DF 4) (SB (SW 92 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 664 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 87 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 92 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 664 0 1 0 0 [0,1,2,3])) (DG 4 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 3544 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 665 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 87 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 87 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 997 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 87 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 87 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 245 1 2 0 0 [3,4,6])) (DG 4 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 5 0) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 149 2 0 0 0 [3,3,5])) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 0 1 0 0 [1,2])) (DG 4 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 3548 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1992 0 1 2 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1989 0 1 2 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 6 0)) (DG 2 1)) (DL 4)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 6 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 246 1 0 0 0 [4,5,1]))) (DG 6 0))) (DL 4)) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 17 1 0 0 0 [2,0])) (DF 0) (DF 0) (SB (SW 17 1 0 0 0 [2,0])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 3581 0 1 2 0 [0,1,2,3,4,5,6])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)))))) (DF 2) (SB (SW 153 1 0 0 0 [3,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 2) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 3552 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 323 1 0 0 0 [3,4,0])) (DG 2 1)) (BP 2 (DN (SW 323 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 322 1 0 0 0 [3,4,0])) (DG 2 1)) (BP 2 (DN (SW 322 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (SB (SW 26 1 0 0 0 [0,2])) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 3556 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 323 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 322 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (SB (SW 26 1 0 0 0 [0,2])) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 3559 sl17 = true := rfl

private def st_3560 : NState := [(NF [0] [] [] [] 1 5),(NF [0,1,0] [[0],[0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t1 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3418 0 2 1 0 [2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3373 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1)) (BP 2 (DN (SW 3370 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 3373 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3373 0 1 2 0 [1,2,3,4,5,6]))) (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6])))) (BS 2 (DG 4 0) (BP 2 (DN (SW 3362 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3420 0 1 2 0 [1,2,3,4,5,6])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3362 1 2 0 0 [4,3,6,5,1,2])) (DN (SW 3420 1 0 2 0 [3,4,1,2,6,5])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3420 2 0 1 0 [5,6,2,1,4,3])) (DN (SW 3463 0 1 2 0 [1,2,3,4,5,6]))))))))) (DF 2) (SB (SW 1513 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [5,5,2,1,6,6,3])) (DF 2) (SB (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DF 2)) (DF 1) (SB (SW 1513 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 1862 0 2 0 0 [3,3,1,2,4,4,5])) (DF 1) (SB (SW 1551 0 2 0 0 [3,1,2,4,5,6])) (DF 1))
private theorem t1_ok : checkNarTree certNarTbl st_3560 1 t1 = true := rfl
private def t0 : NarTree := FR 0 t1 (DF 0) (SB (SW 1513 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,2,3,1,1,5])) (DF 0) (SB (SW 1551 1 2 0 0 [0,2,3,1,5,4])) (DF 0)
private theorem t0_ok : checkNarTree certNarTbl st_3560 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_3560_ok : ∃ st tr, certNarTbl.get 3560 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3560) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 4 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 4 0)) (BS 2 (DG 2 0) (BP 2 (DN (SW 3386 2 0 1 0 [5,6,2,1,4,3])) (DN (SW 3435 0 2 1 0 [2,1,5,6,3,4]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DN (SW 430 0 1 0 0 [5,1,6])))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3394 2 0 1 0 [5,6,2,1,4,3])) (DN (SW 3443 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0))))))) (SB (SW 1561 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 3561 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 2 0 1 0 [5,6,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2020 0 1 2 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 1 0 2 0 [3,4,2])) (DG 4 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3363 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2590 0 1 2 0 [1,2,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 1090 0 1 0 0 [5,2,1,6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1421 2 0 0 0 [4,6,5,3,2,1])) (DF 1) (DF 1) (SB (SW 721 2 0 0 0 [4,3,3,2])) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1421 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (SB (SW 721 2 1 0 0 [1,0,0,3])) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2598 2 0 1 0 [5,6,2,1,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 918 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 418 0 1 0 0 [5,1,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 372 2 0 0 0 [4,5,3])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 372 2 1 0 0 [1,5,0])) (DF 0) (DF 2) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 3563 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2093 2 0 1 0 [5,6,1])) (DG 2 1)) (BP 2 (DN (SW 2081 0 2 1 0 [2,1,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 1 0 0 [6,5,3,2])) (DG 2 1)) (BP 2 (DN (SW 2227 0 1 2 0 [1,2,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 0 1 0 [5,6,1,4])) (DG 4 1)) (BP 2 (DN (SW 2227 1 0 2 0 [3,4,2,6])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3367 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2593 0 1 2 0 [1,2,4,5,6]))) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2592 0 1 2 0 [1,2,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1561 0 1 0 0 [5,2,1,6,3,4])) (DG 4 0))) (DG 2 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [5,1,4])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 1543 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 389 0 2 0 0 [3,2,6])) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2))) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1543 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 389 1 2 0 0 [0,3,4])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 2) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 3565 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2008 2 0 1 0 [5,6,1]))) (BP 2 (DG 2 1) (DN (SW 2214 2 0 1 0 [5,6,2,1])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 418 0 1 0 0 [5,1,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0)))) (SB (SW 12 0 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DG 3 1)) (BP 2 (DR 1) (DG 3 1))) (DR 0)))) (SB (SW 12 1 0 0 0 [3,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 2) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 3566 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2145 0 2 1 0 [0,2,1,6]))) (BP 2 (DG 2 1) (DN (SW 2040 2 0 1 0 [5,6,1])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DL 4)) (DG 1 0))))) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DG 3 1)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 2) (DF 0)) (SB (SW 657 0 1 0 0 [5,1,6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl22_ok : checkNarSlice certNarTbl 3567 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2218 0 2 1 0 [2,1,6,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3367 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2593 1 2 0 0 [4,3,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2227 1 2 0 0 [4,3,5,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3366 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2592 1 2 0 0 [4,3,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (DF 1) (SB (SW 1132 2 0 0 0 [4,6,5,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 389 2 0 0 0 [4,5,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1561 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (SB (SW 99 2 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 5) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 262 1 0 0 0 [3,4,1]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 264 1 0 0 0 [3,4,1]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (SB (SW 847 0 1 0 0 [0,6,2,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 2) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 3568 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2022 0 2 1 0 [2,1,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)) (SB (SW 584 0 2 0 0 [3,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2165 1 2 0 0 [3,5,4,6])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2969 0 1 2 0 [0,1,2,3,4,5])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 664 1 0 0 0 [3,5,4,0])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4111 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1127 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 3570 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 310 2 1 0 0 [4,6,2])) (DG 3 1)) (DG 5 1)) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 310 2 1 0 0 [4,6,2])) (DG 3 1)) (DG 5 1)) (DG 1 1)))))) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DL 2) (DG 4 1))) (BP 0 (DG 1 0) (BS 2 (DL 2) (DG 4 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3759 1 0 2 0 [3,4,5,0,1,2,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (BP 1 (DR 3) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2609 1 2 0 0 [5,4,6,1,2])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (SB (SW 433 1 2 0 0 [0,3,4])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (DR 0)) (BP 1 (DR 2) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl25_ok : checkNarSlice certNarTbl 3574 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 1 2 0 0 [4,1,2])) (DG 2 1)) (BP 2 (DN (SW 2077 1 2 0 0 [4,3,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2077 2 1 0 0 [6,5,3])) (DG 2 1)) (BP 2 (DN (SW 2073 1 2 0 0 [4,3,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3411 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1)) (BP 2 (DN (SW 3405 2 0 1 0 [5,6,2,1,4,3])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3405 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1)) (BP 2 (DN (SW 2600 1 0 2 0 [3,4,1,2,5])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 1490 0 1 0 0 [5,2,1,6,3,4])) (DG 4 0)) (DL 6)) (DG 2 0))))) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1490 0 2 0 0 [3,1,2,4,5,6])) (DR 4)) (DL 4)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1554 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 298 1 2 0 0 [0,3,1])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2007 0 2 1 0 [3,2,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 0)) (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (DF 3) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 3577 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3553 0 1 2 0 [0,1,2,3,4,5,6])) (DG 6 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3554 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2075 1 2 0 0 [6,5,2])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3416 2 0 1 0 [5,6,2,1,4,3]))) (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [5,6,2,1,4,3])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (SB (SW 1439 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 614 0 1 0 0 [5,5,1,6])) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 4) (DF 1)) (DF 3) (DF 2) (DF 0) (DF 0) (DF 5) (DF 1) (DF 2) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 3579 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2232 2 0 1 0 [5,6,1,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 0))))) (DF 1) (DF 4) (DF 1)) (DF 2) (DF 2) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DG 3 1)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 1) (DF 2) (DF 0)) (SB (SW 380 0 1 0 0 [5,1,6])) (DF 2) (DF 2) (SB (SW 657 0 1 0 0 [5,1,6,3])) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2101 0 2 1 0 [0,2,1,6])) (DG 4 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3389 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2596 0 1 2 0 [1,2,4,5,6]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 740 0 1 0 0 [5,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 721 2 0 0 0 [4,3,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 3583 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2038 1 0 2 0 [3,4,2])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3391 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2)) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [3,2])) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1562 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1563 0 2 0 0 [3,1,2,4,5,6]))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1256 2 1 0 0 [1,1,4,5,0,3])) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 3568 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DG 3 0) (DL 1)) (DR 0)) (DL 0)))) (DF 1) (DF 0) (DF 0) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DG 3 0) (DL 1)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1193 1 2 0 0 [0,0,2,3,1,5]))) (DL 1))) (DL 0)))) (DF 1) (DF 0)) (SB (SW 1562 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1490 0 2 0 0 [3,1,2,4,5,6])))
]
private theorem sl29_ok : checkNarSlice certNarTbl 3585 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0)) (SB (SW 91 1 0 0 0 [3,5,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1563 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (SB (SW 1563 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1131 1 2 0 0 [0,2,3,1,5])) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3381 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 559 0 2 0 0 [0,3,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1351 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3586 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 1562 0 1 0 0 [5,2,1,6,3,4])) (DG 4 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1354 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 3588 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3589 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1563 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1563 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1474 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 1) (DN (SW 546 0 2 0 0 [0,1,3,6]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 239 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 240 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 0) (DN (SW 241 0 1 0 0 [0,2,5]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl31_ok : checkNarSlice certNarTbl 3592 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 505 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 241 0 1 0 0 [0,2,4])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 241 0 1 0 0 [0,2,4]))) (DL 5))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 505 2 0 0 0 [6,5,1])) (DG 5 0)) (DL 5))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 0 1 0 0 [1,2,4])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 505 0 1 0 0 [1,2,4]))) (DL 5)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl32_ok : checkNarSlice certNarTbl 3597 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 0 1 0 0 [1,2,4])) (DG 5 0)) (BP 2 (DG 6 0) (DG 5 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 0 1 0 0 [1,2,4])) (DG 5 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 2 0 0 0 [6,5,1])) (DG 4 1)) (DG 4 0)) (DG 3 0)) (DL 2)) (DG 1 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 2 0 0 0 [6,4,1])) (DG 4 0)) (DG 4 1)) (DG 3 0)) (DL 2)) (DG 1 0)) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl33_ok : checkNarSlice certNarTbl 3603 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 5 1)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1)))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 543 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 127 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl34_ok : checkNarSlice certNarTbl 3608 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 5 0))) (DL 4))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 5 1))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3541 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,2,4])) (DG 3 1)) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1179 0 1 0 0 [0,6,1,2,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 327 0 1 0 0 [0,2,4]))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl35_ok : checkNarSlice certNarTbl 3612 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,2,4])) (DG 3 1)) (DG 5 1))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 455 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 5 0)) (DG 2 1)) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 39 2 0 0 0 [4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 39 2 0 0 0 [4,5])) (DG 3 1)) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 5 1)) (DG 2 1)) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,5])) (DG 3 1)) (BP 2 (DG 4 0) (DG 3 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl36_ok : checkNarSlice certNarTbl 3616 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 450 0 1 0 0 [1,2,3])) (DG 4 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 329 0 1 0 0 [0,2,3])) (DG 4 1))) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [5,3])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [5,3])) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0)))) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DL 5))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 92 0 0 0 0 [0,5,1]))) (BP 1 (DG 4 0) (DG 4 0))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 396 1 2 0 0 [4,5,6])) (DN (SW 3543 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (SB (SW 1699 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 455 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl37_ok : checkNarSlice certNarTbl 3620 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 92 0 0 0 0 [0,5,1])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 189 0 0 0 0 [0,5,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 455 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 3482 1 2 0 0 [3,4,6,5,0,2,1])) (DG 4 1)))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 160 2 0 0 0 [3,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (DG 6 1)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 6 0) (DN (SW 3512 0 1 2 0 [0,1,2,3,4,5,6]))))))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl38_ok : checkNarSlice certNarTbl 3624 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 244 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 189 0 0 0 0 [0,4,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DG 6 0) (DN (SW 3551 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 6 0) (DN (SW 3551 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 3551 0 1 2 0 [0,1,2,3,4,5,6])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 6 0) (DN (SW 3550 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (SB (SW 66 2 0 0 0 [4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl39_ok : checkNarSlice certNarTbl 3629 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 3550 0 1 2 0 [0,1,2,3,4,5,6])) (DG 4 1))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4104 0 1 2 0 [0,1,2,3,4,5,6]))))))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2517 1 2 0 0 [3,5,6,2,1]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))) (DL 0))) (SB (SW 99 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (SB (SW 99 0 0 0 0 [0,6,1])) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 486 2 0 0 0 [6,4,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 486 2 0 0 0 [6,4,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl40_ok : checkNarSlice certNarTbl 3634 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 0 2 0 0 [1,3,5])) (DN (SW 469 0 2 0 0 [1,3,6]))) (DG 3 0)) (BS 2 (DG 4 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 0 2 0 0 [1,3,4])) (DN (SW 469 0 2 0 0 [1,3,6]))) (DG 3 0)) (BS 2 (DG 5 1) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 99 0 0 0 0 [0,4,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 251 2 0 0 0 [5,6,1]))) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DG 2 0))) (DL 0))) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 5 1)) (BP 2 (DN (SW 251 1 0 0 0 [3,4,1])) (DG 5 1)))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (SB (SW 49 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl41_ok : checkNarSlice certNarTbl 3638 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 251 1 0 0 0 [3,4,1])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2020 2 0 1 0 [5,6,2])) (DG 6 0)) (BP 2 (DN (SW 466 0 1 0 0 [1,2,3])) (DG 6 0)))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 880 0 1 0 0 [0,4,2,5,3])) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 468 0 1 0 0 [1,2,4])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 468 0 1 0 0 [1,2,4])) (DG 5 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl42_ok : checkNarSlice certNarTbl 3642 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 1 2 0 0 [2,3,4])) (DN (SW 738 1 2 0 0 [2,3,4,6]))) (BP 2 (DN (SW 736 1 2 0 0 [2,3,4,6])) (DG 6 0))) (BS 2 (DG 4 0) (DG 4 0))) (DL 2)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 4 0) (DG 4 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 759 1 0 0 0 [2,4,3,1])) (DG 6 0)) (DL 5)) (DG 3 0)) (DL 2)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 455 1 2 0 0 [2,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 0) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 327 1 2 0 0 [3,5,6]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,6]))) (BP 2 (DG 2 1) (DG 6 0))) (DG 1 1)) (DL 3))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5)) (DF 3) (DF 3) (SB (SW 80 0 0 0 0 [3,0,1])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl43_ok : checkNarSlice certNarTbl 3646 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 1 0 0 [4,6,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 1 0 0 [4,6,5]))) (DL 4)) (DG 1 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 906 0 2 0 0 [0,1,3,5,4])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 327 1 2 0 0 [2,4,6]))) (DG 5 1)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 327 1 2 0 0 [2,4,6]))) (BP 2 (DG 4 1) (DG 6 0))) (DG 1 1)) (DL 2))) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [2,0,1])) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 336 2 1 0 0 [3,6,5]))) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 336 2 0 0 0 [3,6,4]))) (DL 3)) (DG 1 1)) (DL 2))) (DL 0))) (DF 2) (DF 2) (SB (SW 906 0 2 0 0 [0,1,2,5,4])) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 1988 0 2 1 0 [2,1,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 336 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 5 0))) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl44_ok : checkNarSlice certNarTbl 3650 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 694 1 2 0 0 [3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 5 0))) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 131 1 0 0 0 [6,3,4])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 463 1 2 0 0 [4,5,6])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 462 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [6,4]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [6,4]))) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3556 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (BP 2 (DG 4 0) (DG 6 0)))))) (DL 0))) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (DG 4 1) (BP 2 (DG 3 0) (DG 5 0)))))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 3)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4))
]
private theorem sl45_ok : checkNarSlice certNarTbl 3654 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 694 1 2 0 0 [2,3,4,6])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,1,3])) (DG 4 1)) (DG 4 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 131 1 0 0 0 [6,2,3])) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 463 1 2 0 0 [3,4,6])) (DG 4 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 462 1 0 0 0 [3,2,1])) (DG 4 1)))) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [6,3]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [6,3]))) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0)))) (DF 4)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 465 1 2 0 0 [2,3,6])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 1) (DG 3 0))) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl46_ok : checkNarSlice certNarTbl 3658 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 811 1 2 0 0 [2,3,4,5,6])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 1 0 0 [0,1,3])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DL 2))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [5,3])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [5,3])) (DG 1 1)) (DL 2))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 485 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 1 0 0 [0,1,3])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 461 2 1 0 0 [6,5,3]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 461 2 1 0 0 [6,5,3]))) (DG 4 0)) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 602 2 1 0 0 [5,6,3,4])) (DN (SW 273 2 1 0 0 [5,6,4]))) (DG 2 0)) (BS 2 (DG 6 1) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 49 1 0 0 0 [5,4])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl47_ok : checkNarSlice certNarTbl 3661 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 273 2 1 0 0 [5,6,4])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 6 1) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 339 2 1 0 0 [5,6,4]))) (DG 2 0)) (BS 2 (DG 6 1) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (SB (SW 71 1 0 0 0 [3,5,4])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 339 2 1 0 0 [5,6,3]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 42 1 0 0 0 [5,3])) (DG 4 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 362 2 1 0 0 [5,6,4])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 6 1) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl48_ok : checkNarSlice certNarTbl 3665 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 545 1 2 0 0 [2,3,4,6]))) (BP 2 (DG 6 0) (DG 6 0)))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [1,0]))) (SB (SW 144 1 0 0 0 [2,4,3])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (SB (SW 4 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 3) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 545 1 2 0 0 [2,3,4,6])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1)))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 5) (DF 6) (DF 5) (DF 4) (DF 6) (DF 4) (DF 6) (DF 5)) (SB (SW 4 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 3) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 339 2 1 0 0 [4,6,2]))) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 3) (DF 3) (DF 3) (SB (SW 566 0 1 0 0 [0,4,5,2])) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 362 2 1 0 0 [4,6,2])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1))
]
private theorem sl49_ok : checkNarSlice certNarTbl 3669 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 251 2 1 0 0 [5,6,3])) (DN (SW 273 2 1 0 0 [5,6,3]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 49 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 244 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 5 1))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 879 0 2 0 0 [0,3,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 1 0 0 0 [3,5,4,1])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 2 0 0 [3,5,6])) (DN (SW 2029 0 2 1 0 [2,1,6]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 289 0 2 0 0 [3,2,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 3673 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2205 0 2 1 0 [2,1,6,4])) (DN (SW 2029 0 2 1 0 [2,1,6]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 17 2 0 0 0 [4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 1 0 0 0 [2,4,3,1])) (DG 6 0)) (DL 5)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 1 0 0 0 [2,4,3,1])) (DG 5 0)) (BP 2 (DG 6 0) (DG 5 0))) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 1 0 2 0 [3,4,5])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2335 1 2 0 0 [2,3,4,6,1])) (DG 4 1)) (DL 5)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl51_ok : checkNarSlice certNarTbl 3677 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 754 2 1 0 0 [4,6,5,3]))) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 404 2 1 0 0 [4,5,2]))) (DG 3 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 404 2 1 0 0 [4,5,2]))) (DG 3 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 106 2 0 0 0 [3,2,3])) (DF 1) (DF 1) (SB (SW 106 2 0 0 0 [3,2,3])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 244 0 2 0 0 [0,2,6])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 39 2 0 0 0 [3,5])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2248 1 0 2 0 [4,5,1,2])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 232 2 1 0 0 [4,5,2])) (DG 3 1)) (DL 4)) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl52_ok : checkNarSlice certNarTbl 3682 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3577 0 1 2 0 [0,1,2,3,4,5,6])) (DG 4 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1558 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 2007 2 0 1 0 [4,5,1])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DR 3)) (BP 2 (DG 5 0) (DR 3))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3565 0 2 1 0 [0,2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1563 1 0 0 0 [6,4,3,5,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1131 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1563 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3566 0 2 1 0 [0,2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 1055 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 3686 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3521 0 2 1 0 [0,2,1,4,5,6,3])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 109 0 0 0 0 [0,4,4])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 486 2 1 0 0 [6,5,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 486 2 1 0 0 [6,5,3])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2646 0 2 1 0 [0,2,1,4,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 109 0 0 0 0 [0,4,4])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 334 1 2 0 0 [3,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl54_ok : checkNarSlice certNarTbl 3690 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 1090 1 2 0 0 [2,3,4,5,6]))) (DG 4 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1389 1 2 0 0 [0,1,2,3,4,5]))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 105 1 0 0 0 [2,5,4]))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [3,2,4]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2973 2 0 1 0 [4,5,6,0,1,2]))))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 396 2 1 0 0 [4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 273 1 2 0 0 [2,3,6])) (DG 3 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 49 2 0 0 0 [2,5])) (DF 1) (DF 1) (DF 2) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 396 2 1 0 0 [4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 469 2 1 0 0 [6,5,2])) (DG 3 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 49 2 0 0 0 [2,5])) (DF 1) (DF 1) (DF 2) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl55_ok : checkNarSlice certNarTbl 3694 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 396 2 1 0 0 [4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 469 2 1 0 0 [6,5,2])) (DG 3 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 49 2 0 0 0 [2,5])) (DF 1) (DF 1) (DF 2) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 241 0 2 0 0 [0,2,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3401 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3487 1 0 2 0 [3,4,5,0,1,2,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 862 0 2 0 0 [0,3,2,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2672 2 0 1 0 [4,6,5,0,2,3])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 92 2 0 0 0 [3,2,5])) (DR 2)) (DL 2)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl56_ok : checkNarSlice certNarTbl 3698 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 810 1 2 0 0 [1,3,4,5,6]))) (DG 4 0)) (DR 1)) (DL 1)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 227 1 0 0 0 [1,3,2]))) (DG 4 0)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 2131 1 0 2 0 [1,3,2,4]))) (DG 4 1)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 1 2 0 0 [1,3,4,6])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 1) (DF 2) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 2) (BP 2 (DG 4 0) (DR 2))) (DR 1)) (DL 0)))) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 143 1 0 0 0 [1,5,3])) (DF 4) (DF 6) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 952 1 2 0 0 [1,3,4,5,6])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl57_ok : checkNarSlice certNarTbl 3703 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [4,6,2])) (DN (SW 737 1 2 0 0 [1,2,3,6]))) (BP 2 (DN (SW 735 1 2 0 0 [1,2,3,6])) (DN (SW 752 1 2 0 0 [1,2,3,6])))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 1 0 0 0 [1,5,2])) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2338 2 0 1 0 [4,5,6,2,3])) (DG 5 0)) (DL 4)) (BS 2 (DG 6 1) (DL 4))) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 5) (DF 4) (DF 5) (DF 4) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 5) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0)))) (DF 4) (DF 4) (DF 5)) (DF 6) (DF 3) (DF 6) (DF 2) (DF 3) (DF 2) (DF 3) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 2 1 0 [3,2,5])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 5) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl58_ok : checkNarSlice certNarTbl 3707 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [2,3,5])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DG 5 0) (DG 3 1)))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 619 2 1 0 0 [6,3,5,4])) (DG 5 1)) (DL 6)) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1979 2 1 0 0 [6,5,2])) (DG 5 0)) (DL 4)) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 1 0 2 0 [3,4,6])) (DG 4 1)) (DL 5)) (DG 3 0)) (DL 2))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (DL 2))) (DL 0)))) (DF 4) (DF 5) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (DL 4))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3))) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl59_ok : checkNarSlice certNarTbl 3710 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 1 0 2 0 [3,4,5])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 3 0)) (DL 2))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (DL 2))) (DL 0)))) (DF 4) (DF 5) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DG 5 0) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3))) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DN (SW 70 0 0 0 0 [0,5,1]))))) (DL 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 2029 0 2 1 0 [3,2,6]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 0) (DN (SW 516 0 2 0 0 [0,1,3,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 70 0 0 0 0 [0,4,1]))) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 515 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl60_ok : checkNarSlice certNarTbl 3714 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DL 5))) (DG 2 0))) (DL 0))) (SB (SW 1235 0 1 0 0 [5,0,1,2,3,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1235 0 1 0 0 [5,0,1,2,3,4]))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 6 1) (DL 5))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 6 1) (DL 5))) (DG 2 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DN (SW 516 0 1 0 0 [0,1,2,4]))))) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DL 5))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 1) (DL 5))) (DG 2 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl61_ok : checkNarSlice certNarTbl 3719 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 1) (BP 2 (DN (SW 516 0 1 0 0 [0,1,2,4])) (DG 5 0)))) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 516 0 1 0 0 [0,1,2,4])) (DG 5 0)) (DL 5))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 516 0 1 0 0 [0,1,2,4])) (DG 5 0)) (DG 5 1))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 4) (DN (SW 516 0 1 0 0 [0,1,2,3]))) (DL 4))) (DG 2 0))) (DL 0))) (SB (SW 1078 0 1 0 0 [4,1,2,5,3])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DN (SW 516 0 1 0 0 [0,1,2,3]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 2029 0 2 1 0 [3,2,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl62_ok : checkNarSlice certNarTbl 3725 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 284 2 0 0 0 [5,6,1])) (DG 4 1)) (DG 4 0))) (DL 2))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (SB (SW 860 0 2 0 0 [2,0,1,4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [4,5,6])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 61 1 0 0 0 [3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (DG 3 0) (DG 2 0)))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 5)) (DF 4) (DF 4) (DF 5) (DF 1) (DF 4) (DF 1) (DF 4) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 5) (DL 3))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (DL 4))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 817 1 2 0 0 [0,2,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DG 5 0) (DG 2 1)))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 5) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (SB (SW 526 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl63_ok : checkNarSlice certNarTbl 3730 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 5) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 831 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 1 2 0 0 [2,3,4,6])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 1 1)) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 2) (BP 2 (DG 4 0) (DR 2)))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 526 1 2 0 0 [0,1,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 143 1 0 0 0 [2,5,3])) (DF 4) (DF 6) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 224 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 224 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2621 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 1004 1 2 0 0 [2,0,4,5,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl64_ok : checkNarSlice certNarTbl 3734 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2627 0 1 2 0 [0,1,2,3,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 39 2 0 0 0 [4,6])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 926 2 1 0 0 [1,5,4,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 3482 0 1 2 0 [0,1,2,3,4,5,6]))) (DL 4)) (DG 1 1)))) (DL 0))) (SB (SW 160 1 0 0 0 [0,0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 524 0 1 0 0 [0,1,2,5])) (DR 6)) (DG 3 0)) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 12 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2026 1 0 2 0 [4,6,3])) (DG 6 1)) (BP 2 (DN (SW 2025 1 0 2 0 [4,6,3])) (DG 6 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 12 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 270 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 3739 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 0 0 0 [5,4,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [6,1])) (DN (SW 39 0 0 0 0 [6,1]))) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 815 0 2 0 0 [4,0,1,3,5])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 597 0 1 0 0 [0,1,2,6])) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 4 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 597 0 1 0 0 [0,1,2,5])) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 810 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl66_ok : checkNarSlice certNarTbl 3744 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 810 0 1 0 0 [0,1,2,3,4])) (DG 5 1)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (SB (SW 131 1 0 0 0 [6,3,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 521 0 1 0 0 [0,1,2,4]))) (DL 5)) (BS 2 (BP 2 (DR 5) (DN (SW 229 0 1 0 0 [0,1,2]))) (DL 5)))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 229 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 104 0 0 0 0 [0,6,1])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 924 0 2 0 0 [0,1,3,4,5])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 525 0 2 0 0 [0,1,5,6])) (DG 4 1))))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 104 0 0 0 0 [0,5,1])) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 3748 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,3])) (DG 5 1)) (DG 5 0)) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 809 1 0 0 0 [2,4,3,0,1])) (DG 6 0)) (DG 5 0)) (DR 2))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 190 0 0 0 0 [2,0,2,1])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,3])) (DR 5)) (BP 2 (DN (SW 218 0 1 0 0 [1,3])) (DR 5))) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,6])) (DR 5)) (BP 2 (DN (SW 809 1 0 0 0 [2,4,3,0,1])) (DR 5))) (DR 2))) (DR 0)) (DL 0))) (DF 5) (SB (SW 180 1 0 0 0 [5,2,5,4])) (DF 5) (DF 5) (SB (SW 180 1 0 0 0 [5,2,5,4])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 566 0 2 0 0 [2,0,3,4])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,1,3])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,5])) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 3752 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2247 0 2 1 0 [2,1,6,4])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [6,5])) (DG 5 1)) (DG 5 0)) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 2631 1 0 2 0 [2,4,3,5,0,6])) (DG 6 0)) (DG 5 0)) (DR 2))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 99 0 0 0 0 [2,0,1])) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,2])) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 232 0 2 0 0 [0,2,6])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 28 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2097 0 2 1 0 [0,2,1,4])) (DG 5 1)) (DG 2 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 3755 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 230 1 0 0 0 [3,4,0])) (DG 5 1)) (DG 2 0)) (DR 3))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 13 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 13 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 13 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 13 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2640 0 2 1 0 [0,2,1,5,6,4])) (DG 2 1)) (DL 5)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,5])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,1])) (DR 1)) (DL 4)) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl70_ok : checkNarSlice certNarTbl 3759 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 232 0 2 0 0 [0,2,6])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 39 2 0 0 0 [1,5])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 2 0 0 0 0 [0,5]))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,1])) (DR 1)) (DG 3 0))) (BP 1 (DR 0) (DG 2 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,4])) (DG 2 1)) (DL 5))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 91 1 0 0 0 [5,3,4])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 232 0 1 0 0 [0,1,4])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 39 1 0 0 0 [0,3])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 3763 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 267 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 328 0 2 0 0 [0,3,5])) (DG 3 1)) (DL 5)) (DR 4)) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2671 0 2 1 0 [0,1,3,2,6,4])) (DG 5 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2102 0 2 1 0 [0,3,2,6])) (DG 5 1)) (DG 3 0))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2273 0 2 1 0 [0,1,3,5,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1978 0 2 1 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl72_ok : checkNarSlice certNarTbl 3767 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [2,3,5])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3488 2 0 1 0 [6,0,3,1,2,5,4])) (DG 5 1)) (DG 3 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 0 2 0 0 0 [5,4])) (DR 4)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2056 0 2 1 0 [3,4,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 349 0 2 0 0 [4,3,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl73_ok : checkNarSlice certNarTbl 3771 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2277 1 2 0 0 [3,4,6,2,1])) (DG 4 1)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 92 0 0 0 0 [0,5,1])) (DG 2 1)) (DG 2 0)) (DR 5)) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,3])) (DG 4 0)) (BP 2 (DG 6 0) (DG 4 0))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 349 0 1 0 0 [4,2,5])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl74_ok : checkNarSlice certNarTbl 3775 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 249 1 0 0 0 [2,3,1])) (DG 4 1)) (DL 5)) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 92 0 0 0 0 [0,5,1])) (DG 3 0)) (DL 2)) (DR 5)) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 1 0 2 0 [3,4,6])) (DG 4 1)) (DL 5)) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (DL 2)) (DR 5)) (DL 0)))) (DF 4) (DF 5) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 721 0 2 0 0 [2,3,3,5])) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 1 0 2 0 [3,4,5])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (DL 2)) (DR 5)) (DL 0)))) (DF 4) (DF 5) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 721 0 2 0 0 [2,3,3,4])) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2256 2 0 1 0 [5,6,2,4,3])) (DG 4 1)) (DG 4 0)) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 0 2 0 0 0 [4,3])) (DR 3)) (DL 3)) (DR 2)) (DL 0)))) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl75_ok : checkNarSlice certNarTbl 3779 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2622 2 0 1 0 [4,5,6,0,1,3])) (DG 6 0)) (DL 4)) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 92 0 0 0 0 [0,2,1])) (DG 5 0)) (DL 3)) (DR 2)) (DL 0)))) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 2 0 0 0 [6,4,1])) (DG 4 0)) (DG 4 1)) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 92 0 0 0 0 [0,2,1])) (DG 3 0)) (DG 3 1)) (DR 2)) (DL 0)))) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [4,5,6])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DG 3 0)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2276 0 2 1 0 [0,2,1,5,6])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2102 0 2 1 0 [0,2,1,5])) (DG 4 1)) (DG 2 0))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 3783 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 3 0) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3588 0 2 1 0 [0,2,1,5,6,4,3])) (DG 4 1)) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [4,3,5])) (DR 3)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,5])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DL 5)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 2 1 0 [2,1,5])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1))
]
private theorem sl77_ok : checkNarSlice certNarTbl 3787 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2340 2 0 1 0 [4,5,6,1,2])) (DG 3 1)) (DL 4)) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 2 0) (DG 1 1))) (DR 4)) (DL 0)))) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 2) (DL 3)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 1 2 0 0 [1,3,4,6])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 1) (DF 2) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 2) (BP 2 (DG 4 0) (DR 2))) (DR 1)) (DL 0)))) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 143 1 0 0 0 [1,5,3])) (DF 4) (DF 6) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2253 2 0 1 0 [4,5,6,3,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 1) (DF 2) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 0 2 0 0 0 [3,2])) (DR 2)) (DL 2)) (DR 1)) (DL 0)))) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (SB (SW 579 0 2 0 0 [4,1,3,5])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 6) (DF 2)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 16 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 579 0 1 0 0 [4,1,2,5])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl78_ok : checkNarSlice certNarTbl 3791 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 284 1 0 0 0 [2,3,1]))) (DG 4 0)) (DG 3 0)) (DL 2))) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 284 1 0 0 0 [2,3,1]))) (DG 4 1)) (DG 3 0)) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1987 0 2 1 0 [2,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 2 1 0 [2,1,5])) (DG 2 1)) (DL 4)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 82 2 0 0 0 [1,3,5])) (DF 0) (DF 1) (DF 0) (SB (SW 591 2 1 0 0 [1,3,4,0])) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1993 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2248 1 0 2 0 [4,5,1,2])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 28 1 0 0 0 [2,0])) (DF 0) (DF 1) (DF 0) (SB (SW 1004 1 2 0 0 [2,0,4,5,1])) (DF 0) (DF 0) (DF 1))
]
private theorem sl79_ok : checkNarSlice certNarTbl 3796 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3567 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 380 0 2 0 0 [3,2,4]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2675 0 2 1 0 [0,2,1,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (BS 2 (DG 5 1) (DG 3 0))) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 284 2 1 0 0 [4,6,2])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DL 0))) (SB (SW 898 1 2 0 0 [0,1,2,3,4])) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (DF 0) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3830 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 19 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1071 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 1071 2 1 0 0 [1,4,0,3,2])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl80_ok : checkNarSlice certNarTbl 3800 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2274 0 1 2 0 [0,1,4,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 591 2 1 0 0 [1,3,5,0])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2065 2 0 1 0 [5,6,1])) (DG 2 1)) (BP 2 (DN (SW 2058 2 0 1 0 [5,6,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0))))) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DR 1)) (BP 2 (DG 3 1) (DR 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 2) (DF 1)) (DF 2) (SB (SW 380 0 1 0 0 [5,1,6])) (DF 2) (DF 2) (SB (SW 657 0 1 0 0 [5,1,6,3])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 1 1)) (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 6 0)) (DG 4 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)) (DF 1) (SB (SW 949 0 2 0 0 [0,2,3,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 3804 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3983 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3421 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1783 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1783 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1558 1 2 0 0 [0,2,3,1,5,4])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 1 2 0 0 [3,4,6])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 2 0))) (BS 1 (DG 2 1) (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 2 0)))) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (BS 1 (DG 2 1) (BP 1 (DG 2 0) (DG 2 0)))))) (DF 0) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 4) (DF 2) (DF 1) (DF 3) (DF 1) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 668 0 1 0 0 [0,1,2,3]))))))) (BP 0 (DR 0) (DG 1 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (SB (SW 42 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 50 1 0 0 0 [0,1])))
]
private theorem sl82_ok : checkNarSlice certNarTbl 3807 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3972 0 2 1 0 [0,2,1,5,6,3,4])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3975 0 2 1 0 [0,2,1,5,6,3,4]))))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 1268 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 41 0 0 0 0 [0,3])) (DF 4) (SB (SW 642 0 2 0 0 [3,2,5,6])) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3956 0 2 1 0 [0,2,1,5,6,3,4])))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (SB (SW 642 0 2 0 0 [3,2,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3953 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [5,2,1,6,4]))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)))))) (DF 2)) (SB (SW 954 0 2 0 0 [0,3,1,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2))
]
private theorem sl83_ok : checkNarSlice certNarTbl 3810 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3954 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3957 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3392 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1753 0 1 0 0 [0,5,2,1,6,3,4])) (DN (SW 472 0 1 0 0 [2,1,4]))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 774 1 0 0 0 [6,4,3,1])))))))) (DF 2)) (DF 1) (SB (SW 954 0 2 0 0 [0,3,1,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 373 0 2 0 0 [3,2,6])) (DF 1)) (SB (SW 1515 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3955 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1071 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 744 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl84_ok : checkNarSlice certNarTbl 3813 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3957 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3392 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1))) (BS 2 (DG 2 0) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 472 0 1 0 0 [2,1,4])) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 774 1 0 0 0 [6,4,3,1])) (DG 4 0))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 472 0 2 0 0 [1,2,6])) (DG 2 1)))) (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 774 2 0 0 0 [4,6,5,2])) (DR 4)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (SB (SW 1120 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3968 0 1 2 0 [0,1,2,3,4,5,6]))))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl85_ok : checkNarSlice certNarTbl 3815 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3979 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1594 0 1 0 0 [5,5,2,1,6,3,4]))) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1594 0 2 0 0 [3,3,1,2,4,5,6]))) (DG 2 0))) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1585 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 503 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 960 0 2 0 0 [0,1,2,3,5])) (DF 2) (DF 2) (DF 4) (SB (SW 1343 0 2 0 0 [0,1,2,3,5,4])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 503 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 1343 0 2 0 0 [0,1,2,3,5,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 3817 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 503 0 1 0 0 [1,2,4])) (DN (SW 503 0 1 0 0 [1,2,4])))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 6) (SB (SW 1343 0 1 0 0 [0,1,3,2,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 961 0 1 0 0 [0,1,3,2,4])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1741 0 2 0 0 [0,1,2,3,4,6,5])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 245 1 2 0 0 [3,4,6])) (DG 4 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 5 0) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 149 2 0 0 0 [3,3,5])) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 5) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 3820 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 5 0)) (BP 2 (DN (SW 220 0 1 0 0 [1,2])) (DG 5 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 0 1 0 0 [1,2])) (DG 4 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl88_ok : checkNarSlice certNarTbl 3824 sl88 = true := rfl

private def st_3826 : NState := [(NF [0] [] [] [] 3 5),(NF [0,1,0] [[0],[0]] [] [] 7 5),(NF [0,2,0] [[0,1],[0]] [] [] 7 5),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [2,0,2] [[0],[0,1]] [] [] 2 7),(NF [2,1,2] [[0],[0,1]] [] [] 2 7)]
private def t3 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3420 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [4,3,6,5,1,2])) (DN (SW 3420 1 0 2 0 [3,4,1,2,6,5]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [5,6,2,1,4,3])) (DN (SW 3462 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DN (SW 1553 0 1 0 0 [5,2,1,6,3,4])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1553 1 0 0 0 [6,4,3,5,1,2])) (DN (SW 1565 0 1 0 0 [5,2,1,6,3,4]))))))))) (DF 1) (SB (SW 1728 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (SB (SW 1594 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1))
private theorem t3_ok : checkNarTree certNarTbl st_3826 1 t3 = true := rfl
private def t2 : NarTree := FR 0 t3 (DF 0) (SB (SW 1728 1 2 0 0 [0,0,2,3,1,5,4])) (DF 1) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,2,3,1,5])) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,3,1,5,4])) (DF 1)
private theorem t2_ok : checkNarTree certNarTbl st_3826 0 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private theorem st_3826_ok : ∃ st tr, certNarTbl.get 3826 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3826) (tr := t2) rfl (checkNarRoot_of rfl t2_ok)

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3992 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 392 0 1 0 0 [5,1,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3993 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1054 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [5,6,2,1,4,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 614 0 1 0 0 [5,5,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 424 0 1 0 0 [5,1,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 5) (DF 0) (DF 2) (DF 1))
]
private theorem sl89_ok : checkNarSlice certNarTbl 3827 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3402 0 2 1 0 [2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 344 0 1 0 0 [5,1,6])) (DG 1 1)) (DL 6)) (BS 1 (DG 1 0) (DL 6))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 5) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3988 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1730 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (SB (SW 1563 1 2 0 0 [0,2,3,1,5,4])) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 3830 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3997 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3421 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1783 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1783 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1558 1 2 0 0 [0,2,3,1,5,4])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3988 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3375 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1596 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1560 1 2 0 0 [0,2,3,1,5,4])) (DF 1))
]
private theorem sl91_ok : checkNarSlice certNarTbl 3832 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2094 2 0 1 0 [5,6,1])) (DG 2 1)) (BP 2 (DN (SW 2082 0 2 1 0 [2,1,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2013 2 0 1 0 [5,1,4])) (DG 4 1)) (BP 2 (DN (SW 2025 1 0 2 0 [3,4,2])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 495 0 1 0 0 [2,1,4])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 389 0 2 0 0 [3,2,6])) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2084 0 2 1 0 [2,1,4]))) (BP 2 (DG 2 1) (DN (SW 2006 2 0 1 0 [5,6,1])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 499 0 1 0 0 [2,1,4])) (DG 1 1))) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0)))) (SB (SW 12 0 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl92_ok : checkNarSlice certNarTbl 3834 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3994 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 1) (SB (SW 773 1 2 0 0 [0,2,3,1])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3995 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1375 0 1 0 0 [5,5,2,1,6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3996 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 472 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1))
]
private theorem sl93_ok : checkNarSlice certNarTbl 3836 sl93 = true := rfl

private def st_3839 : NState := [(NF [0] [] [] [] 3 5),(NF [0,1,0] [[0,1],[0]] [] [] 7 5),(NF [0,2,0] [[0,1],[0]] [] [] 7 5),(NF [1,0,1] [[0],[0,1]] [] [] 2 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 5),(NF [2,0,2] [[0],[0,1]] [] [] 2 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 2 7)]
private def t5 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3420 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [4,3,6,5,1,2])) (DN (SW 3420 1 0 2 0 [3,4,1,2,6,5]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [5,6,2,1,4,3])) (DN (SW 3462 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1594 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DN (SW 1553 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [6,4,3,5,1,2])) (DN (SW 1565 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6])) (DN (SW 1553 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,6,5,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t5_ok : checkNarTree certNarTbl st_3839 1 t5 = true := rfl
private def t4 : NarTree := FR 0 t5 (DF 0) (SB (SW 1577 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 0) (SB (SW 1131 1 2 0 0 [0,2,3,1,5])) (DF 0) (SB (SW 1574 1 2 0 0 [0,2,3,1,5,4])) (DF 1)
private theorem t4_ok : checkNarTree certNarTbl st_3839 0 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private theorem st_3839_ok : ∃ st tr, certNarTbl.get 3839 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3839) (tr := t4) rfl (checkNarRoot_of rfl t4_ok)

private def sl94 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 2218 2 1 0 0 [6,5,3,2]))) (BP 2 (DG 4 1) (DN (SW 2227 0 1 2 0 [1,2,4,5])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3367 0 1 2 0 [1,2,3,4,5,6]))) (BP 2 (DG 2 1) (DN (SW 3366 0 1 2 0 [1,2,3,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 0) (SB (SW 779 1 2 0 0 [0,2,3,5])) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 389 1 2 0 0 [0,3,4]))) (BP 2 (DG 3 1) (DG 4 0))) (DR 0)) (DL 0)))) (DF 0) (DF 2) (DF 1)) (SB (SW 1193 0 1 0 0 [5,5,2,1,6,3])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl94_ok : checkNarSlice certNarTbl 3840 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 1 0 0 [6,5,3,2])) (DG 2 1)) (BP 2 (DN (SW 2227 0 1 2 0 [1,2,4,5])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3367 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2593 0 1 2 0 [1,2,4,5,6]))) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2592 0 1 2 0 [1,2,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 1561 0 1 0 0 [5,2,1,6,3,4])) (DG 4 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 1132 1 2 0 0 [0,2,3,5,4])) (DF 1) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 389 1 2 0 0 [0,3,4])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))) (DF 0) (DF 2) (DF 1)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl95_ok : checkNarSlice certNarTbl 3841 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3972 0 2 1 0 [0,2,1,5,6,3,4])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3975 0 2 1 0 [0,2,1,5,6,3,4]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 4) (SB (SW 1268 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 3)))) (DF 4) (SB (SW 642 0 2 0 0 [3,2,5,6])) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 2) (DF 2) (DF 0) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3980 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 4) (SB (SW 1269 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 3)))) (DF 4) (DF 4) (DF 1)) (SB (SW 1773 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 728 2 1 0 0 [1,5,0,2])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 1) (DF 2) (SB (SW 1093 1 2 0 0 [0,3,1,5,4])))
]
private theorem sl96_ok : checkNarSlice certNarTbl 3843 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3975 0 2 1 0 [0,2,1,5,6,3,4])))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 511 0 2 0 0 [1,2,6]))))) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 2) (DF 1) (DF 0) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3973 0 2 1 0 [0,2,1,5,6,3,4]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 2) (DF 0) (DF 2) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3981 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1193 0 2 0 0 [3,3,1,2,4,5]))) (DG 2 0))) (DL 3)))) (DF 1) (DF 1)) (SB (SW 1562 1 0 0 0 [6,4,3,5,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 2) (DF 0) (DF 2) (DF 1) (DF 1) (SB (SW 1490 1 2 0 0 [0,2,3,1,5,4])))
]
private theorem sl97_ok : checkNarSlice certNarTbl 3845 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3974 0 2 1 0 [0,2,1,5,6,3,4])))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (SB (SW 642 0 2 0 0 [3,2,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 0) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (SB (SW 1518 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [0,5,2,1,6,3,4]))) (SB (SW 1518 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1743 0 2 0 0 [0,3,1,2,4,5,6]))) (SB (SW 1319 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (SB (SW 448 1 2 0 0 [0,3,4])))
]
private theorem sl98_ok : checkNarSlice certNarTbl 3848 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))))))) (SB (SW 1742 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,5,6]))) (SB (SW 1318 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1567 2 1 0 0 [1,4,5,0,3,2])) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 315 0 1 0 0 [5,1,6])) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 303 2 0 0 0 [4,5,3])) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2))
]
private theorem sl99_ok : checkNarSlice certNarTbl 3850 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3420 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1744 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DN (SW 1553 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6])) (DN (SW 1553 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (SB (SW 1440 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1577 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3961 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [5,2,1,6,4]))) (DG 1 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)))))) (DF 2)) (SB (SW 954 0 2 0 0 [3,3,1,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl100_ok : checkNarSlice certNarTbl 3852 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3960 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 1770 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 5) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3964 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 405 0 1 0 0 [5,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1071 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 1071 2 1 0 0 [1,4,0,3,2])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3963 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 614 0 1 0 0 [5,5,1,6]))) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (SB (SW 724 0 2 0 0 [3,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 724 1 2 0 0 [0,2,3,4])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl101_ok : checkNarSlice certNarTbl 3854 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3965 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3978 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3392 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1753 0 1 0 0 [5,5,2,1,6,3,4])) (DN (SW 472 0 1 0 0 [2,1,4]))))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 774 1 0 0 0 [6,4,3,1])))))))) (DF 2)) (DF 1) (SB (SW 954 0 2 0 0 [3,3,1,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 373 0 2 0 0 [3,2,6])) (DF 1)) (SB (SW 1515 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3967 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1071 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 744 1 2 0 0 [0,2,3,4])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl102_ok : checkNarSlice certNarTbl 3857 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3966 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1730 0 1 0 0 [5,5,2,1,6,3,4])) (DG 4 0)))) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1466 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 745 1 2 0 0 [0,2,3,5])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3978 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3392 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1))) (BS 2 (DG 2 0) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 472 0 1 0 0 [2,1,4])) (DG 1 1)))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 774 1 0 0 0 [6,4,3,1])) (DG 4 0))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 472 0 2 0 0 [1,2,6])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 774 2 0 0 0 [4,6,5,2])) (DR 4)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (SB (SW 1120 1 2 0 0 [0,2,3,1,4])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl103_ok : checkNarSlice certNarTbl 3859 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3969 0 2 1 0 [0,2,1,5,6,3,4])))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 471 0 2 0 0 [1,2,6]))))) (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3977 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 1375 0 2 0 0 [3,3,1,2,4,5])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))))) (DF 1)) (DF 2) (SB (SW 373 0 1 0 0 [5,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3968 0 1 2 0 [0,1,2,3,4,5,6]))))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3971 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl104_ok : checkNarSlice certNarTbl 3861 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3970 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 1596 0 1 0 0 [5,5,2,1,6,3,4]))))) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3976 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 792 0 1 0 0 [2,1,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 0 2 0 0 [1,2,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3979 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1594 0 1 0 0 [5,5,2,1,6,3,4]))) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1594 0 2 0 0 [3,3,1,2,4,5,6]))) (DG 2 0))) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (SB (SW 1585 1 2 0 0 [0,2,3,1,5,4])))
]
private theorem sl105_ok : checkNarSlice certNarTbl 3865 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3989 0 1 2 3 [0,1,2,3,4,5,6])) (DG 4 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 1776 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 1776 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 496 1 2 0 0 [2,3,4])) (DF 1) (DF 0) (SB (SW 1355 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3990 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (SB (SW 1776 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1743 0 1 0 0 [5,5,2,1,6,3,4])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 1777 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 0) (SB (SW 1354 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 1))
]
private theorem sl106_ok : checkNarSlice certNarTbl 3868 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3991 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (SB (SW 1777 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1744 0 1 0 0 [5,5,2,1,6,3,4]))) (DG 1 0)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1777 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1744 0 2 0 0 [3,3,1,2,4,5,6]))) (DG 2 0)) (DG 1 0)) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1474 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 395 1 0 0 0 [3,2,1])) (DR 5))) (DG 2 1)))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 1025 1 2 0 0 [0,1,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2319 0 2 1 0 [0,1,3,2,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (DL 0)))) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2808 0 1 2 0 [0,1,2,4,5,6])) (DG 6 0)) (DL 5)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 3870 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 2290 2 0 1 0 [5,6,0,2,4]))) (DL 5)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 1349 0 1 0 0 [0,5,1,2,3,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2304 2 0 1 0 [5,6,1,2,4])) (DR 5)) (DL 5)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1349 0 1 0 0 [0,5,1,2,3,4])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2810 0 1 2 0 [0,1,2,4,5,6])) (DG 5 0)) (BP 2 (DG 6 0) (DG 5 0))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 1139 0 1 0 0 [5,0,1,2,3,4])) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2317 0 1 2 0 [0,1,2,3,4]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 105 0 0 0 0 [0,6,3])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 3874 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 3 0)) (BS 2 (BP 2 (DN (SW 926 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 631 1 0 0 0 [4,6,0,3])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 5 1) (DG 5 1))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 5 1)) (BS 2 (BP 2 (DN (SW 926 0 1 0 0 [0,1,2,3,4])) (DG 5 0)) (DG 5 1))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 633 0 1 0 0 [0,5,6,4])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2767 0 1 2 0 [0,1,2,3,4,6]))) (DG 3 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 22 0 0 0 0 [0,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 1072 1 2 0 0 [0,2,1,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 921 0 2 0 0 [0,1,3,5,6]))) (DG 3 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 921 0 2 0 0 [0,1,3,4,6]))) (DG 3 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 3878 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 918 1 0 0 0 [2,4,3,0,1])) (DG 6 0)) (DG 5 0)) (DR 2)) (DL 2))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 46 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 2 1 0 0 [4,6,5,3])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 2 1 0 0 [4,6,5,3])) (DR 4)) (DL 4)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (SB (SW 153 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DG 2 1)))) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 3) (DF 1) (DF 3)) (SB (SW 51 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 597 2 1 0 0 [3,6,5,2])) (DR 3)) (DL 3))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 597 2 1 0 0 [3,6,5,2])) (DR 3)) (DL 3))) (DL 2))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 5) (DF 1) (DF 2) (DF 1) (DF 2)) (SB (SW 38 2 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl110_ok : checkNarSlice certNarTbl 3883 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 2249 0 2 1 0 [2,1,5,4]))) (BP 2 (DG 6 0) (DG 6 0))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (SB (SW 28 0 0 0 0 [0,5])) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2249 0 2 1 0 [2,1,5,4])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 602 0 1 0 0 [0,1,2,3])) (DG 5 0)) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 273 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 4 0)) (DG 1 1)))) (DL 0))) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 396 1 0 0 0 [3,5,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 273 0 1 0 0 [0,1,5])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 49 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 3887 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 339 2 1 0 0 [4,6,3]))) (DL 4)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DL 4)) (DG 1 1)))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (SB (SW 71 1 0 0 0 [2,5,3])) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DN (SW 747 1 2 0 0 [3,4,5,6])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2211 0 2 1 0 [2,1,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 26 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 600 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3754 0 1 2 0 [0,1,2,3,4,5,6])) (DR 5)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2780 0 1 2 0 [0,1,2,3,4,6]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 22 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 3891 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3754 1 0 2 0 [2,3,4,0,1,5,6])) (DR 5)) (DG 4 0)) (DR 2)) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3754 1 0 2 0 [2,3,4,0,1,5,6]))) (DG 4 0)) (DR 2)) (DG 1 0))) (DL 0))) (SB (SW 30 1 0 0 0 [2,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 2780 1 0 2 0 [2,3,4,0,1,6]))) (DG 4 0)) (DR 2)) (DG 1 0))) (DL 0))) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 1 0 0 0 [2,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3754 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (SB (SW 22 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 22 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 3896 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3754 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 22 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 22 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 22 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2780 0 1 2 0 [0,1,2,3,4,6]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 22 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 22 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 22 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3758 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [3,4,6])) (DG 4 1)) (DG 5 1)) (DR 1)) (DG 2 1)) (BS 1 (DG 2 1) (DG 2 1))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 1)) (DG 2 1)) (DR 5)) (DL 0)))) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 2) (DG 3 1)) (DR 1)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (DG 4 1)) (DR 1)) (DG 2 1)) (BS 1 (DG 2 1) (DG 2 1))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl114_ok : checkNarSlice certNarTbl 3900 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2686 0 1 2 0 [0,1,2,3,4,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2556 0 2 1 0 [1,3,2,6,4]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 131 0 0 0 0 [0,5,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 1073 1 2 0 0 [0,2,1,3,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 573 0 1 0 0 [0,1,2,4]))) (DL 6))) (DL 4))) (DL 0))) (SB (SW 24 0 0 0 0 [0,3])) (DF 6) (DF 6) (SB (SW 42 0 0 0 0 [0,3])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 24 0 0 0 0 [0,2])) (DF 4) (DF 4) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 86 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 56 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 2319 0 1 2 0 [0,1,2,3,5]))) (BP 2 (DG 6 0) (DG 6 0)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (SB (SW 24 0 0 0 0 [0,3])) (DF 6) (DF 6) (SB (SW 42 0 0 0 0 [0,3])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 24 0 0 0 0 [0,2])) (DF 5) (DF 5) (SB (SW 42 0 0 0 0 [0,2])) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 90 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 56 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 3905 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 573 0 1 0 0 [0,1,2,3]))) (DL 5))) (DL 3))) (DL 0))) (SB (SW 24 1 0 0 0 [3,4])) (DF 5) (DF 5) (SB (SW 42 1 0 0 0 [3,4])) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 24 0 0 0 0 [0,2])) (DF 3) (DF 3) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 24 2 0 0 0 [3,4])) (DF 0) (DF 0) (SB (SW 42 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 573 0 1 0 0 [0,1,2,3]))) (DL 5)) (DG 2 1)) (DL 3))) (DL 0))) (SB (SW 181 1 0 0 0 [5,5,3,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 181 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5]))))))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 4) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (SB (SW 42 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5]))))))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 4) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (SB (SW 42 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 3908 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5])) (DG 4 1)))))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 4) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2690 0 1 2 0 [0,1,2,4,5,6])))) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2690 0 1 2 0 [0,1,2,4,5,6])) (DG 5 1))) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 2692 0 1 2 0 [0,1,2,3,5,6]))) (DL 5))) (DG 2 0))) (DL 0))) (SB (SW 863 0 1 0 0 [5,0,1,2,3])) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2685 0 1 2 0 [0,1,2,3,4,6])) (DN (SW 2280 0 1 2 0 [0,2,3,4,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3625 0 2 1 0 [0,1,3,2,6,4,5])) (DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 3912 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2685 0 2 1 0 [0,1,3,2,5,4]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2280 0 2 1 0 [0,3,2,5,4]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 131 0 0 0 0 [0,5,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (SB (SW 131 2 0 0 0 [3,1,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (SB (SW 302 0 2 0 0 [0,2,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 887 0 2 0 0 [0,1,3,5,6])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 202 2 0 0 0 [4,4,5,6])) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 202 2 0 0 0 [1,1,3,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 887 0 1 0 0 [0,1,2,4,5]))))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 887 0 1 0 0 [0,1,2,3,4])) (DN (SW 887 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 202 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl118_ok : checkNarSlice certNarTbl 3917 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0))) (DG 1 1)))) (DL 0))) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 160 1 0 0 0 [5,5,3])) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 573 2 0 0 0 [4,6,5,0])) (DG 3 1)) (DL 4))))) (DL 0))) (DF 3) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)) (SB (SW 38 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2720 0 2 1 0 [0,2,1,6,3,5]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 865 0 2 0 0 [0,3,1,2,4]))) (DG 2 0))) (DL 0)))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3687 0 2 1 0 [0,2,1,6,3,5,4]))))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl119_ok : checkNarSlice certNarTbl 3922 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2685 1 0 2 0 [2,4,3,5,0,6])) (DN (SW 2280 1 0 2 0 [2,3,5,0,6]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,1,2,4])) (DN (SW 583 0 1 0 0 [0,1,2,4]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3686 0 1 2 0 [0,1,2,3,4,5,6]))))))) (DL 0))) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1558 1 2 0 0 [0,2,3,1,5,4])))))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3688 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1563 1 0 0 0 [6,4,3,5,1,2])) (DG 1 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1563 1 2 0 0 [0,2,3,1,5,4]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1474 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 1134 2 1 0 0 [1,4,0,3,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 3926 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 573 1 0 0 0 [1,3,2,0])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 2 0)) (DL 1))) (DL 0))) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 181 1 0 0 0 [5,5,1,3])) (DF 4) (DF 6) (DF 4)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,2,3])) (DR 5)) (DL 5)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 26 0 0 0 0 [0,5])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,2,3])) (DG 5 0)) (BP 2 (DG 6 0) (DG 5 0))) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 913 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2303 0 1 2 0 [0,2,3,4,6]))))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 3930 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 454 2 0 0 0 [6,5,1])) (DG 5 0)) (DG 4 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 2115 0 1 2 0 [0,2,3,6])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 262 0 1 0 0 [0,1,2]))) (DG 4 0)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)))) (DR 0)) (DL 0))) (SB (SW 1033 0 1 0 0 [0,5,2,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 262 0 1 0 0 [0,1,4])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 264 0 1 0 0 [0,1,4])) (DG 5 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (DF 5) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1969 0 1 2 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 2308 0 1 2 0 [0,1,4,5,6])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl122_ok : checkNarSlice certNarTbl 3935 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3383 1 0 2 0 [3,4,1,2,6,5])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2758 0 1 2 0 [0,1,2,3,4,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1138 0 2 0 0 [3,0,1,2,4,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 1 2 0 0 [1,2,3,4,6])) (DN (SW 583 1 2 0 0 [1,3,4,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 583 2 1 0 0 [4,5,1,2])) (DN (SW 926 1 2 0 0 [1,2,3,4,5]))) (DG 3 0))) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 1 2 0 0 [0,1,2,3,5])) (DN (SW 583 1 2 0 0 [0,2,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 583 2 1 0 0 [3,4,0,1])) (DN (SW 926 1 2 0 0 [0,1,2,3,4]))) (DG 2 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2200 0 1 2 0 [2,3,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 5) (SB (SW 9 0 0 0 0 [4,1])) (DF 5) (DF 2) (SB (SW 30 0 0 0 0 [0,4])) (DF 2) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [1,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 3940 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 479 0 1 0 0 [1,2,4])) (DN (SW 479 0 1 0 0 [1,2,4]))) (DL 5)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [5,0,1])) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 479 0 1 0 0 [1,2,4])) (DG 6 0)) (DL 5)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2200 0 1 2 0 [1,2,4,5])) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 328 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 328 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 5 0)) (DR 3)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 106 0 0 0 0 [3,0,3])) (DF 3) (DF 1) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 3)) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 3943 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1988 0 2 1 0 [2,1,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (BS 2 (BP 2 (DN (SW 328 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 4 0))) (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (BS 2 (BP 2 (DN (SW 328 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 4 0))))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 582 0 2 0 0 [3,2,4,4])) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)) (SB (SW 800 1 2 0 0 [0,2,1,4,5])) (DF 0) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [1,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2322 0 1 2 0 [0,1,2,3,6])) (DG 6 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2323 0 2 1 0 [0,2,1,6,3])) (DG 6 0)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 598 0 2 0 0 [0,2,5,6])) (DG 6 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 598 0 2 0 0 [0,2,5,6])) (DG 6 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2804 0 1 2 0 [0,1,2,3,4,5]))))) (DG 2 1))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 3))
]
private theorem sl125_ok : checkNarSlice certNarTbl 3947 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2817 0 1 2 0 [0,1,2,3,4,5])) (DR 4)) (DG 5 1)) (DG 3 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 21 0 0 0 0 [0,2])) (DR 3)) (DG 4 1)) (DG 1 0)) (DL 0)))) (DF 2) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 42 2 0 0 0 [2,3])) (DR 2)) (DG 4 1)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 30 0 0 0 0 [0,4])) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 4072 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1127 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4081 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 392 0 1 0 0 [5,1,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 3950 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4082 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1054 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4083 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4087 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1753 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 4) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4064 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DN (SW 1012 0 1 0 0 [0,5,1,6,3])))) (BS 1 (DG 1 0) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 3953 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2084 0 2 1 0 [2,1,4]))) (BP 2 (DG 2 1) (DN (SW 2006 2 0 1 0 [5,6,1])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 499 0 1 0 0 [2,1,4])) (DG 1 1))) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0)))) (SB (SW 12 0 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4086 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 472 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2214 1 2 0 0 [4,2,6,5])) (DG 4 1)) (DG 4 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (DG 3 0)))))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 671 0 1 0 0 [0,5,1,3])) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl128_ok : checkNarSlice certNarTbl 3956 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4040 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4075 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4075 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4074 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (SB (SW 1783 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1772 0 1 0 0 [0,5,2,1,6,3,4])) (DG 1 1)) (DL 6)) (DR 0)) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1772 0 2 0 0 [0,3,1,2,4,5,6])) (DG 2 1)) (DL 4)) (DR 0)) (DL 3))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4081 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 392 0 1 0 0 [5,1,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 3959 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4082 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1054 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 3961 sl130 = true := rfl

private def st_3962 : NState := [(NF [0] [] [] [] 5 5),(NF [0,1,0] [[0],[0]] [] [] 7 5),(NF [0,2,0] [[0,1],[0]] [] [] 7 5),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [2,0,2] [[0],[0,1]] [] [] 2 7),(NF [2,1,2] [[0],[0,1]] [] [] 2 7)]
private def t7 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3420 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [4,3,6,5,1,2])) (DN (SW 3420 1 0 2 0 [3,4,1,2,6,5]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [5,6,2,1,4,3])) (DN (SW 3462 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DN (SW 1553 0 1 0 0 [5,2,1,6,3,4])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1553 1 0 0 0 [6,4,3,5,1,2])) (DN (SW 1565 0 1 0 0 [5,2,1,6,3,4]))))))))) (DF 1) (SB (SW 1728 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (SB (SW 1594 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1))
private theorem t7_ok : checkNarTree certNarTbl st_3962 1 t7 = true := rfl
private def t6 : NarTree := FR 0 t7 (DF 1) (SB (SW 1728 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1539 1 2 0 0 [0,0,2,3,1,5])) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)
private theorem t6_ok : checkNarTree certNarTbl st_3962 0 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private theorem st_3962_ok : ∃ st tr, certNarTbl.get 3962 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3962) (tr := t6) rfl (checkNarRoot_of rfl t6_ok)

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [5,6,2,1,4,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 614 0 1 0 0 [5,5,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 69 0 0 0 0 [5,0,2])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3402 0 2 1 0 [2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 344 0 1 0 0 [5,1,6])) (DG 1 1)) (DL 6)) (BS 1 (DG 1 0) (DL 6))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 2) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 3963 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4083 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4087 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1753 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 4) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4066 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1730 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1563 1 2 0 0 [0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4064 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DN (SW 1012 0 1 0 0 [5,5,1,6,3])))) (BS 1 (DG 1 0) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 3965 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4088 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3421 1 0 2 0 [3,4,1,2,6,5])) (DG 4 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1783 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1783 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1558 1 2 0 0 [0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4087 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1782 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 471 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 3968 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4066 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3375 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1596 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1560 1 2 0 0 [0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4064 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1012 0 1 0 0 [5,5,1,6,3])) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 3970 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2083 0 2 1 0 [2,1,4])) (DN (SW 2094 2 0 1 0 [5,6,1]))) (BP 2 (DN (SW 1990 2 0 1 0 [5,6,1])) (DN (SW 2082 0 2 1 0 [2,1,4])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2013 2 0 1 0 [5,1,4]))) (BP 2 (DG 2 1) (DN (SW 2025 1 0 2 0 [3,4,2])))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 4) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 499 0 1 0 0 [2,1,4])) (DG 1 1))) (DG 2 0)) (DL 5)))) (DF 2) (SB (SW 511 0 1 0 0 [2,1,4])) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 389 0 2 0 0 [3,2,6]))) (BP 2 (DG 2 1) (DG 6 0))) (DG 1 0)))) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [4,3])) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 3972 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2094 2 0 1 0 [5,6,1])) (DG 2 1)) (BP 2 (DN (SW 2082 0 2 1 0 [2,1,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2013 2 0 1 0 [5,1,4])) (DG 4 1)) (BP 2 (DN (SW 2025 1 0 2 0 [3,4,2])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 495 0 1 0 0 [2,1,4])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 389 0 2 0 0 [3,2,6])) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2084 0 2 1 0 [2,1,4]))) (BP 2 (DG 2 1) (DN (SW 2006 2 0 1 0 [5,6,1])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 499 0 1 0 0 [2,1,4])) (DG 1 1))) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0)))) (SB (SW 12 0 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl136_ok : checkNarSlice certNarTbl 3973 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2159 0 2 1 0 [0,2,1,6])) (DG 2 1)) (BP 2 (DN (SW 1965 1 2 0 0 [4,3])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 511 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4084 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4085 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1375 0 1 0 0 [5,5,2,1,6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4086 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 472 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 3975 sl137 = true := rfl

private def st_3979 : NState := [(NF [0] [] [] [] 5 5),(NF [0,1,0] [[0,1],[0]] [] [] 7 5),(NF [0,2,0] [[0,1],[0]] [] [] 7 5),(NF [1,0,1] [[0],[0,1]] [] [] 2 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 5),(NF [2,0,2] [[0],[0,1]] [] [] 2 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 2 7)]
private def t9 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3420 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [4,3,6,5,1,2])) (DN (SW 3420 1 0 2 0 [3,4,1,2,6,5]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [5,6,2,1,4,3])) (DN (SW 3462 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1594 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DN (SW 1553 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [6,4,3,5,1,2])) (DN (SW 1565 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6])) (DN (SW 1553 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,6,5,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t9_ok : checkNarTree certNarTbl st_3979 1 t9 = true := rfl
private def t8 : NarTree := FR 0 t9 (DF 1) (SB (SW 1577 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,2,3,1,5])) (DF 0) (SB (SW 1574 1 2 0 0 [0,2,3,1,5,4])) (DF 0)
private theorem t8_ok : checkNarTree certNarTbl st_3979 0 t8 = true := checkNarTree_freeze_fast_of rfl t9_ok rfl
private theorem st_3979_ok : ∃ st tr, certNarTbl.get 3979 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3979) (tr := t8) rfl (checkNarRoot_of rfl t8_ok)

private def sl138 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 2218 2 1 0 0 [6,5,3,2]))) (BP 2 (DG 4 1) (DN (SW 2227 0 1 2 0 [1,2,4,5])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3367 0 1 2 0 [1,2,3,4,5,6]))) (BP 2 (DG 2 1) (DN (SW 3366 0 1 2 0 [1,2,3,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 1) (SB (SW 779 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 389 1 2 0 0 [0,3,4]))) (BP 2 (DG 3 1) (DG 4 0))) (DR 0)) (DL 0)))) (DF 0) (DF 2) (DF 0)) (SB (SW 1193 0 1 0 0 [5,5,2,1,6,3])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl138_ok : checkNarSlice certNarTbl 3980 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 1 0 0 [6,5,3,2])) (DG 2 1)) (BP 2 (DN (SW 2227 0 1 2 0 [1,2,4,5])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3367 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2593 0 1 2 0 [1,2,4,5,6]))) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2592 0 1 2 0 [1,2,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 1561 0 1 0 0 [5,2,1,6,3,4])) (DG 4 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 4) (DF 2)) (DF 1) (SB (SW 1132 1 2 0 0 [0,2,3,5,4])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 389 1 2 0 0 [0,3,4])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl139_ok : checkNarSlice certNarTbl 3981 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 4076 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 2601 1 0 2 0 [3,4,1,2,5])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 792 0 1 0 0 [2,1,3,4])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 792 0 2 0 0 [1,2,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 1) (SB (SW 772 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (SB (SW 704 1 2 0 0 [0,2,3,5])) (DF 0) (DF 1) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 3982 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4077 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4075 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4075 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4074 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1783 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 3))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4055 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1910 0 1 0 0 [5,5,2,1,6,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 1255 2 0 0 0 [4,4,6,5,3,2])) (DF 4) (DF 1)) (SB (SW 339 2 1 0 0 [1,5,2])) (DF 2) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 3983 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4064 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DN (SW 1012 0 1 0 0 [0,5,1,6,3]))))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (SB (SW 765 0 2 0 0 [3,1,2,5])) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (SB (SW 469 1 2 0 0 [2,3,4])) (DF 2) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4055 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3358 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1911 0 1 0 0 [5,5,2,1,6,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 1255 2 0 0 0 [4,4,6,5,3,2])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1)) (DF 3) (DF 2) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 3985 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4064 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1012 0 1 0 0 [0,5,1,6,3])) (DG 1 1)))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 6) (DF 1)) (DF 3) (DF 2) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2158 0 2 1 0 [0,2,1,6])) (DG 2 1)) (BP 2 (DN (SW 2156 0 2 1 0 [0,2,1,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4063 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4062 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1562 1 0 0 0 [6,4,3,5,1,2])) (DG 1 1))) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1758 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 510 0 2 0 0 [1,2,6])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 3))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 1) (DF 3) (DF 1) (DF 1) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 3987 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (SB (SW 1518 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [5,5,2,1,6,3,4]))) (SB (SW 1518 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1743 0 2 0 0 [3,3,1,2,4,5,6]))) (SB (SW 1319 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 0) (SB (SW 341 1 2 0 0 [0,3,4])) (DF 1) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1743 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))))))) (SB (SW 1742 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [3,3,1,2,4,5,6]))) (SB (SW 1318 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 0) (DF 2) (DF 1) (SB (SW 1567 2 1 0 0 [1,4,5,0,3,2])) (DF 1) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 3989 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 3362 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3420 0 1 2 0 [1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1744 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4])) (DN (SW 1553 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 1744 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6])) (DN (SW 1553 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (SB (SW 1440 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1577 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 3991 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4070 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4068 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 409 0 1 0 0 [5,1,6])) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1770 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1459 2 0 0 0 [4,6,5,3,2,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1459 2 1 0 0 [1,4,5,0,3,2])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4069 0 1 2 0 [0,1,2,3,4,5,6]))) (BP 2 (DG 2 1) (DN (SW 4067 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1074 0 1 0 0 [5,2,1,6,3])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1782 1 2 0 0 [0,0,2,3,1,5,4])) (DF 1) (DF 1) (DF 0))
]
private theorem sl146_ok : checkNarSlice certNarTbl 3992 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 4076 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 2601 1 0 2 0 [3,4,1,2,5])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 792 0 1 0 0 [2,1,3,4])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 792 0 2 0 0 [1,2,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 1) (SB (SW 772 1 2 0 0 [0,2,3,1])) (DF 0) (DF 1) (SB (SW 704 1 2 0 0 [0,2,3,5])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 4073 0 2 1 0 [0,2,1,5,6,3,4])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 373 0 2 0 0 [3,2,6])))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 0) (DF 1) (SB (SW 337 1 2 0 0 [0,2,3])) (DF 1) (DF 1) (DF 0))
]
private theorem sl147_ok : checkNarSlice certNarTbl 3994 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 4072 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1127 1 2 0 0 [0,2,3,1,4])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4077 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4075 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4075 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 4074 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1783 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 3))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2844 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 961 0 1 0 0 [0,1,3,2,5])) (DG 2 1)) (DL 4)) (DG 3 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl148_ok : checkNarSlice certNarTbl 3996 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2842 0 1 2 0 [0,1,2,3,5,6])))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl149_ok : checkNarSlice certNarTbl 3999 sl149 = true := rfl

theorem nar_part7_ok : ∀ i, 3500 ≤ i → i < 4000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 3783
  · 
    by_cases h1 : i < 3620
    · 
      by_cases h2 : i < 3561
      · 
        by_cases h3 : i < 3529
        · 
          by_cases h4 : i < 3516
          · 
            by_cases h5 : i < 3509
            · 
              by_cases h6 : i < 3505
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 3505; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 3509; omega)
            · 
              by_cases h7 : i < 3513
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 3513; omega)
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 3516; omega)
          · 
            by_cases h8 : i < 3523
            · 
              by_cases h9 : i < 3519
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 3519; omega)
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 3523; omega)
            · 
              by_cases h10 : i < 3525
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 3525; omega)
              · 
                by_cases h11 : i < 3526
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 3526; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 3529; omega)
        · 
          by_cases h12 : i < 3548
          · 
            by_cases h13 : i < 3536
            · 
              by_cases h14 : i < 3532
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 3532; omega)
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 3536; omega)
            · 
              by_cases h15 : i < 3540
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 3540; omega)
              · 
                by_cases h16 : i < 3544
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 3544; omega)
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 3548; omega)
          · 
            by_cases h17 : i < 3556
            · 
              by_cases h18 : i < 3552
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 3552; omega)
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 3556; omega)
            · 
              by_cases h19 : i < 3559
              · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 3559; omega)
              · 
                by_cases h20 : i < 3560
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 3560; omega)
                · exact (by omega : 3560 = i) ▸ st_3560_ok
      · 
        by_cases h21 : i < 3579
        · 
          by_cases h22 : i < 3567
          · 
            by_cases h23 : i < 3565
            · 
              by_cases h24 : i < 3563
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 3563; omega)
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 3565; omega)
            · 
              by_cases h25 : i < 3566
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 3566; omega)
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 3567; omega)
          · 
            by_cases h26 : i < 3570
            · 
              by_cases h27 : i < 3568
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 3568; omega)
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 3570; omega)
            · 
              by_cases h28 : i < 3574
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 3574; omega)
              · 
                by_cases h29 : i < 3577
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 3577; omega)
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 3579; omega)
        · 
          by_cases h30 : i < 3597
          · 
            by_cases h31 : i < 3585
            · 
              by_cases h32 : i < 3583
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 3583; omega)
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 3585; omega)
            · 
              by_cases h33 : i < 3588
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 3588; omega)
              · 
                by_cases h34 : i < 3592
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 3592; omega)
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 3597; omega)
          · 
            by_cases h35 : i < 3608
            · 
              by_cases h36 : i < 3603
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 3603; omega)
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 3608; omega)
            · 
              by_cases h37 : i < 3612
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 3612; omega)
              · 
                by_cases h38 : i < 3616
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 3616; omega)
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 3620; omega)
    · 
      by_cases h39 : i < 3698
      · 
        by_cases h40 : i < 3658
        · 
          by_cases h41 : i < 3638
          · 
            by_cases h42 : i < 3629
            · 
              by_cases h43 : i < 3624
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 3624; omega)
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 3629; omega)
            · 
              by_cases h44 : i < 3634
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 3634; omega)
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 3638; omega)
          · 
            by_cases h45 : i < 3646
            · 
              by_cases h46 : i < 3642
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 3642; omega)
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 3646; omega)
            · 
              by_cases h47 : i < 3650
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 3650; omega)
              · 
                by_cases h48 : i < 3654
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 3654; omega)
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 3658; omega)
        · 
          by_cases h49 : i < 3677
          · 
            by_cases h50 : i < 3665
            · 
              by_cases h51 : i < 3661
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 3661; omega)
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 3665; omega)
            · 
              by_cases h52 : i < 3669
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 3669; omega)
              · 
                by_cases h53 : i < 3673
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 3673; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 3677; omega)
          · 
            by_cases h54 : i < 3686
            · 
              by_cases h55 : i < 3682
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 3682; omega)
              · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 3686; omega)
            · 
              by_cases h56 : i < 3690
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 3690; omega)
              · 
                by_cases h57 : i < 3694
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 3694; omega)
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 3698; omega)
      · 
        by_cases h58 : i < 3744
        · 
          by_cases h59 : i < 3719
          · 
            by_cases h60 : i < 3707
            · 
              by_cases h61 : i < 3703
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 3703; omega)
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 3707; omega)
            · 
              by_cases h62 : i < 3710
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 3710; omega)
              · 
                by_cases h63 : i < 3714
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 3714; omega)
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 3719; omega)
          · 
            by_cases h64 : i < 3730
            · 
              by_cases h65 : i < 3725
              · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 3725; omega)
              · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 3730; omega)
            · 
              by_cases h66 : i < 3734
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 3734; omega)
              · 
                by_cases h67 : i < 3739
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 3739; omega)
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 3744; omega)
        · 
          by_cases h68 : i < 3763
          · 
            by_cases h69 : i < 3752
            · 
              by_cases h70 : i < 3748
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 3748; omega)
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 3752; omega)
            · 
              by_cases h71 : i < 3755
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 3755; omega)
              · 
                by_cases h72 : i < 3759
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 3759; omega)
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 3763; omega)
          · 
            by_cases h73 : i < 3771
            · 
              by_cases h74 : i < 3767
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 3767; omega)
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 3771; omega)
            · 
              by_cases h75 : i < 3775
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 3775; omega)
              · 
                by_cases h76 : i < 3779
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 3779; omega)
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 3783; omega)
  · 
    by_cases h77 : i < 3896
    · 
      by_cases h78 : i < 3839
      · 
        by_cases h79 : i < 3815
        · 
          by_cases h80 : i < 3800
          · 
            by_cases h81 : i < 3791
            · 
              by_cases h82 : i < 3787
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 3787; omega)
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 3791; omega)
            · 
              by_cases h83 : i < 3796
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 3796; omega)
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 3800; omega)
          · 
            by_cases h84 : i < 3807
            · 
              by_cases h85 : i < 3804
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 3804; omega)
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 3807; omega)
            · 
              by_cases h86 : i < 3810
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 3810; omega)
              · 
                by_cases h87 : i < 3813
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 3813; omega)
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 3815; omega)
        · 
          by_cases h88 : i < 3827
          · 
            by_cases h89 : i < 3820
            · 
              by_cases h90 : i < 3817
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 3817; omega)
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 3820; omega)
            · 
              by_cases h91 : i < 3824
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 3824; omega)
              · 
                by_cases h92 : i < 3826
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 3826; omega)
                · exact (by omega : 3826 = i) ▸ st_3826_ok
          · 
            by_cases h93 : i < 3832
            · 
              by_cases h94 : i < 3830
              · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 3830; omega)
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 3832; omega)
            · 
              by_cases h95 : i < 3834
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 3834; omega)
              · 
                by_cases h96 : i < 3836
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 3836; omega)
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 3839; omega)
      · 
        by_cases h97 : i < 3859
        · 
          by_cases h98 : i < 3848
          · 
            by_cases h99 : i < 3841
            · 
              by_cases h100 : i < 3840
              · exact (by omega : 3839 = i) ▸ st_3839_ok
              · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 3841; omega)
            · 
              by_cases h101 : i < 3843
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 3843; omega)
              · 
                by_cases h102 : i < 3845
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 3845; omega)
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 3848; omega)
          · 
            by_cases h103 : i < 3852
            · 
              by_cases h104 : i < 3850
              · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 3850; omega)
              · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 3852; omega)
            · 
              by_cases h105 : i < 3854
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 3854; omega)
              · 
                by_cases h106 : i < 3857
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 3857; omega)
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 3859; omega)
        · 
          by_cases h107 : i < 3874
          · 
            by_cases h108 : i < 3865
            · 
              by_cases h109 : i < 3861
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 3861; omega)
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 3865; omega)
            · 
              by_cases h110 : i < 3868
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 3868; omega)
              · 
                by_cases h111 : i < 3870
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 3870; omega)
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 3874; omega)
          · 
            by_cases h112 : i < 3883
            · 
              by_cases h113 : i < 3878
              · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 3878; omega)
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 3883; omega)
            · 
              by_cases h114 : i < 3887
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 3887; omega)
              · 
                by_cases h115 : i < 3891
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 3891; omega)
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 3896; omega)
    · 
      by_cases h116 : i < 3963
      · 
        by_cases h117 : i < 3935
        · 
          by_cases h118 : i < 3912
          · 
            by_cases h119 : i < 3905
            · 
              by_cases h120 : i < 3900
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 3900; omega)
              · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 3905; omega)
            · 
              by_cases h121 : i < 3908
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 3908; omega)
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 3912; omega)
          · 
            by_cases h122 : i < 3922
            · 
              by_cases h123 : i < 3917
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 3917; omega)
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 3922; omega)
            · 
              by_cases h124 : i < 3926
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 3926; omega)
              · 
                by_cases h125 : i < 3930
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 3930; omega)
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 3935; omega)
        · 
          by_cases h126 : i < 3953
          · 
            by_cases h127 : i < 3943
            · 
              by_cases h128 : i < 3940
              · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 3940; omega)
              · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 3943; omega)
            · 
              by_cases h129 : i < 3947
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 3947; omega)
              · 
                by_cases h130 : i < 3950
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 3950; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 3953; omega)
          · 
            by_cases h131 : i < 3959
            · 
              by_cases h132 : i < 3956
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 3956; omega)
              · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 3959; omega)
            · 
              by_cases h133 : i < 3961
              · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 3961; omega)
              · 
                by_cases h134 : i < 3962
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 3962; omega)
                · exact (by omega : 3962 = i) ▸ st_3962_ok
      · 
        by_cases h135 : i < 3982
        · 
          by_cases h136 : i < 3973
          · 
            by_cases h137 : i < 3968
            · 
              by_cases h138 : i < 3965
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 3965; omega)
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 3968; omega)
            · 
              by_cases h139 : i < 3970
              · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 3970; omega)
              · 
                by_cases h140 : i < 3972
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 3972; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 3973; omega)
          · 
            by_cases h141 : i < 3979
            · 
              by_cases h142 : i < 3975
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 3975; omega)
              · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 3979; omega)
            · 
              by_cases h143 : i < 3980
              · exact (by omega : 3979 = i) ▸ st_3979_ok
              · 
                by_cases h144 : i < 3981
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 3981; omega)
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 3982; omega)
        · 
          by_cases h145 : i < 3991
          · 
            by_cases h146 : i < 3985
            · 
              by_cases h147 : i < 3983
              · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 3983; omega)
              · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 3985; omega)
            · 
              by_cases h148 : i < 3987
              · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 3987; omega)
              · 
                by_cases h149 : i < 3989
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 3989; omega)
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 3991; omega)
          · 
            by_cases h150 : i < 3994
            · 
              by_cases h151 : i < 3992
              · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 3992; omega)
              · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 3994; omega)
            · 
              by_cases h152 : i < 3996
              · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 3996; omega)
              · 
                by_cases h153 : i < 3999
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 3999; omega)
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 4000; omega)

end NarP07

end XYXAvoid
