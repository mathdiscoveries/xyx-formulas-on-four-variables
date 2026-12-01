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
# Shared Narayana Library Verification Part 2 (states 1000..1499)
-/

@[expose] public section

namespace XYXAvoid

section NarP02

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
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 575 0 1 0 0 [1,2,3,4])) (DG 3 1))) (BS 1 (DG 3 0) (DG 3 0))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 3) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,4])) (DG 2 1)) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 589 1 0 0 0 [3,4,1,2])) (DG 2 1)) (DG 2 0))) (DL 1))) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [0,1,2])) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 38 0 0 0 0 [0,1]))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 309 0 1 0 0 [1,2,4])) (DG 2 1)) (DL 3)) (DR 1)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 2 1) (DN (SW 1019 0 1 0 0 [0,1,2,3,4]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 625 1 0 0 0 [2,4,3,1])) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 3) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 2) (DF 3) (DF 2) (SB (SW 82 0 0 0 0 [2,0,1])) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 233 1 0 0 0 [3,4,2])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 442 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl0_ok : checkNarSlice certNarTbl 1000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 112 1 0 0 0 [1,3,4])) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 412 0 1 0 0 [1,3,4])) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 17 0 0 0 0 [1,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 113 0 0 0 0 [0,1,2])) (DR 4)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 271 0 1 0 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DR 1)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 214 1 0 0 0 [3,4])) (DG 2 1))) (DR 1)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 627 0 1 0 0 [0,1,2,4])) (DG 2 1)) (DL 3)) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (DL 0)))) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 143 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 619 1 0 0 0 [3,0,2,1])) (DG 2 1)) (DL 3)) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 610 1 0 0 0 [3,2,4,1])) (DG 4 0)) (DL 3)) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2))
]
private theorem sl1_ok : checkNarSlice certNarTbl 1008 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 4) (BP 1 (DR 3) (DN (SW 180 0 0 0 0 [1,0,1,2]))))) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (DN (SW 176 1 0 0 0 [2,4,3]))) (DL 2))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (DN (SW 176 1 0 0 0 [2,4,3]))) (DL 2))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 40 0 0 0 0 [0,1])) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 1 0 0 0 0 [0,1])) (DR 3))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 40 0 0 0 0 [0,1])) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (DL 3)) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 1 0 0 0 0 [0,1]))) (DL 3)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 42 1 0 0 0 [3,4])) (DR 3))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 43 0 0 0 0 [0,2])))) (DR 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 1016 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1 0 0 0 0 [0,1])) (DR 3))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1 0 0 0 0 [0,1])) (DR 3))) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 38 1 0 0 0 [3,4]))) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 38 1 0 0 0 [2,4]))) (DG 3 1)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [0,1])) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DN (SW 218 0 1 0 0 [1,3]))) (BP 1 (DG 3 0) (DG 4 0))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 4 0) (DR 2))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 2) (BP 0 (DG 1 0) (DR 0))))) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 1024 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 155 1 0 0 0 [1,4,3])) (DG 3 0)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (DN (SW 199 1 0 0 0 [1,2,2,4])) (DR 1))) (DR 0)) (BP 0 (BS 1 (DL 1) (BP 1 (DG 3 0) (DR 1))) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 3) (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 3)))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 3 1)) (DG 1 0)))) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 153 1 0 0 0 [0,2,1])) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [2,1])) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 3 1)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 156 1 0 0 0 [0,2,1])) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DN (SW 70 1 0 0 0 [2,3,4])) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 12 1 0 0 0 [0,2])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 28 0 0 0 0 [0,1])) (DG 4 0)) (DL 3)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 29 0 0 0 0 [0,1]))) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)) (DL 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2))
]
private theorem sl4_ok : checkNarSlice certNarTbl 1033 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)))) (DF 4) (SB (SW 12 0 0 0 0 [3,0])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [3,0])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 3 0) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 174 1 0 0 0 [0,2,1])) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 38 0 0 0 0 [2,1])) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4)) (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 148 0 0 0 0 [0,1,2]))) (DG 3 0)) (DR 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 148 0 0 0 0 [0,1,2]))) (DG 3 0)) (DR 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 3)) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 545 0 1 0 0 [0,1,2,4]))) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 1041 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1221 0 1 0 0 [0,0,1,2,3,4])) (DR 4)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 109 1 0 0 0 [1,0,2])) (DR 2)) (DL 1)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 1 0 0 0 [4,2,1])) (DG 2 0)) (DL 2)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 687 0 1 0 0 [0,1,3,4])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (DG 4 0) (DN (SW 149 1 0 0 0 [1,1,4])))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 66 1 0 0 0 [3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 918 0 1 0 0 [0,1,2,3,4])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 112 1 0 0 0 [1,3,4])) (DG 4 0)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl6_ok : checkNarSlice certNarTbl 1049 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 198 0 0 0 0 [0,1,1,2])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 198 0 0 0 0 [0,1,1,2])) (DR 3)) (BP 1 (DG 4 0) (DR 3))) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 881 0 1 0 0 [0,1,2,3,4])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 952 0 1 0 0 [0,1,2,3,4])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DN (SW 4 0 0 0 0 [0,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 4 1 0 0 0 [3,4])) (DN (SW 14 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 4 0 0 0 0 [0,1]))) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 58 1 0 0 0 [3,4]))) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 892 0 1 0 0 [0,1,2,3,4])) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 1057 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 894 0 1 0 0 [0,1,2,3,4]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 108 0 0 0 0 [0,1,2])) (DG 1 0)) (DL 0)))) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 579 0 1 0 0 [0,1,2,3]))) (BP 1 (DG 2 1) (DN (SW 160 1 0 0 0 [3,3,4])))) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (DN (SW 108 0 0 0 0 [0,1,2])) (DG 1 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 612 0 1 0 0 [0,1,2,4])) (DG 2 1)) (DG 2 0)) (DR 1)) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 110 0 0 0 0 [0,1,2])) (DR 1)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4))) (DR 0)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DN (SW 540 0 1 0 0 [0,0,2,4])))) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 3))) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (SB (SW 4 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 1064 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 465 1 0 0 0 [4,3,1]))) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 156 1 0 0 0 [2,4,3]))) (DL 2)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 58 1 0 0 0 [3,4]))) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 58 1 0 0 0 [3,4]))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 714 0 1 0 0 [0,1,2,3]))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 91 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 156 0 0 0 0 [0,2,1]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 58 0 0 0 0 [1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 154 0 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 1071 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 39 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1043 0 1 0 0 [0,1,2,3,4]))))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1044 0 1 0 0 [0,1,2,3,4])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1045 0 1 0 0 [0,1,2,3,4])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DN (SW 1053 0 1 0 0 [0,1,2,3,4])) (DG 3 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (BP 1 (DN (SW 66 1 0 0 0 [3,1])) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1067 0 1 0 0 [0,1,2,3,4]))))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1073 0 1 0 0 [0,1,2,4,3])) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1076 0 1 0 0 [0,2,1,3,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 1079 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 176 1 0 0 0 [2,4,3])) (DG 3 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 725 0 1 0 0 [0,1,2,3])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 65 0 0 0 0 [2,1])))) (DG 1 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 756 0 1 0 0 [0,1,2,3])) (DR 3))) (DR 0)))) (DF 2) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 49 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 756 0 1 0 0 [0,1,2,3])) (DR 3))) (DR 0)))) (DF 2) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 169 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1112 0 1 0 0 [0,1,2,3,4])) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 170 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 779 1 0 0 0 [2,4,3,1]))) (DG 1 0)) (DR 0)))) (DF 0) (SB (SW 125 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 1087 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 3 1))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 65 0 0 0 0 [2,1])) (DG 1 0))))) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 65 0 0 0 0 [2,1])))) (DG 1 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1113 0 1 0 0 [0,1,2,3,4])) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 433 1 0 0 0 [2,4,3])) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 178 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 149 0 0 0 0 [0,0,2])) (DN (SW 149 0 0 0 0 [0,0,2]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 149 0 0 0 0 [0,0,2])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 171 0 0 0 0 [4,0,2])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 149 0 0 0 0 [0,0,2])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 1094 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 149 0 0 0 0 [0,0,2]))))))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 59 1 0 0 0 [3,4])) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DN (SW 59 1 0 0 0 [3,4])) (DG 4 0)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DN (SW 1108 0 1 0 0 [0,1,2,3,4])))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1108 0 1 0 0 [0,1,2,3,4])) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1096 0 1 0 0 [0,1,2,4,3])) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 808 1 0 0 0 [3,4,0,2,1])) (DR 3))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 18 0 0 0 0 [3,0])) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 248 0 1 0 0 [0,1,2])) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 1101 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 747 0 1 0 0 [1,2,3,4])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 176 0 0 0 0 [0,2,1]))) (DG 3 0))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 176 1 0 0 0 [2,4,3])) (DG 3 0)))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1104 0 1 0 0 [0,1,2,3,4]))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (DN (SW 748 0 1 0 0 [0,1,4,3])))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1116 0 1 0 0 [0,1,2,3,4]))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1023 0 1 0 0 [1,0,2,3,4])) (DG 3 1))) (DR 1)))) (DF 3) (SB (SW 54 0 0 0 0 [1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1108 0 1 0 0 [0,1,2,3,4])) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 1109 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 3 1) (BP 1 (DG 4 0) (DN (SW 1108 1 0 0 0 [2,4,3,0,1])))) (BS 1 (DG 3 1) (DG 3 1))))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DN (SW 1108 0 1 0 0 [0,1,2,3,4]))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 176 1 0 0 0 [2,4,3]))) (DL 2)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1092 0 1 0 0 [0,1,2,3,4])) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 51 0 0 0 0 [0,2])) (DR 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (DN (SW 170 1 0 0 0 [1,0,2])) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 384 0 1 0 0 [0,1,2])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 42 0 0 0 0 [3,1])) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 176 0 0 0 0 [0,2,1]))) (DG 3 0)) (DG 1 0)))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 1117 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (BP 1 (DG 3 1) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 746 0 1 0 0 [0,1,3,4])) (DG 3 1)) (BP 1 (DG 4 0) (DG 3 1))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (BP 1 (DG 3 1) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 401 0 1 0 0 [0,2,3]))) (BP 1 (DG 3 1) (DN (SW 1099 0 1 0 0 [0,1,2,3,4])))) (DG 1 0)))) (SB (SW 175 0 0 0 0 [4,0,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1486 0 1 0 0 [0,0,1,2,4,3])) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1120 0 1 0 0 [0,1,2,3,4]))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 288 0 1 0 0 [0,2,4])) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 160 0 0 0 0 [0,0,1])) (DG 3 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,1])) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (SB (SW 53 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 176 0 0 0 0 [0,2,1]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 1124 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 383 0 1 0 0 [0,1,2])) (DN (SW 737 0 1 0 0 [0,1,2,3]))) (BP 1 (DN (SW 735 0 1 0 0 [0,1,2,3])) (DG 4 0))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 233 0 1 0 0 [0,1,2])) (DN (SW 442 0 1 0 0 [0,1,4]))) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1706 1 0 0 0 [2,2,4,3,0,0,1])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 871 1 0 0 0 [4,3,5,0,2]))) (DG 2 0))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 67 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [2,5])) (DR 2)) (DL 3)) (BS 1 (DG 4 1) (DL 3))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 1257 1 0 0 0 [2,4,5,3,0,0]))) (DL 2))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 0 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl17_ok : checkNarSlice certNarTbl 1131 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 1141 0 1 0 0 [1,0,2,3,4,5]))) (DG 3 0))) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 932 0 1 0 0 [1,0,2,3,5])) (DG 3 1)) (DL 4)) (BS 1 (DG 3 0) (DL 4))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 58 1 0 0 0 [4,5])) (DG 3 0)) (DL 2)) (BS 1 (BP 1 (DN (SW 58 1 0 0 0 [4,5])) (DG 3 0)) (DL 2))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 309 0 1 0 0 [1,3,4])) (DG 3 1)) (DL 4)) (DR 1)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 957 0 1 0 0 [1,0,2,3,5])) (DG 3 1)) (DL 4)) (BS 1 (DG 3 0) (DL 4))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1341 0 1 0 0 [1,0,2,3,4,5])) (DG 3 1))) (BS 1 (DG 3 0) (DG 3 0))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 1339 0 1 0 0 [1,0,2,3,4,5])) (DG 3 1)) (DL 4))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 2 0) (DN (SW 193 0 0 0 0 [4,0,2,3]))) (DL 1)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DG 3 1)))))) (DF 3) (SB (SW 88 0 0 0 0 [0,4,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 1138 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DR 4) (DG 5 0)) (BP 1 (DR 4) (DN (SW 70 0 0 0 0 [1,0,2]))))))) (DF 3) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DG 4 0)) (DL 3))) (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DN (SW 70 1 0 0 0 [3,2,5]))) (DL 3))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DG 4 0)) (DL 3))) (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DN (SW 45 1 0 0 0 [3,5]))) (DL 3))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [2,3,5])) (DG 3 1)) (BP 1 (DN (SW 218 1 0 0 0 [5,3])) (DG 3 1))) (DR 1)) (BP 0 (BS 1 (BP 1 (DN (SW 840 0 1 0 0 [0,1,2,3,4])) (DR 4)) (BP 1 (DN (SW 809 0 1 0 0 [1,2,3,4,5])) (DR 4))) (DR 1)))) (DF 3) (SB (SW 71 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DR 1)) (BP 0 (DN (SW 66 0 0 0 0 [2,3])) (DR 1))))) (DF 3) (DF 4) (DF 3)) (DF 0) (SB (SW 180 1 0 0 0 [0,1,0,2])) (DF 0) (DF 0) (SB (SW 180 1 0 0 0 [0,1,0,2])) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 4 1)) (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1))) (DG 2 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 1146 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1)) (DG 4 0)) (DG 2 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1)) (DG 4 0)) (DG 2 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1)) (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1))) (DG 2 0)))) (DF 4) (SB (SW 70 0 0 0 0 [0,5,2])) (DF 4) (DF 4) (SB (SW 70 0 0 0 0 [0,5,2])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 871 1 0 0 0 [4,3,5,0,2]))) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (SB (SW 73 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1004 0 1 0 0 [0,1,2,3,4]))) (DG 2 0))) (DL 1))) (SB (SW 91 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 91 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1369 0 1 0 0 [0,1,2,3,5,4])) (DG 4 0)))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DN (SW 516 0 1 0 0 [0,2,3,5]))) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 1152 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 565 1 0 0 0 [3,5,1,0]))) (DG 2 0)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 182 0 0 0 0 [0,3,1,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1135 1 0 0 0 [3,4,5,1,0,2])) (DG 5 0)) (DL 3)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 67 1 0 0 0 [0,1,2])) (DG 2 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1155 1 0 0 0 [3,5,4,1,0,2])) (DG 4 0)) (DL 3)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 73 1 0 0 0 [0,2,1])) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1344 0 1 0 0 [1,0,2,3,4,5])) (DG 3 1)) (BP 1 (DN (SW 965 0 1 0 0 [1,0,2,3,4])) (DG 3 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 643 1 0 0 0 [4,0,1,3])) (DG 3 1)) (BP 1 (DN (SW 307 1 0 0 0 [4,1,3])) (DG 3 1))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 121 0 0 0 0 [1,0,3])) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 197 1 0 0 0 [1,0,0,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [0,2])) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DR 0)) (DL 1))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [0,2])) (DG 3 0)) (BP 1 (DG 5 0) (DG 3 0))) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3))
]
private theorem sl21_ok : checkNarSlice certNarTbl 1159 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 25 0 0 0 0 [0,1])) (DR 4)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 44 0 0 0 0 [0,2])) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 4)) (DF 0) (SB (SW 6 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1137 1 0 0 0 [4,5,0,3,1,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 0 1 0 0 0 [1,0])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1358 0 1 0 0 [0,1,2,3,4,5])) (DR 4))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DR 4))) (DR 0)))) (DF 4) (SB (SW 82 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 3) (DF 2)) (DF 0) (SB (SW 1 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 988 0 1 0 0 [0,1,2,4,5])))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [3,0,2])) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1359 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1361 0 1 2 3 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 1165 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1362 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 84 0 0 0 0 [0,3,2])) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1363 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 84 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 39 0 0 0 0 [0,1])) (DG 4 0))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 902 1 0 0 0 [3,5,4,0,1])) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 648 0 1 0 0 [0,1,4,5])) (DG 5 0))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 866 1 0 0 0 [3,2,4,0,1])) (DN (SW 923 1 0 0 0 [3,5,4,0,1]))) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 923 1 0 0 0 [3,5,4,0,1])) (DR 2)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))
]
private theorem sl23_ok : checkNarSlice certNarTbl 1171 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 450 0 1 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 38 1 0 0 0 [4,5]))) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,5])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,5])) (DG 2 1)) (DL 4))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,3,2])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DN (SW 145 0 0 0 0 [0,3,2])) (DG 2 0)) (DL 1)))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 65 1 0 0 0 [5,4])) (DG 4 0))) (DG 2 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4)) (DG 3 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 1178 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 4) (DG 5 0)) (BP 1 (DR 4) (DN (SW 180 1 0 0 0 [4,3,4,5]))))) (BP 0 (DR 1) (BS 1 (BP 1 (DR 4) (DG 5 0)) (BP 1 (DR 4) (DN (SW 71 0 0 0 0 [1,0,2]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DG 4 0)) (BP 1 (DR 3) (DG 4 0)))) (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DG 5 0)) (BP 1 (DR 3) (DN (SW 180 1 0 0 0 [3,2,3,5]))))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 129 0 0 0 0 [0,1,2]))) (DG 3 0)) (DR 1)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 1)))) (SB (SW 92 0 0 0 0 [0,4,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 130 0 0 0 0 [0,1,2])) (DN (SW 28 1 0 0 0 [3,4]))) (DL 4)) (BS 1 (BP 1 (DN (SW 130 1 0 0 0 [3,4,5])) (DN (SW 28 1 0 0 0 [3,4]))) (DL 4))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 1) (BS 1 (BP 1 (DG 5 0) (DN (SW 1409 0 1 0 0 [0,1,2,3,5,4]))) (DG 2 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 5) (DN (SW 1672 1 0 0 0 [5,5,0,1,4,2,3]))) (DG 4 0)) (DR 1)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 22 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 1186 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 756 0 1 0 0 [1,2,3,4])) (DR 4)) (DG 3 0)) (DR 1)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (SB (SW 99 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [4,5])) (DR 4)) (DL 3)) (DG 2 0)))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 89 1 0 0 0 [2,4,5])) (DG 5 0)) (DL 2)) (BS 1 (BP 1 (DN (SW 89 1 0 0 0 [2,4,5])) (DG 5 0)) (DL 2))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 89 1 0 0 0 [0,2,3])) (DG 3 0)) (DL 0)))) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 4)))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 50 0 0 0 0 [1,2])) (DG 5 0)) (DL 4)) (DR 1)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 50 0 0 0 0 [1,2]))) (DL 4)) (DR 1)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 1226 0 1 0 0 [0,1,2,3,4,5])) (DR 4)) (BP 1 (DG 5 0) (DR 4))) (BS 1 (DG 3 0) (BP 1 (DG 5 0) (DR 4)))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 1193 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 130 0 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 28 0 0 0 0 [0,1])) (DG 5 0)) (DL 4))) (DL 1))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 130 0 0 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 28 0 0 0 0 [0,1])) (DG 3 1)) (DL 4))) (DL 1))) (DF 5) (DF 4) (DF 5) (DF 3) (DF 5) (DF 3) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,2,1])) (DG 3 1)) (BP 1 (DN (SW 145 0 0 0 0 [0,2,1])) (DG 3 1))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 3) (TR (D (BS 0 (DL 4) (BP 0 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (TR (D (BS 0 (DL 4) (BP 0 (DG 2 0) (DG 2 0))))) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1372 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))))))) (DF 3) (SB (SW 7 0 0 0 0 [3,1])) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 24 0 0 0 0 [3,1])) (DF 3)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5])) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2])) (DF 3)) (DF 0) (SB (SW 4 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 1200 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1373 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1374 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 2) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))) (DF 3) (DF 2) (SB (SW 24 0 0 0 0 [3,1])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5])) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 185 0 0 0 0 [0,3,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 5) (DN (SW 65 0 0 0 0 [2,1]))) (DL 4)) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 65 1 0 0 0 [5,4])) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 208 1 0 0 0 [1,0,2,3])) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2))
]
private theorem sl28_ok : checkNarSlice certNarTbl 1205 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,5])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,5])) (DG 2 1)) (DL 4))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)))) (DF 4) (DF 4) (DF 5) (DF 3) (DF 4) (DF 3) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DG 5 0))) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [4,5])) (DR 4)) (DL 3)) (DG 2 0)))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 70 1 0 0 0 [3,4,5]))) (DG 2 0))))) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 70 1 0 0 0 [3,4,5])) (DR 4)) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 90 0 0 0 0 [1,2,3])) (DG 4 1)) (DL 5)) (DG 3 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 5 0) (DN (SW 1335 0 1 0 0 [1,0,2,3,4,5])))) (DR 1)) (DL 1))) (DF 1) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DG 3 0) (DG 2 0))))) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2))
]
private theorem sl29_ok : checkNarSlice certNarTbl 1211 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1335 0 1 0 0 [1,0,2,3,4,5])) (DG 2 1))) (DR 1)) (DL 1))) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [1,2])) (DF 1) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 33 1 0 0 0 [4,5])) (DG 3 1)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 5) (DG 3 1)) (DG 3 0)) (DR 1)) (BP 0 (BS 1 (BP 1 (DR 5) (DN (SW 1220 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0)) (DR 1)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 109 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [2,3,5])) (DG 3 1)) (DL 4)) (DR 1)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1330 1 0 0 0 [3,2,5,4,1,0])) (DG 4 0)) (DL 3)) (BS 1 (DG 4 1) (DL 3))) (DL 1))) (DF 4) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 5) (DN (SW 1592 1 0 0 0 [5,5,0,1,4,2,3]))) (DG 4 0)) (DG 3 0)))) (DF 5) (DF 5) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 5)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (SB (SW 22 1 0 0 0 [0,1])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 546 0 1 0 0 [1,2,3,5]))) (DG 3 0)) (DG 2 0)))) (DF 5) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 5)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (SB (SW 122 1 0 0 0 [0,1,2])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 549 0 1 0 0 [1,2,3,5]))) (DG 3 0)) (DG 2 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 3) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 1219 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 1233 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0)) (DR 1)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 121 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 1233 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0)) (DR 1)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 126 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DR 5)) (DL 4))))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (DL 5) (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1)))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DG 5 0) (DG 4 1)) (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1)))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 4 1)) (DG 4 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 287 0 1 0 0 [1,3,5])) (DG 3 1)) (DG 3 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 743 0 1 0 0 [1,2,3,5])) (DG 3 1)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 99 1 0 0 0 [1,0,2])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 1227 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 1149 0 1 0 0 [1,0,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 1) (DN (SW 71 0 0 0 0 [1,0,3]))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (DN (SW 180 1 0 0 0 [0,1,0,2]))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 4) (DN (SW 70 0 0 0 0 [1,0,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 10 0 0 0 0 [1,2]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,4,5])) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,4,5])) (DG 5 0)) (DL 3))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 59 1 0 0 0 [4,5])) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DN (SW 59 1 0 0 0 [4,5])) (DG 5 0)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 3) (DF 4) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 89 0 0 0 0 [0,2,3])) (DG 4 1)) (DG 4 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DN (SW 89 0 0 0 0 [0,2,3])) (DG 3 0)) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl32_ok : checkNarSlice certNarTbl 1234 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 89 0 0 0 0 [0,2,3])) (DG 4 1))) (DG 3 0)) (DL 0))) (DF 4) (TR (D (BS 0 (BP 0 (DN (SW 89 0 0 0 0 [0,2,3])) (DG 3 0)) (DL 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 838 0 1 0 0 [0,1,2,3,5])) (DG 3 1)) (DL 4)) (BS 1 (DG 3 0) (DL 4))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 59 1 0 0 0 [4,5])) (DG 5 0))) (DG 2 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,4,5])) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,4,5])) (DG 5 0)) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DN (SW 43 0 0 0 0 [1,2]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 173 1 0 0 0 [3,4,5])) (DG 5 0))) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 173 1 0 0 0 [3,4,5])) (DG 5 0)) (DG 2 0)) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl33_ok : checkNarSlice certNarTbl 1240 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 827 0 1 0 0 [1,2,3,4,5])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 189 0 0 0 0 [0,4,4,2])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 58 1 0 0 0 [4,5]))) (DG 2 0)) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 148 0 0 0 0 [0,1,2])) (DR 4)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 148 0 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 148 0 0 0 0 [0,1,2])) (DG 4 0)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 148 0 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 148 1 0 0 0 [3,4,5])) (DR 3)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 180 0 0 0 0 [1,0,1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 1247 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1090 0 1 0 0 [1,2,3,4,5])))) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,1,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1090 0 1 0 0 [1,2,3,4,5]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [1,4,3]))) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 848 0 1 0 0 [0,2,1,3,5])) (DG 3 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (DL 0)))) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1202 0 1 0 0 [0,2,1,3,4,5])))) (DG 1 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 546 0 1 0 0 [0,1,2,5]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 4)) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 1664 1 0 0 0 [4,5,0,0,3,2,1])) (DN (SW 532 0 1 0 0 [0,2,3,5]))) (DL 4))) (DL 0))) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,2])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,1,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1874 1 0 0 0 [4,4,5,0,0,3,2,1]))) (DL 4))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,1,2])))
]
private theorem sl35_ok : checkNarSlice certNarTbl 1255 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 89 0 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 90 0 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1203 0 1 2 3 [0,1,2,3,4,5])) (DN (SW 1169 1 0 0 0 [3,5,4,0,2,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1169 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1170 0 1 0 0 [0,1,2,3,4,5]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 127 0 0 0 0 [3,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 82 0 0 0 0 [3,0,1]))) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [0,1,3]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1169 1 0 0 0 [3,5,4,0,2,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1170 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 82 0 0 0 0 [3,0,1])) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1204 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 336 1 0 0 0 [3,5,4]))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,3])))
]
private theorem sl36_ok : checkNarSlice certNarTbl 1262 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1205 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1206 0 1 0 0 [0,1,2,3,4,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1171 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1172 0 1 0 0 [0,1,2,3,4,5]))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1414 0 1 0 0 [0,1,2,3,4,5]))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1302 1 0 0 0 [3,5,4,0,2,1]))) (DG 2 0))) (DL 0))) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 1 0 0 0 [1,0,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1207 0 1 2 3 [0,1,2,3,4,5])) (DN (SW 455 0 1 0 0 [1,2,5]))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 82 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1208 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 185 0 0 0 0 [0,3,1,2])) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl37_ok : checkNarSlice certNarTbl 1267 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DR 3)) (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DR 3))) (DG 2 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 1210 0 1 0 0 [0,1,2,3,5,4])) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1415 0 1 0 0 [0,1,2,3,5,4])) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 208 1 0 0 0 [1,0,3,2])) (DG 2 0)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 461 0 1 0 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 408 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 826 0 1 0 0 [0,1,2,3,5])) (DN (SW 532 0 1 0 0 [0,1,2,4]))) (DL 3))) (DL 0))) (SB (SW 72 0 0 0 0 [3,2,1])) (DF 3) (SB (SW 44 0 0 0 0 [3,1])) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 44 0 0 0 0 [3,1]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 81 1 0 0 0 [0,1,3]))),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 532 0 1 0 0 [0,1,2,3]))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))) (SB (SW 72 0 0 0 0 [3,2,1])) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [3,1])))
]
private theorem sl38_ok : checkNarSlice certNarTbl 1273 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DN (SW 149 1 0 0 0 [3,3,5]))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2]))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 4) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 2) (BP 1 (DG 5 0) (DN (SW 149 1 0 0 0 [2,2,5]))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 66 1 0 0 0 [3,1]))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 176 1 0 0 0 [3,5,4]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1029 0 1 0 0 [0,1,2,5,4]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,4,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 59 1 0 0 0 [4,5])) (DG 5 0))) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 3) (DF 4) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [2,4,5])) (DG 5 0)) (DG 3 1)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl39_ok : checkNarSlice certNarTbl 1278 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1664 0 1 0 0 [0,1,2,2,3,5,4])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 532 1 0 0 0 [2,5,3,1])) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [2,0,1])) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 485 1 0 0 0 [5,4,1])) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DN (SW 195 1 0 0 0 [2,3,4,5])) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1221 0 1 0 0 [0,1,2,3,4,5])) (DR 5)) (DL 4))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 109 1 0 0 0 [1,0,2])) (DR 2)) (DL 1))))) (DF 5) (DF 4) (DF 5) (DF 3) (DF 4) (DF 3) (DF 4) (DF 5)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (DN (SW 70 0 0 0 0 [0,1,2])) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 70 0 0 0 0 [0,1,2])) (DR 4)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 70 0 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl40_ok : checkNarSlice certNarTbl 1286 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 4 0 0 0 0 [1,2]))) (DL 3))) (DL 0))) (SB (SW 97 0 0 0 0 [3,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DN (SW 793 0 1 0 0 [0,1,2,3,4]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 695 0 1 0 0 [1,2,3,5])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 91 0 0 0 0 [4,0,2])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [4,5])) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 784 0 1 0 0 [1,2,3,4])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [1,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 39 0 0 0 0 [1,2])) (DG 5 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 5 0 0 0 0 [1,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 1293 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 39 0 0 0 0 [1,2])) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [1,4])) (DR 3)) (BP 1 (DN (SW 809 0 1 0 0 [0,1,2,3,5])) (DR 3))) (DR 0)) (DL 0))) (DF 2) (SB (SW 99 0 0 0 0 [3,0,2])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,3])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [1,4])) (DR 2)) (BP 1 (DN (SW 809 1 0 0 0 [2,5,4,0,1])) (DR 2))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 0 0 0 0 [1,2,3])) (DR 5)) (DG 4 0)) (DG 3 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 0 0 0 0 [1,2,3])) (DR 5)) (DL 4)) (DG 3 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 271 1 0 0 0 [4,5,2])) (DR 4)) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 5)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 612 1 0 0 0 [3,4,5,2])) (DR 4)) (DL 3))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 110 1 0 0 0 [0,1,2])) (DR 1)) (DL 0))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))
]
private theorem sl42_ok : checkNarSlice certNarTbl 1301 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 4)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 180 0 0 0 0 [1,0,1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 180 0 0 0 0 [1,0,1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 4 0) (DN (SW 180 0 0 0 0 [1,0,1,2]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 3)) (BP 1 (DN (SW 71 1 0 0 0 [4,3,5])) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 687 0 1 0 0 [0,2,4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 687 0 1 0 0 [0,2,3,5])) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl43_ok : checkNarSlice certNarTbl 1308 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 180 1 0 0 0 [4,3,4,5])) (DR 3)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 219 0 1 0 0 [2,5])) (DR 4)) (DL 3)) (DG 2 0)) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5])) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 70 1 0 0 0 [3,4,5])) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (DR 2)) (BP 1 (DN (SW 70 1 0 0 0 [3,2,5])) (DR 2)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 4) (BP 1 (DN (SW 231 1 0 0 0 [3,5,2])) (DR 3)))) (DL 0))) (DF 3) (SB (SW 91 0 0 0 0 [3,1,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl44_ok : checkNarSlice certNarTbl 1316 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 0 0 0 0 [1,2,3])) (DR 4)) (DG 5 1)) (DG 3 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 4 1) (DN (SW 187 0 0 0 0 [0,1,3,2])))) (DR 1)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1219 0 1 0 0 [0,1,2,3,4,5])))) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 826 1 0 0 0 [3,5,4,0,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 532 1 0 0 0 [3,5,4,2])) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 81 0 0 0 0 [3,0,1])) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 4 1 0 0 0 [1,2])) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 545 0 1 0 0 [0,1,2,5]))) (DL 3))) (DL 0))) (SB (SW 72 0 0 0 0 [3,2,1])) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 44 0 0 0 0 [3,1]))) (SB (SW 72 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DN (SW 849 0 1 0 0 [0,1,2,3,5]))))) (DL 0))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (SB (SW 59 1 0 0 0 [2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 849 0 1 0 0 [0,1,2,3,5])) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl45_ok : checkNarSlice certNarTbl 1323 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 5 1) (DL 4)) (DG 2 0)) (DL 1))) (DF 3) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 4 1) (DG 4 1)) (DG 2 0)) (DL 1))) (DF 3) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 841 0 1 0 0 [0,1,2,3,4])) (DR 4))) (DR 1)))) (DF 3) (SB (SW 71 0 0 0 0 [4,1,3])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (SB (SW 71 1 0 0 0 [0,1,2])) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 43 1 0 0 0 [3,5])) (DG 2 1)))) (DL 1))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 999 0 1 0 0 [0,1,2,3,4])) (DR 4)))) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DR 4)))))) (DF 3) (SB (SW 91 0 0 0 0 [1,4,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (SB (SW 49 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1000 0 1 0 0 [0,1,2,3,4]))))) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl46_ok : checkNarSlice certNarTbl 1330 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 667 0 1 0 0 [0,1,2,5]))) (BP 1 (DR 3) (DG 5 0)))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 114 0 0 0 0 [0,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 40 0 0 0 0 [0,3]))) (SB (SW 114 1 0 0 0 [1,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 40 1 0 0 0 [1,0]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 9 0 0 0 0 [1,2]))) (DG 3 0)) (DR 1)) (DL 1))) (SB (SW 193 0 0 0 0 [4,1,2,3])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 9 0 0 0 0 [1,2])) (DG 3 1))) (DR 1)) (DL 1))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 220 0 1 0 0 [2,3])) (DG 3 1))) (DG 2 0)) (DL 1))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 220 0 1 0 0 [1,3])) (DG 3 1))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 484 0 1 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 921 0 1 0 0 [0,2,3,4,5]))) (DG 3 0))) (DL 0))) (SB (SW 121 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 197 1 0 0 0 [1,0,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 1338 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 5 0) (DN (SW 877 0 1 0 0 [1,0,2,3,5]))) (DG 2 0))) (DL 0))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1291 0 1 0 0 [1,0,2,3,4,5]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1292 0 1 0 0 [1,0,2,3,4,5])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 918 0 1 0 0 [0,2,3,4,5]))) (DG 3 0))) (DL 0))) (SB (SW 122 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (SB (SW 22 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 684 0 1 0 0 [1,2,3,5])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DN (SW 918 0 1 0 0 [0,1,2,3,5])) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 46 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 918 0 1 0 0 [0,1,2,3,5]))) (DG 2 0))) (DL 0))) (SB (SW 22 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 22 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 1345 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 921 0 1 0 0 [0,1,2,3,5]))) (DG 2 0))) (DL 0))) (SB (SW 126 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 126 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1318 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 105 0 0 0 0 [0,3,2])) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1319 0 1 2 3 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 176 1 0 0 0 [3,5,4]))) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1320 0 1 0 0 [0,1,2,4,3,5]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DN (SW 575 0 1 0 0 [0,1,2,4]))))) (DL 0))) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 3) (DF 2)) (SB (SW 42 1 0 0 0 [1,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 884 0 1 0 0 [0,1,2,3,5])) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 3) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3)) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 1353 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DN (SW 583 0 1 0 0 [0,2,3,5]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 885 0 1 0 0 [0,1,2,3,5]))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 131 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 886 0 1 0 0 [0,1,2,3,5])) (DG 5 0)))) (DL 0))) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 887 0 1 0 0 [0,1,2,3,5]))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1234 0 1 0 0 [1,0,2,3,4,5])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 218 1 0 0 0 [5,4])) (DG 4 1)) (DG 4 0)) (BS 1 (BP 1 (DN (SW 942 0 1 0 0 [0,1,3,4,5])) (DG 4 1)) (DG 4 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 112 1 0 0 0 [3,4,5])) (DG 5 0)) (DL 3))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5))
]
private theorem sl50_ok : checkNarSlice certNarTbl 1360 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 722 1 0 0 0 [3,5,4,2])) (DR 3)) (DL 3)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,4,5])) (DG 5 0)) (DL 3)) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 59 1 0 0 0 [4,5])) (DG 5 0))) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 65 1 0 0 0 [5,4])) (DG 4 0))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 3) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 58 1 0 0 0 [4,5]))) (DL 3)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1327 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 789 0 1 0 0 [1,2,4,5])) (DG 5 0)) (BP 1 (DN (SW 1328 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 1 0)) (DL 0))) (DF 5) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 3) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 1367 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 476 1 0 0 0 [5,4,1]))) (BP 1 (DG 2 1) (DN (SW 1329 0 1 0 0 [0,1,2,3,4,5])))) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 924 0 1 0 0 [1,2,3,4,5])))) (DR 1)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1383 0 1 0 0 [0,1,2,3,4,5])) (DG 3 1)))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DN (SW 210 0 0 0 0 [0,1,4,3,2]))) (DL 1)))) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1143 0 1 0 0 [1,0,2,3,4,5]))))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 195 0 0 0 0 [0,1,2,3]))) (DL 4)) (DR 1)) (DL 0))) (SB (SW 140 0 0 0 0 [0,1,4])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 195 0 0 0 0 [0,1,2,3])) (DG 4 0)) (BP 1 (DG 5 0) (DG 4 0))) (DR 1)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 958 0 1 0 0 [0,1,2,3,5])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl52_ok : checkNarSlice certNarTbl 1374 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 627 0 1 0 0 [0,2,3,5])) (DG 3 1)) (BP 1 (DG 4 0) (DG 3 1))) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1339 0 1 0 0 [0,1,2,3,4,5])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 210 0 0 0 0 [0,1,4,3,2])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 956 0 1 0 0 [0,1,2,3,4])) (DG 3 1))) (DR 1)) (DL 0))) (DF 3) (SB (SW 210 0 0 0 0 [0,1,4,3,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 960 0 1 0 0 [0,2,1,3,5])) (DG 3 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1342 0 1 0 0 [0,2,1,3,4,5])) (DG 3 1))) (DG 1 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 218 1 0 0 0 [5,3])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1030 0 1 0 0 [0,2,3,4,5])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (BS 1 (DG 3 0) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 951 0 1 0 0 [0,1,2,3,4]))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 1381 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1334 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [1,4,3]))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 460 1 0 0 0 [5,4,1])) (DN (SW 487 0 1 0 0 [1,2,4])))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [2,3,5])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DR 1)) (DL 0)))) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 1) (TR (FR 1 (D (BS 1 (DL 0) (DL 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4)))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 4 0) (DR 2)) (DL 3))) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 70 1 0 0 0 [3,2,5])) (DR 2)) (DL 3))))) (DF 4) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DN (SW 1273 1 0 0 0 [3,5,4,0,1,2]))) (DG 2 0))))) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DR 2)) (BP 1 (DG 4 0) (DR 2)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DR 2)) (BP 1 (DN (SW 180 1 0 0 0 [3,2,3,5])) (DR 2)))))) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))
]
private theorem sl54_ok : checkNarSlice certNarTbl 1389 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 180 1 0 0 0 [4,3,4,5])) (DG 2 1)) (DG 2 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (DN (SW 890 1 0 0 0 [2,5,4,3,1]))) (DL 2))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DN (SW 180 1 0 0 0 [4,3,4,5]))) (DG 2 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 180 1 0 0 0 [4,3,4,5])) (DG 2 1)) (DG 2 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 2 1)) (DG 2 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [2,5,4])) (DG 3 0)) (DL 2))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 70 0 0 0 0 [0,1,2]))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 149 1 0 0 0 [3,3,5]))) (DG 2 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 3) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5))
]
private theorem sl55_ok : checkNarSlice certNarTbl 1396 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DN (SW 70 0 0 0 0 [0,1,2]))) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 184 0 0 0 0 [1,0,4,2]))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1090 0 1 0 0 [1,2,3,4,5]))))) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 199 1 0 0 0 [0,1,1,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DN (SW 383 1 0 0 0 [3,5,4])) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DN (SW 735 1 0 0 0 [3,5,4,2])) (DG 2 1)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 71 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1112 0 1 0 0 [1,2,3,4,5])) (DG 3 1))) (DR 0)))) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DN (SW 202 1 0 0 0 [0,0,1,2])) (DR 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 51 0 0 0 0 [1,3])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 43 0 0 0 0 [0,2])) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 42 1 0 0 0 [3,4])) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 42 1 0 0 0 [3,4])) (DG 2 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 200 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl56_ok : checkNarSlice certNarTbl 1404 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 173 1 0 0 0 [3,4,5])) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 173 1 0 0 0 [3,4,5])) (DG 2 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 1147 0 1 0 0 [1,0,2,3,4,5])) (DR 3)) (DL 3)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 433 0 1 0 0 [1,2,3])) (DG 3 1))) (DR 0)))) (DF 3) (TR (D (BS 0 (DL 1) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (TR (FR 1 (D (BS 1 (DL 1) (BP 1 (DN (SW 57 1 0 0 0 [0,2])) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 2 1)) (BP 1 (DN (SW 218 1 0 0 0 [5,2])) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [1,4])) (DR 3)) (BP 1 (DN (SW 809 0 1 0 0 [0,1,2,3,5])) (DR 3))) (DR 0)))) (DF 2) (SB (SW 71 0 0 0 0 [3,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [3,0,3,1])) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 71 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (SB (SW 180 1 0 0 0 [0,1,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 497 0 1 0 0 [1,2,5])) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 230 1 0 0 0 [3,4,0])) (DR 3))) (DR 0)))) (DF 2) (SB (SW 180 0 0 0 0 [3,0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 1410 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 65 1 0 0 0 [5,4])) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 208 1 0 0 0 [1,0,2,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 1) (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 1409 0 1 0 0 [0,1,2,3,5,4])) (DG 2 1)))))) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1409 0 1 0 0 [0,1,2,3,5,4])) (DG 2 1)) (DG 2 0))))) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 71 0 0 0 0 [1,0,2]))) (DG 3 0))) (DL 1))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1096 1 0 0 0 [4,5,3,2,1])) (DG 3 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 169 1 0 0 0 [0,1,2])) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 396 1 0 0 0 [3,5,4])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 469 1 0 0 0 [5,4,1])) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl58_ok : checkNarSlice certNarTbl 1415 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 755 1 0 0 0 [3,5,4,1])) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,3])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 70 0 0 0 0 [1,0,3])) (DR 5)) (DG 4 0)) (DR 0)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4)) (DG 3 0)) (DR 0)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 4))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 687 0 1 0 0 [0,2,4,5])) (DR 4)) (DG 3 0)) (DR 0)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5])) (DR 3))) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 209 0 0 0 0 [0,0,3,1,2])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,1,0,3,2])) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 1422 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 746 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 70 1 0 0 0 [3,4,5])) (DR 4)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 251 1 0 0 0 [3,5,1])) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 631 0 1 0 0 [0,1,4,5])) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DR 1)) (BP 0 (DG 2 0) (DR 1)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 148 0 0 0 0 [0,1,2])) (DR 4)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 148 0 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 148 0 0 0 0 [0,1,2])) (DG 4 0)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 4)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 1429 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 176 1 0 0 0 [3,5,4]))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1874 1 0 0 0 [4,4,5,0,0,3,2,1]))) (DL 4)) (DR 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1170 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 71 1 0 0 0 [0,1,2])) (DR 1)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1173 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 176 1 0 0 0 [3,5,4])))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl61_ok : checkNarSlice certNarTbl 1437 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 176 1 0 0 0 [3,5,4]))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 198 0 0 0 0 [0,1,1,2])) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1249 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1250 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1251 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1252 0 1 0 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1253 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1262 0 1 0 0 [0,2,1,3,4,5])) (DG 5 0)) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 1445 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 904 0 1 0 0 [0,1,3,5,4])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1284 0 1 0 0 [0,1,2,3,5,4])) (DG 4 0))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1258 0 1 0 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1324 0 1 0 0 [0,0,1,2,3,4])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 578 0 1 0 0 [0,1,2,3])) (DG 5 0)) (BP 1 (DN (SW 1278 0 1 0 0 [0,1,2,3,4,5])) (DG 4 0))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 108 0 0 0 0 [0,1,2])) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 580 0 1 0 0 [0,1,2,3])) (DG 5 0)) (BP 1 (DN (SW 1279 0 1 0 0 [0,1,2,3,4,5])) (DG 4 0))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [2,0,1])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 1409 0 1 0 0 [0,1,2,3,5,4])) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 724 1 0 0 0 [3,5,4,1])) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 1453 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 3 1) (DN (SW 1392 0 1 0 0 [0,1,2,3,5,4])))) (DR 1)) (DL 1))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 156 0 0 0 0 [0,2,1])) (DG 5 0)) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1061 0 1 0 0 [0,2,3,4,5]))) (DG 3 0))) (BP 0 (DR 0) (DG 2 0)))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1424 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 58 0 0 0 0 [1,2])) (DG 5 0)))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1428 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1591 0 1 0 0 [0,0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DN (SW 209 0 0 0 0 [0,0,3,1,2]))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1430 0 1 0 0 [0,1,2,4,3,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 1460 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 856 1 0 0 0 [4,0,1,3,2])) (DG 3 1)))) (DL 0))) (DF 3) (SB (SW 121 0 0 0 0 [4,0,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1433 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1434 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1435 0 1 0 0 [0,1,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 856 1 0 0 0 [4,0,1,3,2])) (DG 3 1)))) (DL 0))) (DF 3) (SB (SW 126 0 0 0 0 [4,1,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1048 1 0 0 0 [3,5,4,1,2]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1440 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DN (SW 159 0 0 0 0 [0,3,2]))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (DN (SW 159 1 0 0 0 [1,0,2]))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 1468 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 886 0 1 0 0 [0,1,2,3,5])) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1393 1 0 0 0 [5,4,0,1,3,2])) (DG 3 1)))) (DL 1))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DG 3 1) (BP 1 (DN (SW 176 1 0 0 0 [2,5,4])) (DG 4 0)))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1274 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1275 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 630 0 1 0 0 [1,0,3,4])) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 121 0 0 0 0 [1,0,3])) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 631 0 1 0 0 [1,0,4,5])) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 972 0 1 0 0 [1,0,3,4,5])) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 1475 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1465 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DN (SW 1273 1 0 0 0 [3,5,4,0,1,2]))) (DG 2 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1023 0 1 0 0 [0,1,2,3,5])) (DG 3 1)))))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1113 0 1 0 0 [1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 1528 1 0 0 0 [3,2,5,4,0,1])) (DR 2))) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [0,2])) (DF 0)) (DF 2) (SB (SW 172 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1210 0 1 0 0 [0,1,2,3,5,4])) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1415 0 1 0 0 [0,1,2,3,5,4])) (DG 4 0)) (DG 2 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1516 1 0 0 0 [4,5,0,1,3,2])) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 1483 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1132 1 0 0 0 [3,5,4,2,1]))) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 125 1 0 0 0 [0,1,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1503 0 1 0 0 [1,0,2,3,4,5])) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3)) (DF 0) (SB (SW 172 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1109 0 1 0 0 [1,0,2,3,4])))) (DR 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 203 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1535 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 5 0) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0))) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 1162 0 1 0 0 [0,1,2,3,4,5])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 1490 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DN (SW 65 0 0 0 0 [2,1])))) (DG 1 0)))) (DF 3) (SB (SW 176 0 0 0 0 [4,3,2])) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 4 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 1497 sl69 = true := rfl

theorem nar_part2_ok : ∀ i, 1000 ≤ i → i < 1500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 1255
  · 
    by_cases h1 : i < 1131
    · 
      by_cases h2 : i < 1064
      · 
        by_cases h3 : i < 1033
        · 
          by_cases h4 : i < 1016
          · 
            by_cases h5 : i < 1008
            · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 1008; omega)
            · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 1016; omega)
          · 
            by_cases h6 : i < 1024
            · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 1024; omega)
            · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 1033; omega)
        · 
          by_cases h7 : i < 1049
          · 
            by_cases h8 : i < 1041
            · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 1041; omega)
            · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 1049; omega)
          · 
            by_cases h9 : i < 1057
            · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 1057; omega)
            · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 1064; omega)
      · 
        by_cases h10 : i < 1094
        · 
          by_cases h11 : i < 1079
          · 
            by_cases h12 : i < 1071
            · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 1071; omega)
            · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 1079; omega)
          · 
            by_cases h13 : i < 1087
            · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 1087; omega)
            · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 1094; omega)
        · 
          by_cases h14 : i < 1109
          · 
            by_cases h15 : i < 1101
            · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 1101; omega)
            · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 1109; omega)
          · 
            by_cases h16 : i < 1117
            · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 1117; omega)
            · 
              by_cases h17 : i < 1124
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 1124; omega)
              · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 1131; omega)
    · 
      by_cases h18 : i < 1193
      · 
        by_cases h19 : i < 1159
        · 
          by_cases h20 : i < 1146
          · 
            by_cases h21 : i < 1138
            · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 1138; omega)
            · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 1146; omega)
          · 
            by_cases h22 : i < 1152
            · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 1152; omega)
            · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 1159; omega)
        · 
          by_cases h23 : i < 1171
          · 
            by_cases h24 : i < 1165
            · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 1165; omega)
            · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 1171; omega)
          · 
            by_cases h25 : i < 1178
            · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 1178; omega)
            · 
              by_cases h26 : i < 1186
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 1186; omega)
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 1193; omega)
      · 
        by_cases h27 : i < 1219
        · 
          by_cases h28 : i < 1205
          · 
            by_cases h29 : i < 1200
            · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 1200; omega)
            · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 1205; omega)
          · 
            by_cases h30 : i < 1211
            · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 1211; omega)
            · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 1219; omega)
        · 
          by_cases h31 : i < 1234
          · 
            by_cases h32 : i < 1227
            · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 1227; omega)
            · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 1234; omega)
          · 
            by_cases h33 : i < 1240
            · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 1240; omega)
            · 
              by_cases h34 : i < 1247
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 1247; omega)
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 1255; omega)
  · 
    by_cases h35 : i < 1374
    · 
      by_cases h36 : i < 1308
      · 
        by_cases h37 : i < 1278
        · 
          by_cases h38 : i < 1267
          · 
            by_cases h39 : i < 1262
            · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 1262; omega)
            · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 1267; omega)
          · 
            by_cases h40 : i < 1273
            · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 1273; omega)
            · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 1278; omega)
        · 
          by_cases h41 : i < 1293
          · 
            by_cases h42 : i < 1286
            · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 1286; omega)
            · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 1293; omega)
          · 
            by_cases h43 : i < 1301
            · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 1301; omega)
            · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 1308; omega)
      · 
        by_cases h44 : i < 1338
        · 
          by_cases h45 : i < 1323
          · 
            by_cases h46 : i < 1316
            · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 1316; omega)
            · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 1323; omega)
          · 
            by_cases h47 : i < 1330
            · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 1330; omega)
            · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 1338; omega)
        · 
          by_cases h48 : i < 1353
          · 
            by_cases h49 : i < 1345
            · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 1345; omega)
            · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 1353; omega)
          · 
            by_cases h50 : i < 1360
            · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 1360; omega)
            · 
              by_cases h51 : i < 1367
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 1367; omega)
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 1374; omega)
    · 
      by_cases h52 : i < 1437
      · 
        by_cases h53 : i < 1404
        · 
          by_cases h54 : i < 1389
          · 
            by_cases h55 : i < 1381
            · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 1381; omega)
            · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 1389; omega)
          · 
            by_cases h56 : i < 1396
            · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 1396; omega)
            · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 1404; omega)
        · 
          by_cases h57 : i < 1415
          · 
            by_cases h58 : i < 1410
            · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 1410; omega)
            · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 1415; omega)
          · 
            by_cases h59 : i < 1422
            · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 1422; omega)
            · 
              by_cases h60 : i < 1429
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 1429; omega)
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 1437; omega)
      · 
        by_cases h61 : i < 1468
        · 
          by_cases h62 : i < 1453
          · 
            by_cases h63 : i < 1445
            · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 1445; omega)
            · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 1453; omega)
          · 
            by_cases h64 : i < 1460
            · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 1460; omega)
            · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 1468; omega)
        · 
          by_cases h65 : i < 1483
          · 
            by_cases h66 : i < 1475
            · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 1475; omega)
            · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 1483; omega)
          · 
            by_cases h67 : i < 1490
            · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 1490; omega)
            · 
              by_cases h68 : i < 1497
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 1497; omega)
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 1500; omega)

end NarP02

end XYXAvoid
