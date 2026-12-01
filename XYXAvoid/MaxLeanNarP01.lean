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
# Shared Narayana Library Verification Part 1 (states 500..999)
-/

@[expose] public section

namespace XYXAvoid

section NarP01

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
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [2,3])) (DR 2)) (DL 2)) (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [2,3])) (DR 2)) (DL 2))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DR 3)))) (BP 0 (DR 1) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (DG 1 0)) (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (DN (SW 238 0 1 0 0 [0,1,2])) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (DG 3 0) (DG 2 0)) (DL 1))) (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (DG 3 0) (DN (SW 595 1 0 0 0 [1,3,2,0]))) (DL 1))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (DR 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 511 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 76 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 78 0 1 2 3 [0,1,2])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DG 3 0) (DR 2)))))) (DF 2) (SB (SW 39 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 622 0 1 0 0 [1,0,2,3])) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 0)) (DL 1))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (DL 1)))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (DG 1 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 617 1 0 0 0 [3,1,0,2])) (DG 2 1)) (DL 3)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (DL 1)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 590 1 0 0 0 [3,1,0,2])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 1))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 520 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 623 0 1 0 0 [1,0,2,3])) (DG 2 0)) (BP 1 (DG 3 0) (DG 2 0))) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 0 0) (DG 0 0)) (BP 1 (DG 1 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 83 0 0 0 0 [0,1,2])) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 33 0 0 0 0 [0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1 0 0 0 0 [0,1])) (DR 3)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 33 0 0 0 0 [0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 25 0 0 0 0 [0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 87 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 24 0 0 0 0 [0,1])) (DG 3 0)) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 24 0 0 0 0 [0,1])) (DR 3)) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 39 0 0 0 0 [0,1]))) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 529 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [0,1])) (DR 2)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 669 0 1 0 0 [0,1,2,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 302 0 1 0 0 [0,1,2])))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 1)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 1)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 1)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 1)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 817 0 1 0 0 [1,0,2,3,3]))) (DG 2 0))) (DL 1))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 7 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 7 0 0 0 0 [3,1]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 536 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 503 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 21 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 21 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (SB (SW 43 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 43 0 0 0 0 [3,1]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 43 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (SB (SW 43 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (SB (SW 43 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 43 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 545 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DR 3)) (BP 1 (DG 1 1) (DR 3)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 9 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 2 0) (DG 2 0))) (DL 1))) (SB (SW 11 0 0 0 0 [1,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 1) (DG 3 1))) (DL 1))) (SB (SW 6 0 0 0 0 [1,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 1)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 1)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DL 3)) (DR 1)) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 416 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DR 1)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 46 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 2 1))))) (SB (SW 32 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DL 2))))) (SB (SW 5 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 553 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 38 0 0 0 0 [0,1])) (DR 2)) (DL 2))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 43 0 0 0 0 [3,1])) (DF 2)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 43 0 0 0 0 [3,1])) (DF 2)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 39 0 0 0 0 [0,1]))) (DL 3)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DR 2)) (BP 1 (DN (SW 42 1 0 0 0 [2,3])) (DR 2))) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 317 0 1 0 0 [1,2,3])) (DR 3)) (DG 2 0)) (DR 1)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DR 3) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl7_ok : checkNarSlice certNarTbl 562 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 8 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8 0 0 0 0 [3,1]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 109 0 0 0 0 [0,3,3])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 542 0 1 2 3 [0,1,2,3])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 454 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 217 0 1 0 0 [1,2])) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DR 3)) (DL 3)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 251 1 0 0 0 [2,3,1])) (DN (SW 273 1 0 0 0 [2,3,1]))) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (SB (SW 99 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 108 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl8_ok : checkNarSlice certNarTbl 571 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (SB (SW 44 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 318 1 0 0 0 [2,3,1])) (DR 2)) (DL 2)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 553 0 1 0 0 [0,1,2,3])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 328 0 1 0 0 [0,1,3])) (DG 1 1)) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 244 0 1 0 0 [0,1,3])) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DN (SW 218 1 0 0 0 [3,1])) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,2]))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [2,3])) (DR 2)) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [0,1])) (DR 0)) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [1,2])) (DR 3)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl9_ok : checkNarSlice certNarTbl 580 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 327 1 0 0 0 [2,3,1])) (DR 2)) (DL 2))) (DL 0))) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [2,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 6 0 0 0 0 [0,1])) (DF 2) (DF 2) (DF 1) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 309 0 1 0 0 [0,2,3])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 513 0 1 0 0 [1,0,2,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 43 0 0 0 0 [0,1])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [0,1])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [0,1])) (DR 3)) (BP 1 (DN (SW 42 0 0 0 0 [0,1])) (DR 3))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 42 0 0 0 0 [0,1])) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 589 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DR 0)) (BP 1 (DG 1 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 230 1 0 0 0 [1,3,0])) (DR 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 12 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 555 0 1 0 0 [0,1,2,3])) (DG 2 1)) (DL 3)) (DR 1)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 11 0 0 0 0 [1,2])) (DR 1)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 556 0 1 2 3 [0,1,2,3])) (DG 3 0)) (DL 2)) (DR 1)) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 26 0 0 0 0 [1,2])) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2]))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 557 1 0 0 0 [2,2,3,0])) (DR 2)) (DL 2)) (DR 1)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 321 1 0 0 0 [2,3,1])) (DR 2)) (DL 2)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 597 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 16 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))) (DL 0))) (SB (SW 15 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 329 1 0 0 0 [2,3,1])) (DR 2)) (DL 2)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (SB (SW 56 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0) (SB (SW 102 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 1)) (SB (SW 15 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DR 2) (DG 1 1)) (DL 2))) (DL 0))) (SB (SW 15 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)) (SB (SW 42 1 0 0 0 [1,2])) (DF 0) (DF 1) (DF 0) (SB (SW 41 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DR 3) (DG 2 1)) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 2 1)) (BP 1 (DR 3) (DG 2 1))) (DR 1)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 1)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (SB (SW 40 1 0 0 0 [1,0])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 2 0) (BP 1 (DN (SW 671 0 1 0 0 [0,1,2,3])) (DG 2 1)))) (DL 1))) (DF 2) (SB (SW 110 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1))
]
private theorem sl12_ok : checkNarSlice certNarTbl 605 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 432 0 1 0 0 [1,2,3]))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 1))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (SB (SW 6 1 0 0 0 [1,0]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 432 0 1 0 0 [1,2,3])) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 1))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DG 3 1)) (DG 1 0)) (BP 0 (BS 1 (DG 3 1) (DG 3 1)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 3 1))))) (DF 3) (DF 3) (DF 3) (DF 2) (SB (SW 24 0 0 0 0 [2,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))) (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))))) (DF 0) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (DF 3)) (DF 3) (DF 2) (DF 2) (DF 1) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))) (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))))) (DF 0) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (DG 3 0) (DG 2 0)) (DG 2 1))) (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 2 1))))) (DF 0) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DG 2 1)))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 24 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl13_ok : checkNarSlice certNarTbl 613 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 2 0) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 2 1) (DG 2 1))) (DL 1))) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 3) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 44 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 43 1 0 0 0 [2,3])) (DR 2)) (DL 2)) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 2 1) (DN (SW 12 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (SB (SW 121 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 0) (DN (SW 12 0 0 0 0 [0,1]))) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl14_ok : checkNarSlice certNarTbl 622 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 12 0 0 0 0 [0,1])) (DR 2)) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 2) (DN (SW 12 0 0 0 0 [0,1]))) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 0) (DG 2 0)) (DG 2 1))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 4 1 0 0 0 [2,3]))) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 4 1 0 0 0 [2,3]))) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 21 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 21 0 0 0 0 [0,1])) (DR 3)) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 632 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (DG 3 1)) (BS 1 (DL 2) (BP 1 (DR 1) (DN (SW 599 0 1 0 0 [0,2,2,3]))))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 2 1)) (BS 1 (DG 2 1) (DG 2 1))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DN (SW 4 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DR 3)) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DN (SW 4 0 0 0 0 [0,1]))) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DN (SW 4 0 0 0 0 [0,1]))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DR 2)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 93 0 0 0 0 [2,0,1])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 642 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (SB (SW 167 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 42 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 0) (DF 0) (SB (SW 94 1 0 0 0 [0,0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 33 0 0 0 0 [0,2])) (DF 1) (DF 1) (SB (SW 33 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DG 2 0) (DG 3 0)))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 7 0 0 0 0 [0,1])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 7 0 0 0 0 [0,1])) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 309 0 1 0 0 [0,1,2])) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,2])) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 3) (DN (SW 12 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 650 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 21 0 0 0 0 [0,1])) (DG 3 0)) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 132 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 132 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 21 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 5 1 0 0 0 [2,3])) (DG 3 0)) (DL 2)) (DG 1 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 503 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 659 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (DN (SW 220 0 1 0 0 [1,2])) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 38 0 0 0 0 [0,1]))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 38 0 0 0 0 [0,1])) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DN (SW 33 0 0 0 0 [0,1])))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 611 0 1 0 0 [1,0,2,3])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 140 1 0 0 0 [0,1,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 557 0 1 0 0 [1,1,2,3]))) (DG 2 0)) (DR 1)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0))) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2]))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 313 1 0 0 0 [3,1,2])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl19_ok : checkNarSlice certNarTbl 668 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 328 1 0 0 0 [2,3,1])) (DR 2)) (DL 2)) (DR 1)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 618 1 0 0 0 [3,0,1,2])) (DG 2 1)) (DL 3)) (DR 1)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 624 0 1 0 0 [0,1,2,3])) (DG 2 1)) (DG 2 0)) (DR 1)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 1) (DL 2))) (DL 0))) (SB (SW 44 0 0 0 0 [2,1])) (DF 2) (DF 2) (SB (SW 44 0 0 0 0 [2,1])) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 3) (BP 1 (DR 3) (DN (SW 45 0 0 0 0 [1,2]))))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 2) (DG 3 1))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 41 0 0 0 0 [0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 676 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [0,1])) (DR 3)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [0,1])) (DR 3)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DR 2)) (BP 1 (DN (SW 42 0 0 0 0 [0,1])) (DR 2))) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 484 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (DG 3 0))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 6 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (BP 1 (DG 2 0) (DR 1))) (DR 0)) (BP 0 (BS 1 (DG 2 1) (BP 1 (DG 3 0) (DR 1))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 29 0 0 0 0 [0,1]))) (DL 3)) (DR 0)) (DL 1))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 29 0 0 0 0 [0,1])) (DG 2 1)) (DL 3)) (DR 0)) (DL 1))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 685 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (SB (SW 4 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4 0 0 0 0 [3,1])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (SB (SW 153 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 4 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4 0 0 0 0 [3,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 12 0 0 0 0 [3,0])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [3,0])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (SB (SW 12 0 0 0 0 [3,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 26 0 0 0 0 [3,0])) (DF 2) (DF 2) (SB (SW 26 0 0 0 0 [3,0])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 694 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 3 0) (DR 2))) (DR 0)))) (DF 2) (SB (SW 38 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 54 0 0 0 0 [3,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 160 1 0 0 0 [2,2,3])))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 202 1 0 0 0 [0,0,1,2])) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [0,2])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 330 0 1 0 0 [0,2,3]))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 517 1 0 0 0 [1,3,2,0])) (DG 3 0)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl23_ok : checkNarSlice certNarTbl 702 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (BP 1 (DG 3 0) (DR 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (BP 1 (DG 3 0) (DR 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 570 0 1 0 0 [0,1,2,3])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 236 1 0 0 0 [3,0,2])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 573 0 1 0 0 [0,1,2,3])) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 3 0) (DR 2))) (DR 0)))) (DF 2) (SB (SW 38 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 2) (DG 2 0)) (BP 1 (DR 2) (DG 2 0))) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)))) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2))
]
private theorem sl24_ok : checkNarSlice certNarTbl 711 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)))) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 317 1 0 0 0 [2,3,0])) (DR 2))) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 3 0) (DR 2))) (DR 0)))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 461 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 369 1 0 0 0 [3,2,1])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 464 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 45 1 0 0 0 [2,3]))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 58 1 0 0 0 [2,3])) (DN (SW 52 1 0 0 0 [1,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DG 3 0) (DR 2)))))) (DF 2) (SB (SW 39 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 345 0 1 0 0 [0,1,3])) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl25_ok : checkNarSlice certNarTbl 720 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 160 1 0 0 0 [2,2,3]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DR 1) (DN (SW 160 1 0 0 0 [1,1,3]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DN (SW 42 1 0 0 0 [1,3])) (DR 1)))) (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DG 2 0) (DR 1)))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 42 1 0 0 0 [2,3])) (DR 2))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (DN (SW 726 0 1 0 0 [0,1,3,2]))) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [3,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 729 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (DG 1 0)))) (SB (SW 42 0 0 0 0 [2,1])) (DF 2) (SB (SW 42 0 0 0 0 [2,1])) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [2,1]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 1) (BP 1 (DR 1) (DN (SW 757 0 1 0 0 [0,1,2,3])))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 56 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 469 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 397 0 1 0 0 [0,1,2]))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (SB (SW 71 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 398 0 1 0 0 [0,1,2])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 399 0 1 0 0 [0,1,2])) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 739 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 65 1 0 0 0 [3,2])) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [3,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (SB (SW 42 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (SB (SW 18 0 0 0 0 [3,0])) (DF 2) (DF 2) (SB (SW 18 0 0 0 0 [3,0])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DN (SW 747 0 1 0 0 [0,1,2,3]))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 748 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DG 2 0) (DG 2 0)))) (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DN (SW 747 1 0 0 0 [1,3,2,0])) (DG 2 0)))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 62 0 0 0 0 [1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 3 1) (DG 3 1)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 3 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 2)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 2))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 755 0 1 0 0 [0,1,2,3])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (SB (SW 94 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 94 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 757 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 3 1)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 0 0 0 0 [2,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 56 1 0 0 0 [0,1])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 56 0 0 0 0 [0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 56 1 0 0 0 [1,2])) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 842 0 1 0 0 [0,0,1,2,3])) (DR 2)) (DL 2)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 106 1 0 0 0 [1,0,1])) (DR 1)) (DL 1)))) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 559 0 1 0 0 [0,0,1,3]))) (DL 2)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [0,1])) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DR 2))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 178 1 0 0 0 [0,1,2])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 59 1 0 0 0 [2,3])) (DG 3 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 200 1 0 0 0 [0,0,1,2])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 747 0 1 0 0 [0,1,2,3])) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 772 0 1 0 0 [0,1,2,3]))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 766 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 178 0 0 0 0 [3,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 756 0 1 2 3 [0,1,2,3])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [1,3,2])) (DG 2 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 383 0 1 0 0 [0,1,2]))) (BP 1 (DG 2 1) (DN (SW 735 0 1 0 0 [0,1,2,3])))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 403 0 1 0 0 [0,1,2])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 407 1 0 0 0 [2,3,0])) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 774 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 42 0 0 0 0 [2,0])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,2])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (SB (SW 4 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DG 0 0)))) (SB (SW 38 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (DG 0 0)))) (DF 3) (DF 1) (DF 1) (DF 3) (SB (SW 21 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 55 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 3 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 167 0 0 0 0 [2,1,0])) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (SB (SW 56 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 44 0 0 0 0 [2,0])) (DF 1) (DF 1) (SB (SW 44 0 0 0 0 [2,0])) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0))))) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 5 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 782 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 5 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 544 0 1 0 0 [1,2,3,4])) (DG 3 1)) (DL 4)) (BS 1 (DG 3 0) (DG 3 0))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 657 0 1 0 0 [0,2,3,4]))) (DG 2 0))) (DL 1))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 573 0 1 0 0 [1,2,3,4]))) (DL 4)) (BS 1 (DG 3 0) (DL 4))) (DL 1))) (SB (SW 38 0 0 0 0 [1,3])) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 867 0 1 0 0 [1,0,2,4,3])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 38 0 0 0 0 [0,2])) (DG 3 1)) (DL 4)) (BS 1 (DG 3 0) (DL 4))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 330 0 1 0 0 [1,3,4]))) (DG 2 0)) (DR 1)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 791 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DN (SW 292 1 0 0 0 [3,4,2])) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 4 1) (DG 4 1)) (BS 1 (BP 1 (DN (SW 33 1 0 0 0 [2,3])) (DR 2)) (DG 4 1))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 1241 1 0 0 0 [2,1,4,3,0,0]))) (DL 2))) (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (SB (SW 0 0 0 0 0 [0,1])) (DF 2) (DF 2) (DF 1) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1004 0 1 0 0 [0,1,2,3,4]))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 817 0 1 0 0 [1,0,2,3,4]))) (DG 2 0))) (DL 1))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,4])) (DG 2 1)) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 646 1 0 0 0 [3,4,0,1])) (DG 2 1)) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 4 0) (DN (SW 516 0 1 0 0 [0,2,3,4]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 799 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 58 1 0 0 0 [3,4]))) (DG 2 0))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 59 1 0 0 0 [3,4])) (DG 4 0)))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DN (SW 516 0 1 0 0 [0,1,2,4]))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 39 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 39 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 635 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [0,2])) (DG 4 0)) (DG 3 0)) (DR 0)) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [0,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,4,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 807 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 801 1 0 0 0 [4,1,0,3,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 0 1 0 0 0 [1,0])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 293 0 1 0 0 [0,2,4])) (DG 2 1)) (DL 3)) (DR 0)) (DL 1))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (DL 1)))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (DL 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 962 0 1 0 0 [1,0,2,3,4])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 963 0 1 0 0 [1,0,2,3,4])) (DG 3 0)) (DL 2)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 83 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 290 1 0 0 0 [2,3,0])) (DG 3 0)) (BP 1 (DG 4 0) (DG 3 0))) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 33 0 0 0 0 [0,1]))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 83 0 0 0 0 [0,3,1]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 33 0 0 0 0 [0,1]))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 12 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 816 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [0,2])) (DR 3)) (DL 3)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [0,2])) (DR 3)) (BP 1 (DG 4 0) (DR 3))) (DR 0)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 39 0 0 0 0 [0,2]))) (DL 3)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 25 0 0 0 0 [0,1])) (DG 4 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 25 0 0 0 0 [0,1]))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 87 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 24 0 0 0 0 [0,1])) (DR 3)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 24 0 0 0 0 [0,1]))) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (SB (SW 81 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 24 0 0 0 0 [0,1])) (DG 4 0))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))
]
private theorem sl37_ok : checkNarSlice certNarTbl 823 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 293 0 1 0 0 [0,2,3])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 150 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 986 0 1 2 3 [0,1,2,3,4])) (DR 3)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 3)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 6 0 0 0 0 [3,0])) (DF 3) (DF 3) (SB (SW 82 0 0 0 0 [0,3,2])) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 6 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 82 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 987 0 1 0 0 [0,1,2,3,4]))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 82 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 39 0 0 0 0 [0,1]))) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 645 0 1 0 0 [0,1,2,3]))) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 647 0 1 0 0 [0,1,3,4]))) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 983 0 1 2 3 [0,1,2,3,4])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 831 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (DL 3)) (DG 2 0)) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (DG 3 0) (DG 3 0))))) (SB (SW 66 0 0 0 0 [2,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DR 4) (DG 3 1)))) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DR 4) (DN (SW 71 0 0 0 0 [1,0,2]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 416 0 1 0 0 [1,2,4]))) (DG 2 0)) (DR 1)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 122 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DG 3 0) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 50 0 0 0 0 [1,2])) (DR 4)) (DL 4)) (DR 1)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 842 0 1 0 0 [1,1,2,3,4])) (DR 3)) (DL 3)) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 22 1 0 0 0 [0,1])) (DR 1)) (DL 1)))) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 559 0 1 0 0 [0,1,2,4]))) (DL 3)) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DN (SW 46 1 0 0 0 [0,2]))) (DL 1)))) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl39_ok : checkNarSlice certNarTbl 838 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 130 0 0 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 28 0 0 0 0 [0,1])) (DG 3 1)) (DG 3 0))) (DL 1))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DG 3 1)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 220 0 1 0 0 [1,2])) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (DG 1 0)) (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 2))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (DG 1 0)) (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DG 3 0) (DR 2)) (DL 2))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 59 0 0 0 0 [1,2])))) (DG 2 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DN (SW 59 0 0 0 0 [1,2]))) (DL 3)) (DG 2 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DN (SW 59 0 0 0 0 [1,2]))) (DL 3)) (DG 2 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 847 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DG 4 0))) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 1)) (BS 1 (BP 1 (DN (SW 70 1 0 0 0 [2,1,4])) (DR 1)) (DL 1))) (BP 0 (BS 1 (DG 3 1) (DL 1)) (BS 1 (BP 1 (DN (SW 70 1 0 0 0 [2,1,4])) (DR 1)) (DL 1))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 953 0 1 0 0 [1,0,2,3,4]))) (DG 2 0)) (DR 1)) (DL 1))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 109 1 0 0 0 [1,0,0])) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 2) (BP 1 (DN (SW 38 0 0 0 0 [0,1])) (DG 4 0)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 70 0 0 0 0 [1,0,2])) (DR 4)) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 523 0 1 0 0 [1,2,3,4])) (DR 4))) (DR 1)) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 66 0 0 0 0 [2,3])) (DR 1)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 802 0 1 0 0 [1,0,2,4,3])) (DG 2 1)) (DG 2 0)) (DR 1)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl41_ok : checkNarSlice certNarTbl 855 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 4) (DN (SW 82 0 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 10 0 0 0 0 [1,2])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [0,1,2])) (DR 4)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 4 1 0 0 0 [3,4]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 4 1 0 0 0 [3,4]))) (DL 3))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 817 0 1 0 0 [0,1,2,4,3]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 89 1 0 0 0 [2,3,4])) (DG 4 0)) (DL 2)) (BS 1 (BP 1 (DN (SW 89 1 0 0 0 [2,3,4])) (DG 4 0)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,4])) (DR 2)) (DL 2)) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [3,4])) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl42_ok : checkNarSlice certNarTbl 863 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 58 1 0 0 0 [3,4]))) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 58 1 0 0 0 [3,4]))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 839 0 1 2 3 [0,1,2,3,4])) (DR 3)) (DL 3)) (BS 1 (DG 4 1) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 17 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 43 0 0 0 0 [1,2])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 841 0 1 2 3 [0,1,2,3,4])) (DR 4)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 4)) (DG 2 0)) (DR 1)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 312 0 1 0 0 [1,3,4])) (DG 2 1)) (DL 3)) (DR 1)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 43 1 0 0 0 [3,4])) (DG 2 1)) (DG 2 0)) (DR 1)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 243 0 1 0 0 [0,2,4])) (DG 2 1)) (DL 3)) (DR 1)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl43_ok : checkNarSlice certNarTbl 870 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 328 0 1 0 0 [1,2,4])) (DG 2 1)) (DL 3)) (DR 1)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 244 0 1 0 0 [0,2,4])) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 317 0 1 0 0 [1,2,3]))) (DG 2 0)) (DR 1)) (DL 0))) (SB (SW 12 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 148 0 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 89 0 0 0 0 [0,1,2])) (DR 3)) (DL 3)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 450 0 1 0 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 329 0 1 0 0 [0,2,4])) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 545 0 1 0 0 [0,1,2,4]))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [1,0]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl44_ok : checkNarSlice certNarTbl 878 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DN (SW 849 0 1 0 0 [0,1,2,3,4])))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 849 0 1 0 0 [0,1,2,3,4])) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 621 0 1 0 0 [0,1,2,4])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DR 4)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DR 4)) (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DR 4))) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 59 0 0 0 0 [1,2])) (DG 2 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 439 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 408 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 545 0 1 0 0 [0,1,2,4]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 108 0 0 0 0 [0,1,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])))
]
private theorem sl45_ok : checkNarSlice certNarTbl 886 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 532 0 1 0 0 [0,1,2,4])) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 44 0 0 0 0 [3,1])) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 108 0 0 0 0 [0,1,2])) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 532 0 1 0 0 [0,1,2,3])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [3,1])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 327 0 1 0 0 [0,2,4]))) (DL 3))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 1188 0 1 0 0 [0,0,1,2,3,4])) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DN (SW 92 0 0 0 0 [0,3,1]))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 461 0 1 0 0 [1,2,4])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 3) (BP 1 (DR 2) (DN (SW 70 1 0 0 0 [2,3,4]))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 685 0 1 0 0 [0,1,2,3]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl46_ok : checkNarSlice certNarTbl 893 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [3,4])) (DR 3)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 4 1 0 0 0 [3,4]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 42 1 0 0 0 [3,4])) (DR 3))) (DG 1 0)) (DL 0))) (DF 3) (DF 4) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 58 1 0 0 0 [3,4]))) (DL 2)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 38 1 0 0 0 [3,4]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 154 1 0 0 0 [2,3,4]))) (DL 2)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 532 1 0 0 0 [2,4,3,1])) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 328 0 1 0 0 [1,2,4])) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 4 0 0 0 0 [1,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 901 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 4 0 0 0 0 [1,2]))) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 21 1 0 0 0 [3,4]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 97 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 5 1 0 0 0 [3,4])) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 39 0 0 0 0 [1,2])) (DG 3 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 39 0 0 0 0 [1,2])) (DR 0)) (DL 0)))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 5 0 0 0 0 [1,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 309 0 1 0 0 [0,2,3])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 910 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 218 0 1 0 0 [1,4]))) (DL 3)) (DR 0)) (DL 0))) (SB (SW 12 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 230 1 0 0 0 [3,4,0])) (DR 3))) (DR 0)) (DL 0))) (DF 2) (SB (SW 12 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 809 0 1 2 3 [0,1,2,3,4])) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 4 1 0 0 0 [3,4]))) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 229 0 1 0 0 [0,1,2])) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 104 0 0 0 0 [0,3,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 458 1 0 0 0 [4,2,1])) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 812 0 1 2 3 [0,1,2,3,4])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 39 0 0 0 0 [3,1])) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 919 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 232 0 1 0 0 [0,2,4])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 232 0 1 0 0 [0,2,4])) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [1,4])) (DN (SW 236 0 1 0 0 [0,3,4]))) (DL 2)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 58 1 0 0 0 [3,4]))) (DL 2)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 154 1 0 0 0 [2,3,4]))) (DL 2)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (BS 1 (DG 3 0) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 3)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 3)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 927 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 249 0 1 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 687 0 1 0 0 [0,2,3,4])) (DR 3)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [1,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [3,4])) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [1,2])) (DR 4)) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [1,2])) (DR 3)) (DG 4 1))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 39 0 0 0 0 [1,2])))) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 3 1)) (BP 1 (DG 4 0) (DG 3 1))) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 94 1 0 0 0 [0,0,2])) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl51_ok : checkNarSlice certNarTbl 935 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 38 1 0 0 0 [3,4]))) (BP 1 (DG 2 1) (DG 4 0))) (DR 1)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 28 1 0 0 0 [2,3])) (DR 2)) (DL 3)) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DR 3) (DG 2 1)) (DL 3))) (DL 0))) (SB (SW 21 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 56 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 58 0 0 0 0 [1,2])) (DR 4)) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1188 1 0 0 0 [2,2,4,3,0,1])) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 158 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DG 3 0) (DG 4 0)) (DL 2))) (DL 1))) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DR 4) (DN (SW 575 0 1 0 0 [1,2,3,4])))) (BS 1 (DG 3 0) (DG 3 0))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 575 0 1 0 0 [1,2,3,4])) (DG 3 1))) (BS 1 (DG 3 0) (DG 3 0))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1))
]
private theorem sl52_ok : checkNarSlice certNarTbl 944 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 7 0 0 0 0 [3,1]))) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 218 1 0 0 0 [4,2])) (DG 2 1)) (DG 2 0))) (DL 1))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 45 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 463 0 1 0 0 [2,3,4])) (DG 3 1)))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 91 0 0 0 0 [4,1,2])) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 9 0 0 0 0 [1,2])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 9 0 0 0 0 [1,2])))) (DR 1)) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 503 0 1 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (DG 3 0) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 4 0) (DG 2 1))) (DR 1)) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 139 0 0 0 0 [0,2,1])) (DG 3 1)) (DG 3 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 952 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 503 0 1 0 0 [1,3,4])) (DG 3 1)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 2 0) (DG 2 0))) (DL 1))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 1) (DG 3 1))) (DL 1))) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 4) (DN (SW 432 0 1 0 0 [1,2,4]))) (DL 4))) (DL 1))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 861 0 1 0 0 [1,0,2,3,4]))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 42 1 0 0 0 [3,4])) (DG 2 1))) (DR 1)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 59 1 0 0 0 [3,4])) (DG 4 0))) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 4 0) (DN (SW 12 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 2 1) (DN (SW 12 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 961 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 2 1) (DN (SW 12 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (SB (SW 126 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 2 1) (DN (SW 12 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 2 1) (DN (SW 12 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 4 0) (DN (SW 12 0 0 0 0 [0,1]))) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 218 1 0 0 0 [4,2])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 943 0 1 0 0 [0,0,2,3,4])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 920 0 1 0 0 [0,1,2,3,4]))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 21 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 594 0 1 0 0 [0,1,2,3]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 970 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 884 1 0 0 0 [2,4,3,0,1]))) (DL 2)) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [2,0,1])) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 476 1 0 0 0 [4,3,1]))) (BP 1 (DR 2) (DN (SW 160 1 0 0 0 [2,2,4])))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [2,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 1 1)))) (DL 0))) (SB (SW 180 1 0 0 0 [1,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 251 0 1 0 0 [0,2,4])) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 251 0 1 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 4 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DG 4 0)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 4 0 0 0 0 [0,1])) (DG 4 0)) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl56_ok : checkNarSlice certNarTbl 978 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 573 0 1 0 0 [0,1,2,3]))) (DL 3))) (DL 0))) (SB (SW 24 0 0 0 0 [0,2])) (DF 3) (DF 3) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 24 1 0 0 0 [1,2])) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 573 0 1 0 0 [0,1,2,3])) (DG 2 1)) (DL 3))) (DL 0))) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 38 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 575 0 1 0 0 [0,1,2,3])) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 34 0 0 0 0 [0,3])) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 7 0 0 0 0 [0,1])) (DR 3))) (DR 0)) (DL 0))) (DF 3) (DF 4) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (BS 1 (DG 3 0) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 607 0 1 0 0 [0,1,3,4]))) (DL 3)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 4) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 986 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 144 0 0 0 0 [0,1,2])) (DN (SW 144 0 0 0 0 [0,1,2])))) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 144 0 0 0 0 [0,1,2])) (DR 3))) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 186 0 0 0 0 [3,0,1,2])) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 3) (DF 2) (SB (SW 9 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 9 0 0 0 0 [3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 142 0 0 0 0 [0,1,2])) (DG 3 1)) (BP 1 (DN (SW 142 0 0 0 0 [0,1,2])) (DG 3 1))) (DR 1)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (BP 1 (DG 3 1) (DG 3 1))) (DR 1)))) (DF 3) (SB (SW 123 0 0 0 0 [4,1,2])) (DF 3) (DF 3) (SB (SW 140 0 0 0 0 [4,1,4])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DR 4) (DN (SW 575 0 1 0 0 [1,2,3,4])))) (BS 1 (DG 3 0) (DG 3 0))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3)) (DF 3) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 993 sl58 = true := rfl

theorem nar_part1_ok : ∀ i, 500 ≤ i → i < 1000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 757
  · 
    by_cases h1 : i < 622
    · 
      by_cases h2 : i < 562
      · 
        by_cases h3 : i < 529
        · 
          by_cases h4 : i < 511
          · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 511; omega)
          · 
            by_cases h5 : i < 520
            · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 520; omega)
            · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 529; omega)
        · 
          by_cases h6 : i < 545
          · 
            by_cases h7 : i < 536
            · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 536; omega)
            · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 545; omega)
          · 
            by_cases h8 : i < 553
            · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 553; omega)
            · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 562; omega)
      · 
        by_cases h9 : i < 589
        · 
          by_cases h10 : i < 571
          · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 571; omega)
          · 
            by_cases h11 : i < 580
            · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 580; omega)
            · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 589; omega)
        · 
          by_cases h12 : i < 605
          · 
            by_cases h13 : i < 597
            · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 597; omega)
            · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 605; omega)
          · 
            by_cases h14 : i < 613
            · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 613; omega)
            · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 622; omega)
    · 
      by_cases h15 : i < 685
      · 
        by_cases h16 : i < 650
        · 
          by_cases h17 : i < 632
          · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 632; omega)
          · 
            by_cases h18 : i < 642
            · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 642; omega)
            · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 650; omega)
        · 
          by_cases h19 : i < 668
          · 
            by_cases h20 : i < 659
            · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 659; omega)
            · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 668; omega)
          · 
            by_cases h21 : i < 676
            · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 676; omega)
            · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 685; omega)
      · 
        by_cases h22 : i < 720
        · 
          by_cases h23 : i < 702
          · 
            by_cases h24 : i < 694
            · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 694; omega)
            · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 702; omega)
          · 
            by_cases h25 : i < 711
            · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 711; omega)
            · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 720; omega)
        · 
          by_cases h26 : i < 739
          · 
            by_cases h27 : i < 729
            · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 729; omega)
            · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 739; omega)
          · 
            by_cases h28 : i < 748
            · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 748; omega)
            · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 757; omega)
  · 
    by_cases h29 : i < 878
    · 
      by_cases h30 : i < 816
      · 
        by_cases h31 : i < 782
        · 
          by_cases h32 : i < 766
          · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 766; omega)
          · 
            by_cases h33 : i < 774
            · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 774; omega)
            · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 782; omega)
        · 
          by_cases h34 : i < 799
          · 
            by_cases h35 : i < 791
            · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 791; omega)
            · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 799; omega)
          · 
            by_cases h36 : i < 807
            · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 807; omega)
            · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 816; omega)
      · 
        by_cases h37 : i < 847
        · 
          by_cases h38 : i < 831
          · 
            by_cases h39 : i < 823
            · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 823; omega)
            · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 831; omega)
          · 
            by_cases h40 : i < 838
            · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 838; omega)
            · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 847; omega)
        · 
          by_cases h41 : i < 863
          · 
            by_cases h42 : i < 855
            · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 855; omega)
            · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 863; omega)
          · 
            by_cases h43 : i < 870
            · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 870; omega)
            · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 878; omega)
    · 
      by_cases h44 : i < 935
      · 
        by_cases h45 : i < 901
        · 
          by_cases h46 : i < 886
          · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 886; omega)
          · 
            by_cases h47 : i < 893
            · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 893; omega)
            · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 901; omega)
        · 
          by_cases h48 : i < 919
          · 
            by_cases h49 : i < 910
            · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 910; omega)
            · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 919; omega)
          · 
            by_cases h50 : i < 927
            · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 927; omega)
            · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 935; omega)
      · 
        by_cases h51 : i < 970
        · 
          by_cases h52 : i < 952
          · 
            by_cases h53 : i < 944
            · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 944; omega)
            · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 952; omega)
          · 
            by_cases h54 : i < 961
            · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 961; omega)
            · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 970; omega)
        · 
          by_cases h55 : i < 986
          · 
            by_cases h56 : i < 978
            · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 978; omega)
            · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 986; omega)
          · 
            by_cases h57 : i < 993
            · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 993; omega)
            · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 1000; omega)

end NarP01

end XYXAvoid
