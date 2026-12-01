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
# Shared Narayana Library Verification Part 0 (states 0..499)
-/

@[expose] public section

namespace XYXAvoid

section NarP00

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
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 26 0 0 0 0 [0,1]))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DR 1)) (BP 0 (DR 0) (DR 1)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DN (SW 30 0 0 0 0 [0,1]))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 106 0 0 0 0 [1,0,1])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl0_ok : checkNarSlice certNarTbl 0 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DN (SW 1 0 0 0 0 [0,1])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 12 0 0 0 0 [0,1]))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 12 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 6 0 0 0 0 [0,1])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 19 0 1 2 3 [0,1])) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 18 0 0 0 0 [0,1])) (DN (SW 20 0 0 0 0 [0,1]))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl2_ok : checkNarSlice certNarTbl 24 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (D (BS 0 (DL 1) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DR 1)) (BP 0 (DR 0) (DR 1)))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DR 1)) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (DG 1 0)))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (DG 1 0)))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 94 0 0 0 0 [0,0,1])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 21 0 0 0 0 [0,1])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 36 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 42 0 0 0 0 [0,1])) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 1 0) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 1 0) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 48 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 0 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DN (SW 27 0 0 0 0 [0,2]))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 74 0 0 0 0 [1,0,2])) (DR 1)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DR 1)) (BP 0 (DN (SW 43 0 0 0 0 [1,2])) (DR 1)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DR 1)) (BP 0 (DN (SW 42 0 0 0 0 [1,2])) (DR 1)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 60 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DN (SW 27 0 0 0 0 [0,2]))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (DL 1))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (DG 1 0)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (DG 2 0)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (DG 2 0)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (DG 2 0)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 86 0 0 0 0 [1,0,2])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 24 0 0 0 0 [0,2])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 24 0 0 0 0 [0,2])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 33 0 0 0 0 [0,2])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 72 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DN (SW 131 0 0 0 0 [0,1,2])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DN (SW 87 0 0 0 0 [1,0,2]))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 127 0 0 0 0 [0,1,2]))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 9 0 0 0 0 [1,2])) (DR 1)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 98 0 0 0 0 [1,0,2])) (DG 2 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 38 0 0 0 0 [0,2]))) (DL 1))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 74 0 0 0 0 [1,0,2])) (DR 1)) (DL 1))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 4 0 0 0 0 [1,2]))) (DL 1))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DR 1)) (BP 0 (DG 2 0) (DR 1)))) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 109 0 0 0 0 [1,0,2])) (DR 2)) (DL 1))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 84 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DN (SW 21 0 0 0 0 [1,2]))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 85 0 1 2 3 [0,1,2])) (DG 2 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 42 0 0 0 0 [1,2])) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 4 0 0 0 0 [1,2])) (DN (SW 14 0 0 0 0 [1,2]))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DN (SW 58 0 0 0 0 [1,2]))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 39 0 0 0 0 [1,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 71 0 0 0 0 [1,0,2]))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 2) (DN (SW 18 0 0 0 0 [1,2]))) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 33 0 0 0 0 [1,2])) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1))
]
private theorem sl8_ok : checkNarSlice certNarTbl 96 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DR 2) (DN (SW 107 0 0 0 0 [1,0,2]))) (DL 1))) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 134 0 0 0 0 [0,1,2]))) (DL 1))) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (DG 2 0)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (DG 2 0)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DG 2 0) (DG 2 0)))) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 1 0)))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2))
]
private theorem sl9_ok : checkNarSlice certNarTbl 108 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 99 0 0 0 0 [1,0,2]))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 21 0 0 0 0 [0,2]))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 142 0 0 0 0 [0,1,2])) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 99 0 0 0 0 [1,0,2]))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 99 0 0 0 0 [1,0,2]))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 7 0 0 0 0 [0,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 21 0 0 0 0 [0,2]))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 120 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DN (SW 38 0 0 0 0 [0,2]))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 33 0 0 0 0 [0,1])) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (DG 2 0)))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 1) (DF 0) (DF 2) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 1) (DF 0) (DF 2) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 40 0 0 0 0 [1,2])) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (DL 0))) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 44 0 0 0 0 [1,2])) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 132 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (DN (SW 1 0 0 0 0 [0,1])) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DN (SW 43 0 0 0 0 [0,2])) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 144 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 44 0 0 0 0 [0,2])) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 92 0 0 0 0 [0,1,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DN (SW 149 0 0 0 0 [0,1,2])) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DN (SW 181 0 0 0 0 [1,1,0,2]))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (DN (SW 70 0 0 0 0 [0,1,2]))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (DG 2 0)))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 164 0 0 0 0 [0,1,2])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 156 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 199 0 0 0 0 [0,1,1,2])) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 202 0 0 0 0 [1,1,0,2])) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DN (SW 149 0 0 0 0 [0,1,2]))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 175 0 0 0 0 [1,0,2])) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 171 0 0 0 0 [0,1,2])) (DG 2 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 59 0 0 0 0 [1,2])) (DG 2 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 168 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (D (BS 0 (DL 2) (BP 0 (DN (SW 184 0 0 0 0 [0,1,2,3])) (DR 1)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 127 0 0 0 0 [1,2,3])) (DR 1)) (DL 2))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 39 0 0 0 0 [0,3])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 196 0 0 0 0 [1,0,2,3])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 2) (BP 0 (DR 1) (DN (SW 70 0 0 0 0 [1,0,3]))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (DN (SW 71 0 0 0 0 [1,0,3]))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 144 0 0 0 0 [0,2,3])) (DG 3 0)) (DL 1))) (DF 3) (DF 1) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (DG 3 0)))) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 3 0) (DR 1)) (BP 0 (DG 2 0) (DR 1)))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 87 0 0 0 0 [0,2,3])) (DR 2)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 184 0 1 2 3 [0,1,2,3])) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 58 0 0 0 0 [1,2])) (DG 3 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl15_ok : checkNarSlice certNarTbl 180 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (D (BS 0 (BP 0 (DR 0) (DN (SW 68 0 0 0 0 [0,2,3]))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 39 0 0 0 0 [1,3])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 7 0 0 0 0 [1,3])) (DR 1)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (DG 3 0)))) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 189 0 0 0 0 [1,0,2,3]))) (DL 1))) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 190 0 0 0 0 [1,0,2,3]))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 70 0 0 0 0 [2,0,3]))) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (DL 2) (BP 0 (DR 0) (DN (SW 71 0 0 0 0 [0,1,3]))))) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DN (SW 59 0 0 0 0 [2,3])) (DG 3 0)))) (DF 1) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DN (SW 71 0 0 0 0 [2,0,3])) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 1) (BP 0 (DR 0) (DN (SW 160 0 0 0 0 [0,2,3]))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (D (BS 0 (DL 2) (BP 0 (DR 0) (DN (SW 201 0 0 0 0 [0,1,2,3]))))) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 192 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 205 0 0 0 0 [1,0,3,2])) (DG 2 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 59 0 0 0 0 [2,3])) (DG 3 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 176 0 0 0 0 [1,3,2])) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (DL 0) (BP 0 (DN (SW 65 0 0 0 0 [3,2])) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DG 3 0) (DR 1)) (BP 0 (DN (SW 71 0 0 0 0 [2,1,4])) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (D (BS 0 (BP 0 (DN (SW 193 0 0 0 0 [2,1,4,3])) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (BS 1 (DG 1 1) (BP 1 (DG 1 0) (DG 1 0)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 204 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (DG 1 1) (DG 1 1))))) (SB (SW 50 0 0 0 0 [1,0])) (DF 1) (DF 1) (DF 1) (SB (SW 94 0 0 0 0 [1,1,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (DG 1 1) (DG 1 1))))) (SB (SW 39 0 0 0 0 [1,0])) (DF 1) (DF 1) (SB (SW 39 0 0 0 0 [1,0])) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 43 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 216 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (BS 1 (DL 1) (DG 2 1))) (BP 0 (BS 1 (DL 1) (DG 2 1)) (BS 1 (DL 1) (DG 2 1))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (BS 1 (BP 1 (DG 1 0) (DG 2 0)) (DG 1 1))) (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DG 1 1))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 78 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 2) (SB (SW 78 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (DG 1 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 39 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (SB (SW 1 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 225 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (DG 2 1))) (BP 0 (DR 0) (BS 1 (DG 2 1) (DG 2 1))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (SB (SW 1 0 0 0 0 [0,1])) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (DG 2 1))) (BP 0 (DR 0) (BS 1 (DG 2 1) (DG 2 1))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 1 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 24 0 0 0 0 [0,1]))) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 234 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 39 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 43 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 94 1 0 0 0 [0,0,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DR 2) (DN (SW 38 0 0 0 0 [0,1]))) (DL 2))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 7 1 0 0 0 [0,1])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DR 2)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1 1 0 0 0 [0,1])))
]
private theorem sl21_ok : checkNarSlice certNarTbl 243 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,1]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DL 2)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DL 2)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DR 2)) (DL 2)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (BS 1 (DL 1) (DG 2 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (DR 1) (DG 2 0))) (BS 1 (DL 1) (BP 1 (DR 1) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 41 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl22_ok : checkNarSlice certNarTbl 251 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 20 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 261 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (BS 1 (DG 1 1) (BP 1 (DG 1 0) (DG 1 0)))) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 2 0)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))))) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)) (SB (SW 18 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 0 1 0 0 0 [1,0])) (DF 0) (SB (SW 18 1 0 0 0 [0,1]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 18 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 18 1 0 0 0 [0,1])) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 19 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 19 1 0 0 0 [0,1])))
]
private theorem sl24_ok : checkNarSlice certNarTbl 273 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 20 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DR 2)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 6 1 0 0 0 [0,1])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 6 1 0 0 0 [0,1]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 21 0 0 0 0 [0,1])) (DR 2)) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 32 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 33 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 282 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 28 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (DG 2 1))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 33 0 0 0 0 [0,1])) (DF 1) (DF 1) (SB (SW 33 0 0 0 0 [0,1])) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DR 2))) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (SB (SW 1 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1 0 0 0 0 [2,0]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 27 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 138 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 291 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 38 0 0 0 0 [0,1])) (DG 2 1)))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DN (SW 38 0 0 0 0 [0,1]))) (BP 0 (DR 0) (DG 1 0))))) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (DG 1 1)) (BP 1 (DR 2) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 40 1 0 0 0 [1,0])) (DF 0) (DF 0) (SB (SW 40 1 0 0 0 [1,0])) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 25 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 21 1 0 0 0 [0,1])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (BS 1 (DL 1) (BP 1 (DG 2 0) (DG 2 0)))) (BP 0 (BS 1 (DL 1) (DG 2 1)) (BS 1 (DL 1) (BP 1 (DG 2 0) (DN (SW 333 0 1 0 0 [0,1,2]))))))) (DF 2) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl27_ok : checkNarSlice certNarTbl 301 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (DL 1))) (BP 0 (DR 0) (BS 1 (DG 2 1) (DL 1))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))) (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))) (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DR 1) (DG 2 0)))) (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DR 1) (DG 2 0)))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 309 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (SB (SW 1 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DR 2)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 33 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 39 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 320 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (DG 2 0) (DR 1))) (DR 0)) (BP 0 (BS 1 (DL 1) (BP 1 (DN (SW 234 1 0 0 0 [1,2,0])) (DR 1))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 0)) (BP 1 (DG 2 0) (DG 1 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (BP 1 (DG 1 0) (DG 1 0))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 29 0 0 0 0 [0,1]))) (DL 2)) (DR 0)) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 154 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (SB (SW 153 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 330 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 285 0 1 0 0 [0,1,2])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [1,2])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [0,1])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 339 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 285 0 1 0 0 [0,1,2])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 5 0 0 0 0 [0,1])) (DR 2)) (DL 2)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (DL 1) (DG 2 1)) (DR 0)))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 53 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 349 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 1) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (SB (SW 6 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 0) (DG 2 0)) (DG 1 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl33_ok : checkNarSlice certNarTbl 359 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DR 1) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DN (SW 50 1 0 0 0 [1,2])) (DR 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 309 0 1 0 0 [0,1,2])) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 371 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (SB (SW 173 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 168 0 1 2 3 [0,1,2]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (SB (SW 168 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 382 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 1) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 1) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (SB (SW 173 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 174 0 1 2 3 [0,1,2]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (SB (SW 174 0 1 2 3 [0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 66 0 0 0 0 [1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 393 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 1) (DG 2 0)) (BP 1 (DR 1) (DG 2 0))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (BP 1 (DG 1 0) (DG 1 0))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (BP 1 (DG 1 0) (DG 1 0))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl37_ok : checkNarSlice certNarTbl 404 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 21 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 1) (DG 1 1))) (BP 0 (DR 0) (BS 1 (DG 1 1) (DG 1 1))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 1) (DG 1 1))) (BP 0 (DR 0) (BS 1 (DG 1 1) (DG 1 1))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 1) (DG 1 1))) (BP 0 (DR 0) (BS 1 (DG 1 1) (DG 1 1))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 47 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 415 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (SB (SW 56 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 215 0 1 0 0 [0,1])) (DG 1 1))) (DR 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [1,0])) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 425 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 160 0 0 0 0 [0,0,1]))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 436 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 405 0 1 2 3 [0,1,2])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))))) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 447 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 2 0)) (DG 1 1)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DG 1 1)) (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (BP 1 (DG 1 0) (DG 1 0)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 2 0)) (DG 1 1)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DG 1 1)) (BS 1 (DG 1 1) (DG 1 1))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 39 1 0 0 0 [0,1])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DG 0 0)))) (DF 1) (SB (SW 38 0 0 0 0 [2,0])) (DF 1) (DF 1) (SB (SW 38 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DG 0 0)))) (DF 1) (SB (SW 38 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 457 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (SB (SW 42 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 42 0 0 0 0 [2,0]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (SB (SW 42 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 466 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 44 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 14 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 0 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 39 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 0 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 39 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 476 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (SB (SW 39 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DR 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 486 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 497 sl46 = true := rfl

theorem nar_part0_ok : ∀ i, 0 ≤ i → i < 500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 261
  · 
    by_cases h1 : i < 132
    · 
      by_cases h2 : i < 60
      · 
        by_cases h3 : i < 24
        · 
          by_cases h4 : i < 12
          · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 12; omega)
          · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 24; omega)
        · 
          by_cases h5 : i < 36
          · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 36; omega)
          · 
            by_cases h6 : i < 48
            · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 48; omega)
            · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 60; omega)
      · 
        by_cases h7 : i < 96
        · 
          by_cases h8 : i < 72
          · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 72; omega)
          · 
            by_cases h9 : i < 84
            · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 84; omega)
            · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 96; omega)
        · 
          by_cases h10 : i < 108
          · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 108; omega)
          · 
            by_cases h11 : i < 120
            · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 120; omega)
            · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 132; omega)
    · 
      by_cases h12 : i < 204
      · 
        by_cases h13 : i < 168
        · 
          by_cases h14 : i < 144
          · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 144; omega)
          · 
            by_cases h15 : i < 156
            · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 156; omega)
            · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 168; omega)
        · 
          by_cases h16 : i < 180
          · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 180; omega)
          · 
            by_cases h17 : i < 192
            · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 192; omega)
            · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 204; omega)
      · 
        by_cases h18 : i < 234
        · 
          by_cases h19 : i < 216
          · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 216; omega)
          · 
            by_cases h20 : i < 225
            · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 225; omega)
            · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 234; omega)
        · 
          by_cases h21 : i < 243
          · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 243; omega)
          · 
            by_cases h22 : i < 251
            · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 251; omega)
            · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 261; omega)
  · 
    by_cases h23 : i < 382
    · 
      by_cases h24 : i < 320
      · 
        by_cases h25 : i < 291
        · 
          by_cases h26 : i < 273
          · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 273; omega)
          · 
            by_cases h27 : i < 282
            · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 282; omega)
            · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 291; omega)
        · 
          by_cases h28 : i < 301
          · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 301; omega)
          · 
            by_cases h29 : i < 309
            · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 309; omega)
            · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 320; omega)
      · 
        by_cases h30 : i < 349
        · 
          by_cases h31 : i < 330
          · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 330; omega)
          · 
            by_cases h32 : i < 339
            · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 339; omega)
            · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 349; omega)
        · 
          by_cases h33 : i < 359
          · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 359; omega)
          · 
            by_cases h34 : i < 371
            · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 371; omega)
            · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 382; omega)
    · 
      by_cases h35 : i < 447
      · 
        by_cases h36 : i < 415
        · 
          by_cases h37 : i < 393
          · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 393; omega)
          · 
            by_cases h38 : i < 404
            · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 404; omega)
            · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 415; omega)
        · 
          by_cases h39 : i < 425
          · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 425; omega)
          · 
            by_cases h40 : i < 436
            · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 436; omega)
            · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 447; omega)
      · 
        by_cases h41 : i < 476
        · 
          by_cases h42 : i < 457
          · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 457; omega)
          · 
            by_cases h43 : i < 466
            · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 466; omega)
            · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 476; omega)
        · 
          by_cases h44 : i < 486
          · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 486; omega)
          · 
            by_cases h45 : i < 497
            · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 497; omega)
            · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 500; omega)

end NarP00

end XYXAvoid
