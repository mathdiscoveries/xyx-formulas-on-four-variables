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
# Shared Narayana Library Verification Part 6 (states 3000..3499)
-/

@[expose] public section

namespace XYXAvoid

section NarP06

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2972 0 1 2 0 [0,1,2,3,4,5]))))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 12 1 0 0 0 [0,2])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 510 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 5) (BP 2 (DR 5) (DN (SW 466 1 0 0 0 [4,3,2])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DR 5) (DN (SW 469 1 0 0 0 [4,3,1])))) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (DG 2 0))) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 768 1 2 0 0 [0,2,1,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl0_ok : checkNarSlice certNarTbl 3000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))))) (DR 0)))) (DF 3) (SB (SW 153 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 153 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 324 0 1 0 0 [0,2,4])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 238 0 1 0 0 [0,1,2])) (DG 3 1)) (BP 2 (DN (SW 238 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2901 0 1 2 0 [0,1,2,3,4,5])) (DR 5)) (DL 5)) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 3005 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 3 0)) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (DR 0)))) (SB (SW 7 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 7 1 0 0 0 [5,3]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 4) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 3 0))) (DR 0)))) (SB (SW 38 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 38 1 0 0 0 [5,3])) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0))) (DR 0)))) (SB (SW 4 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4 1 0 0 0 [5,3]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2020 0 1 2 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 317 0 2 0 0 [0,2,5])) (DR 5)) (DG 2 0)) (DG 3 0))) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 3010 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 297 0 2 0 0 [0,2,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0))) (DR 0)))) (SB (SW 21 1 0 0 0 [5,3])) (DF 2) (DF 2) (SB (SW 21 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 328 2 0 0 0 [4,5,0])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 328 2 0 0 0 [4,5,0])) (DR 4)) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (SB (SW 30 2 0 0 0 [4,3])) (DF 1) (DF 1) (SB (SW 677 0 2 0 0 [2,2,3,5])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2044 2 1 0 0 [5,4,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 26 0 0 0 0 [4,0])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl3_ok : checkNarSlice certNarTbl 3014 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 0) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [1,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 0) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 51 2 0 0 0 [1,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 0 1 2 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 317 0 2 0 0 [0,2,5])) (DR 5)) (DG 2 0)) (DG 3 0)) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9 2 0 0 0 [3,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 328 1 0 0 0 [2,3,0]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (DG 4 0)) (DR 2)) (DG 1 0)) (DR 0)))) (SB (SW 12 0 0 0 0 [5,0])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl4_ok : checkNarSlice certNarTbl 3018 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 2 0 0 0 [4,5,1])) (DG 3 1)) (DL 4)) (DR 2)) (DL 2)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 2 0 0 0 [4,5,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 392 2 0 0 0 [4,5,1])) (DG 3 1)) (DL 4))) (DL 2)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 3) (DF 4) (DF 3) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 1 0 0 0 [2,3,1])) (DN (SW 392 1 0 0 0 [2,3,1]))) (BP 2 (DG 5 0) (DG 5 0))) (DR 2)) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 1 0 0 0 [2,3,1])) (DG 4 0)) (BP 2 (DG 5 0) (DG 4 0))) (DR 2)) (DL 2)) (DR 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,5]))) (DG 4 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,5]))) (BP 2 (DG 2 1) (DG 5 0)))) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (SB (SW 1027 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 3023 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,5]))) (DG 4 1)) (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,5]))) (BP 2 (DG 2 1) (DG 5 0)))) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)) (DL 0))) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1028 1 2 0 0 [0,2,1,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,5])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1)))) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 457 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 1)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,5])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1)))) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)) (DL 0))) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 690 0 2 0 0 [0,2,4,5])) (DG 5 0)) (DG 2 0)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 336 2 0 0 0 [3,5,4]))) (DL 3)) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl6_ok : checkNarSlice certNarTbl 3028 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 318 0 2 0 0 [0,2,5])) (DG 4 1)) (DG 2 0)) (DR 3)) (DL 3)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 321 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0)) (DR 3)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,5]))) (DG 4 0))) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 247 2 1 0 0 [1,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,5]))) (DG 4 1))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 247 2 1 0 0 [1,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 1 0 0 [0,1,3]))) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1003 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 4 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 3033 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 4 1))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 4 1))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 84 0 0 0 0 [0,5,2]))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 329 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [4,2])) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl8_ok : checkNarSlice certNarTbl 3039 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 0 0 0 [3,5,4]))) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (SB (SW 131 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,2,5])) (DR 5)) (BP 2 (DN (SW 322 0 2 0 0 [0,2,5])) (DR 5))) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,2,4])) (DR 4)) (BP 2 (DN (SW 322 0 2 0 0 [0,2,4])) (DR 4))) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,2,5])) (DR 5)) (BP 2 (DN (SW 322 0 2 0 0 [0,2,5])) (DR 5))) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,2,4])) (DR 4)) (BP 2 (DN (SW 322 0 2 0 0 [0,2,4])) (DR 4))) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 3044 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 318 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 2 0)) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DL 4) (BP 2 (DN (SW 387 2 1 0 0 [4,5,3])) (DR 4)))) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 12 0 0 0 0 [2,0])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 1 0 0 [0,1,3])) (DG 4 1)) (BP 2 (DN (SW 322 0 2 0 0 [0,2,5])) (DG 4 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 322 0 1 0 0 [0,1,3])) (DG 4 1)) (BP 2 (DN (SW 322 0 1 0 0 [0,1,3])) (DG 4 1))) (DR 3))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 214 2 0 0 0 [4,5])) (DG 3 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 336 1 0 0 0 [1,3,2]))) (DG 4 0))) (DL 1)) (DR 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (SB (SW 1077 1 2 0 0 [0,2,1,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl10_ok : checkNarSlice certNarTbl 3049 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 695 1 2 0 0 [1,2,3,5])) (DG 3 1)) (DG 3 0))) (DL 1)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (DN (SW 153 1 0 0 0 [1,2,3]))) (DL 1)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 668 0 1 0 0 [0,1,2,3])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2251 0 1 2 0 [0,1,2,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 3 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 865 0 1 0 0 [0,4,2,1,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2623 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 0 0 0 0 0 [0,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2626 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2257 0 1 2 0 [0,1,2,3,4]))) (DL 2)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 3 1) (DL 2)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))
]
private theorem sl11_ok : checkNarSlice certNarTbl 3054 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 226 0 1 0 0 [0,2,3])) (DG 4 0)) (DL 4)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 0 2 0 0 [0,1,3,5])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 597 0 2 0 0 [0,1,3,5]))) (DL 5)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,4]))) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,4]))) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 3059 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,4])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 597 0 1 0 0 [0,1,2,4]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 922 0 1 0 0 [0,1,2,3,4]))))) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2))
]
private theorem sl13_ok : checkNarSlice certNarTbl 3065 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2767 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 273 0 1 0 0 [0,1,3])))) (DG 1 1))) (DR 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2780 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 3071 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 0) (DN (SW 256 1 0 0 0 [3,4,0]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 256 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 4) (DN (SW 256 1 0 0 0 [2,3,0]))) (DL 4))) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DN (SW 256 1 0 0 0 [2,3,0]))) (DL 4))) (DG 1 0)) (DR 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 256 1 0 0 0 [2,3,0])) (DG 4 0)) (DL 4))) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DG 3 0)) (DG 4 1))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))
]
private theorem sl15_ok : checkNarSlice certNarTbl 3077 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5])))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5])) (DG 4 1))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 2690 0 1 2 0 [0,1,2,3,4,5])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 251 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 3083 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 251 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DN (SW 105 0 0 0 0 [0,5,2])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,4])) (DG 2 1)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 168 1 0 0 0 [3,4,5])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 251 0 1 0 0 [0,1,3])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 273 0 1 0 0 [0,1,3])))) (DG 1 1)))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl17_ok : checkNarSlice certNarTbl 3089 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 4 0)) (DG 4 1)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DG 1 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,2])) (DG 4 0)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,2])) (DG 4 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 1) (BP 2 (DN (SW 273 0 1 0 0 [0,1,2])) (DG 4 0))) (DG 1 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 49 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 160 1 0 0 0 [4,4,2])) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2710 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 491 0 1 0 0 [2,1,4])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 3093 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2127 0 2 1 0 [0,3,5,4])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2832 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2164 0 2 1 0 [0,3,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2835 0 1 2 0 [0,1,2,3,4,5])) (DG 4 0)) (DL 4)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1980 1 2 0 0 [3,5,4])) (DG 4 0)) (DL 4)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2836 0 1 2 0 [0,1,2,3,4,5])) (DG 4 0)) (DG 4 1)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2840 0 1 2 0 [0,1,2,3,4,5])) (DG 4 1)) (DG 5 1)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (DL 5) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl19_ok : checkNarSlice certNarTbl 3097 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 162 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 455 2 0 0 0 [5,4,1])) (DG 4 0)) (DG 3 0))) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 3 1) (DN (SW 465 2 0 0 0 [5,4,1]))) (DG 3 0))) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2463 1 2 0 0 [2,3,5,4,1])) (DG 3 1)) (DG 3 0)) (DR 2)) (DL 2)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))
]
private theorem sl20_ok : checkNarSlice certNarTbl 3102 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 336 1 2 0 0 [2,3,4])) (DG 4 1)) (DG 4 0))) (DL 2)) (DR 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2])) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,2,5])) (DG 4 1)) (BP 2 (DN (SW 322 0 2 0 0 [0,2,5])) (DG 4 1))) (DR 3))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 810 2 0 0 0 [3,5,4,0,1])) (DR 3)) (DL 3))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [3,4,1])) (DR 3)) (DL 3))) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 414 2 1 0 0 [5,4,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 17 2 0 0 0 [4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 416 1 2 0 0 [3,4,5]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 660 2 0 0 0 [3,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl21_ok : checkNarSlice certNarTbl 3107 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 414 2 1 0 0 [5,4,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 341 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 341 0 1 0 0 [0,1,3])) (DG 4 0)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 341 0 1 0 0 [0,1,3])) (DG 4 0)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 5) (DN (SW 3008 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 3112 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 1) (BP 2 (DR 5) (DN (SW 1000 0 1 0 0 [0,0,1,2,3]))))))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 153 0 0 0 0 [0,1,3])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 153 0 0 0 0 [0,1,3])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 2) (DF 2) (SB (SW 203 2 0 0 0 [4,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 3118 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 695 0 2 0 0 [0,1,3,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 153 0 0 0 0 [0,1,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3006 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 153 0 0 0 0 [0,1,3]))) (DG 2 0))) (DL 0)))) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 697 0 2 0 0 [0,1,3,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 3123 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 695 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 153 0 0 0 0 [0,1,3])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 153 0 0 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 782 1 0 0 0 [5,4,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 463 0 1 0 0 [1,2,4])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 153 0 0 0 0 [0,1,3])) (DN (SW 153 0 0 0 0 [0,1,3]))))) (DL 0)))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2410 0 1 2 0 [0,1,2,4,5])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [4,5]))))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 3128 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 702 0 2 0 0 [0,1,4,5])) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 345 2 1 0 0 [4,5,2]))) (DG 3 0)) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 338 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3011 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 247 1 0 0 0 [5,3,0])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 463 1 2 0 0 [3,4,5])) (DG 2 1)))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 247 1 0 0 0 [5,3,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl26_ok : checkNarSlice certNarTbl 3132 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DL 3) (BP 2 (DN (SW 416 2 1 0 0 [3,5,2])) (DR 3)))) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 22 0 0 0 0 [3,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2413 0 1 2 0 [0,1,2,3,5])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 804 0 1 0 0 [4,0,1,5,3])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 397 1 2 0 0 [3,4,5]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 174 1 0 0 0 [3,4,5])) (DG 5 0)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 398 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 398 2 1 0 0 [3,5,4])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 71 2 0 0 0 [3,2,5])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl27_ok : checkNarSlice certNarTbl 3138 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 546 1 2 0 0 [1,2,3,5]))) (DG 3 0)) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 636 2 0 0 0 [1,3,2,0])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 549 1 2 0 0 [1,2,3,5]))) (DG 3 0)) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 463 2 1 0 0 [5,4,2]))) (DG 3 1)) (DR 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 247 2 0 0 0 [1,4,0])) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 786 2 0 0 0 [5,4,3,2])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 227 0 1 0 0 [4,1,2])) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DG 3 0) (DG 5 0))))))) (DF 3) (SB (SW 786 1 0 0 0 [5,4,2,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 229 0 2 0 0 [4,1,3])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3051 0 2 1 0 [0,2,1,4,5,3]))))))) (DL 0))) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 3143 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3108 0 2 1 0 [0,2,1,4,5,3]))))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3046 0 2 1 0 [0,2,1,5,3,4]))) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3048 0 2 1 0 [0,2,1,5,3,4]))) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3045 0 2 1 0 [0,2,1,4,5,3]))) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3047 0 2 1 0 [0,2,1,5,4,3]))) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 345 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 3149 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 345 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 345 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2418 0 2 1 0 [0,2,1,5,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3043 0 1 2 0 [0,1,2,3,4,5])))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3044 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DL 3)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 84 2 0 0 0 [2,3,5])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl30_ok : checkNarSlice certNarTbl 3155 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 339 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 159 0 0 0 0 [0,5,2])) (DG 1 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 42 1 0 0 0 [0,2]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 4 1) (BP 2 (DG 3 1) (DN (SW 954 1 2 0 0 [1,1,2,3,5])))) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DG 2 1))) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 1 1)) (BP 2 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 1 2 0 0 [1,2,3,5])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1))))) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3109 0 1 2 0 [0,1,2,3,4,5])) (DR 3)) (DL 3)) (DR 2)) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl31_ok : checkNarSlice certNarTbl 3160 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3111 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 660 2 0 0 0 [3,4,0,1])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2722 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3113 0 2 1 0 [0,2,1,5,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 1 2 0 0 [2,3,4,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3117 0 1 2 0 [0,1,2,3,4,5])) (DR 5)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3118 0 1 2 0 [0,1,2,3,4,5])) (DR 5)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 3165 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 45 2 0 0 0 [3,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 361 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 3138 0 1 2 0 [0,1,2,3,4,5])) (DR 3))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 22 0 0 0 0 [3,0])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 3171 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DG 2 1))))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 370 0 2 0 0 [0,4,5])) (DG 4 0)) (DG 3 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 398 2 0 0 0 [3,5,4])) (DG 4 0))) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 3143 0 1 2 0 [0,1,2,3,4,5])) (DG 4 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2464 0 1 2 0 [0,1,3,4,5])) (DG 4 0)) (DG 4 1)))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 3177 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 3144 0 1 2 0 [0,1,2,3,4,5])) (DG 4 0)) (BP 2 (DG 5 0) (DG 4 0))) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DG 4 0))))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 0) (DN (SW 1985 0 2 1 0 [1,3,5]))) (DG 3 0)))) (DG 1 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DR 3) (BS 2 (BP 2 (DG 4 1) (DN (SW 2667 0 1 2 0 [0,1,2,3,4,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 643 2 1 0 0 [1,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 2986 0 1 2 0 [0,1,2,3,4,5]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 2 0)) (BS 2 (BP 2 (DG 5 0) (DN (SW 2262 0 1 2 0 [0,1,2,3,5]))) (DG 2 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 3183 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 756 0 1 0 0 [0,1,2,3])) (DR 4))) (DR 3)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (SB (SW 169 0 0 0 0 [0,4,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 49 2 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 3244 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3)) (DF 0) (SB (SW 172 2 0 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 412 1 0 0 0 [2,0,1]))) (DG 3 0))) (DL 2)) (DR 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (SB (SW 17 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (BP 2 (DG 4 0) (DN (SW 412 1 0 0 0 [2,0,1]))) (DG 4 1))) (DL 2)) (DR 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (SB (SW 17 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 4 1) (DN (SW 416 0 2 0 0 [0,2,5]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 3188 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 416 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 976 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 397 0 2 0 0 [0,1,3]))) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 174 0 0 0 0 [0,1,3])) (DG 5 0)) (DG 2 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 397 0 2 0 0 [0,1,3]))) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 174 0 0 0 0 [0,1,3])) (DG 5 0))) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 3193 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 741 0 2 0 0 [0,1,3,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 49 0 0 0 0 [5,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 398 0 2 0 0 [0,1,3])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2500 0 1 2 0 [0,2,3,4,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2501 0 1 2 0 [0,2,3,4,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2502 0 1 2 0 [0,2,3,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 3197 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [4,5,1])) (DG 3 1)) (BP 2 (DN (SW 396 0 1 0 0 [0,1,2])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,4,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 399 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 469 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 0) (DG 4 1)) (BP 2 (DN (SW 287 1 2 0 0 [2,4,5])) (DG 4 1)))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 0) (DG 4 1)) (BP 2 (DN (SW 743 1 2 0 0 [2,3,4,5])) (DG 4 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 49 2 0 0 0 [2,3])) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 1)) (BP 2 (DN (SW 374 1 2 0 0 [2,4,5])) (DG 4 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl39_ok : checkNarSlice certNarTbl 3202 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 384 2 1 0 0 [3,5,4])) (DG 4 0))) (DG 1 1)) (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 399 2 1 0 0 [3,5,4])) (DG 4 0))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 384 2 1 0 0 [3,5,4])) (DG 4 0))) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 384 1 2 0 0 [1,2,3])) (DG 3 1)) (BP 2 (DN (SW 399 1 2 0 0 [1,2,3])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 384 1 2 0 0 [1,2,3])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2609 0 2 1 0 [2,1,5,3,4])))) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 433 0 2 0 0 [3,1,2])) (DF 1) (DF 1) (SB (SW 151 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 3207 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 94 1 0 0 0 [5,5,3])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2607 0 1 2 0 [1,2,3,4,5])) (DG 2 1)) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (DG 1 0)))) (DF 3) (DF 3) (SB (SW 177 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 18 0 0 0 0 [5,0])) (DF 2) (DF 2) (SB (SW 18 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 3212 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 3 0)))))) (SB (SW 18 0 0 0 0 [5,0])) (DF 2) (DF 2) (SB (SW 18 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DN (SW 2025 0 1 2 0 [1,2,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DR 1)) (BP 2 (DG 3 0) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 1 0)))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 3218 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 248 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 248 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 248 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 3222 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 3203 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3203 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 747 0 2 0 0 [0,1,3,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,4]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 3203 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 1) (BP 2 (DR 4) (DN (SW 747 0 1 0 0 [0,1,2,3]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 3227 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,3]))) (BP 2 (DG 5 0) (DG 5 0)))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (SB (SW 199 0 0 0 0 [0,4,4,1])) (DF 5) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,3]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 747 0 2 0 0 [0,1,3,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 747 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3203 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 3233 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,3]))) (BP 2 (DG 5 0) (DG 5 0))) (DG 2 1)))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 747 0 1 0 0 [0,1,2,3])) (DG 4 1))) (DG 2 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,4]))) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 1) (BP 2 (DR 4) (DN (SW 747 0 1 0 0 [0,1,2,3]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,3]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 3238 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,3]))) (DL 4))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1103 0 2 0 0 [0,1,3,4,5])) (DG 5 0)))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 1) (BP 2 (DN (SW 1117 0 2 0 0 [0,1,3,4,5])) (DG 5 0)))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 202 0 0 0 0 [3,3,0,1])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 288 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3249 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 4 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3250 0 1 2 0 [0,1,2,3,4,5])))) (DG 4 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 3243 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3251 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 466 0 2 0 0 [1,3,5]))) (DG 3 0)) (BS 2 (DG 4 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 49 0 0 0 0 [5,1])) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 3248 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2044 1 0 2 0 [3,5,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 2516 0 1 2 0 [0,1,2,3,4])) (DG 3 1)))))))) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (TR (D (BS 1 (DL 0) (BP 1 (DG 1 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (SB (SW 66 0 0 0 0 [1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 400 0 2 0 0 [4,1,3])) (DF 2) (DF 2) (SB (SW 400 0 2 0 0 [4,1,3])) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 3253 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3225 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 5 0))) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (SB (SW 42 2 0 0 0 [3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DN (SW 2025 0 1 2 0 [1,2,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 188 2 0 0 0 [1,1,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3192 0 1 2 0 [0,1,2,3,4,5])) (DG 4 1)) (DG 4 0)) (DR 3)) (DL 3)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 106 1 0 0 0 [2,0,2])) (DG 3 1)) (DG 3 0)) (DR 2)) (DL 2)))) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 559 0 2 0 0 [0,0,2,5]))) (DG 4 0)) (DR 3)) (DL 3)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 46 2 0 0 0 [1,4]))) (DG 3 0)) (DR 2)) (DL 2)))) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 3258 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 559 0 2 0 0 [0,0,2,5]))) (DG 4 0))) (DL 3)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [0,2])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 559 0 1 0 0 [0,0,1,3]))) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 46 1 0 0 0 [0,2]))) (DG 3 0))) (BP 1 (DR 0) (DG 2 0))))) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2513 0 1 2 0 [0,2,3,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DN (SW 738 0 2 0 0 [0,1,3,5]))) (BP 2 (DN (SW 736 0 2 0 0 [0,1,3,5])) (DG 5 0))) (BS 2 (DG 4 0) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 168 0 0 0 0 [0,1,3])) (DG 4 0)) (DG 2 0)) (DG 3 0))))) (DF 3) (DF 4) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 3263 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 382 0 1 0 0 [0,1,2])) (DG 4 1)) (BP 2 (DN (SW 382 0 1 0 0 [0,1,2])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 3 1) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 3 1) (DG 5 0))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DR 3)))) (BP 1 (DG 2 1) (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DR 3))))) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DG 4 0) (DR 3)) (BP 2 (DG 5 0) (DR 3))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 3203 0 1 2 0 [0,1,2,3,4,5])))))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 3268 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3203 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3203 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 750 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2858 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2367 0 1 2 0 [0,1,2,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 3) (DN (SW 1000 2 0 0 0 [3,3,5,4,0]))) (DG 4 1))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 203 0 0 0 0 [3,3,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 3273 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3272 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 4 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3273 0 1 2 0 [0,1,2,3,4,5])))) (DG 4 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3274 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2228 1 0 2 0 [3,5,1,2])))) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 57 0 0 0 0 [0,1])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1985 1 2 0 0 [3,4,5]))) (DG 2 0)) (DG 3 0)))))) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 469 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 3278 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 1981 1 2 0 0 [3,4,1])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 689 1 0 0 0 [5,4,0,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3259 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DN (SW 42 2 0 0 0 [3,5])) (DR 3))))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 374 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3230 0 2 1 0 [0,1,3,2,5,4])) (DR 5)) (DG 3 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (SB (SW 594 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3227 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 3284 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3230 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3231 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3232 0 1 2 3 [0,1,2,3,4,5])) (DR 4)) (DL 4)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 3234 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0))) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (SB (SW 873 0 1 0 0 [4,0,1,2,3])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 3234 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0))) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (SB (SW 873 0 1 0 0 [4,0,1,2,3])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3234 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DL 4)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 3289 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3234 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DL 4)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 2 1 0 0 [3,5,4])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 737 2 1 0 0 [3,5,4,2])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 735 2 1 0 0 [3,5,4,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 752 2 1 0 0 [3,5,4,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 99 2 0 0 0 [3,2,5])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 4 1) (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,3]))))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 0) (DN (SW 747 0 1 0 0 [0,1,2,3]))) (DL 4))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 0 2 0 0 [0,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 3295 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [4,5,1])) (DN (SW 410 2 0 0 0 [4,5,0]))) (DL 4))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DN (SW 738 0 2 0 0 [0,1,3,5]))) (BP 2 (DN (SW 736 0 2 0 0 [0,1,3,5])) (DG 5 0))) (BS 2 (DG 4 0) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 168 0 0 0 0 [0,1,3])) (DG 4 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DN (SW 737 0 2 0 0 [0,1,3,4]))) (BP 2 (DN (SW 735 0 2 0 0 [0,1,3,4])) (DN (SW 752 0 2 0 0 [0,1,3,4])))) (BS 2 (DG 5 1) (DG 5 1))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 99 0 0 0 0 [0,4,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl58_ok : checkNarSlice certNarTbl 3300 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 404 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 411 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 700 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (SB (SW 30 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 700 0 1 0 0 [0,1,2,4])) (DG 5 0)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (SB (SW 30 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 442 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 4) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 3303 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 439 0 1 0 0 [0,1,3])) (DN (SW 439 0 1 0 0 [0,1,3]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 439 0 2 0 0 [0,2,5])) (DN (SW 408 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0))) (DG 0 0)))) (SB (SW 21 0 0 0 0 [5,0])) (DF 2) (DF 2) (SB (SW 21 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (BP 2 (DG 2 1) (DG 5 0))) (DG 3 0)) (DG 1 0)) (DG 0 0)))) (DF 5) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 483 1 0 0 0 [4,3,0])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 462 2 0 0 0 [5,4,2]))) (BP 2 (DG 2 1) (DG 5 0))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 3307 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 670 1 2 0 0 [0,2,3,4])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 463 1 0 0 0 [4,3,1])) (DN (SW 463 1 0 0 0 [4,3,1]))))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 38 1 0 0 0 [0,3])) (DN (SW 38 1 0 0 0 [0,3]))))) (BP 1 (DR 0) (DG 3 0))))) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 463 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 38 1 0 0 0 [0,3])) (DR 1)))) (BP 1 (DR 0) (DG 3 0))))) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 302 1 0 0 0 [5,4,3])) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 688 1 2 0 0 [0,2,3,4])) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 3312 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 469 2 0 0 0 [5,4,0])) (DG 2 1)))) (BP 1 (DG 1 1) (DG 3 0))) (DG 0 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 469 2 0 0 0 [5,4,0])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 55 0 0 0 0 [3,0])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2549 0 1 2 0 [0,1,2,3,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl62_ok : checkNarSlice certNarTbl 3316 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2548 0 1 2 0 [0,1,2,3,5])) (DG 2 1)))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 4) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DG 5 0) (DN (SW 2549 0 1 2 0 [0,1,2,3,5])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2549 0 1 2 0 [0,1,2,3,5])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2549 0 1 2 0 [0,1,2,3,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 454 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 3 0) (DG 3 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl63_ok : checkNarSlice certNarTbl 3321 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 454 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 460 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 466 0 2 0 0 [0,2,4])) (DN (SW 469 0 2 0 0 [0,2,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 3 0)))))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 49 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 782 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 3326 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 466 0 1 0 0 [0,1,3]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [5,0])) (DG 4 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 0 1 0 0 [0,1,3])) (DG 4 1)) (BP 2 (DN (SW 466 0 1 0 0 [0,1,3])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 42 0 0 0 0 [5,0])) (DG 4 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 4) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 467 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 42 0 0 0 0 [5,0]))) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 42 0 0 0 0 [3,0]))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 3330 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 0) (DN (SW 2567 0 1 2 0 [0,1,2,3,5])))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DG 5 0) (DN (SW 2568 0 1 2 0 [0,1,2,3,5])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2568 0 1 2 0 [0,1,2,3,5])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 3334 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2568 0 1 2 0 [0,1,2,3,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 45 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 784 0 2 0 0 [0,2,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 38 0 0 0 0 [4,0]))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3314 0 1 2 0 [0,1,2,3,4,5])))) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 497 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 500 1 2 0 0 [3,4,5])) (DG 4 1))) (DG 3 0))) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 3339 sl67 = true := rfl

private def st_3344 : NState := [(NF [0,1,0] [[],[]] [] [] 7 7),(NF [0,2,0] [[],[]] [] [] 7 7),(NF [1,0,1] [[],[]] [] [] 7 7),(NF [1,2,1] [[],[]] [] [] 7 7),(NF [2,0,2] [[],[]] [] [] 7 7),(NF [2,1,2] [[],[]] [] [] 7 7)]
private def t2 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3344 0 1 2 3 [0,1,2,3,4,5])) (DN (SW 3347 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3347 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3355 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3347 1 2 0 0 [3,2,5,4,0,1])) (DN (SW 3355 1 0 2 0 [2,3,0,1,5,4]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3355 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3461 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DN (SW 3349 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3418 0 2 1 0 [1,0,4,5,2,3]))))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3349 1 0 2 0 [2,3,0,1,5,4]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3418 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DG 3 1) (DN (SW 3370 1 2 0 0 [3,2,5,4,0,1]))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3349 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3418 1 0 2 0 [2,3,0,1,5,4]))) (BP 2 (DG 1 1) (DN (SW 3370 0 2 1 0 [1,0,4,5,2,3]))))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3370 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DG 1 1) (DN (SW 3357 0 1 2 0 [0,1,2,3,4,5]))))))))) (SB (SW 1203 0 1 0 0 [4,1,0,5,2,3])) (SB (SW 1327 0 1 0 0 [4,1,0,5,2,3])) (SB (SW 1372 0 1 0 0 [4,1,0,5,2,3])) (SB (SW 766 0 1 0 0 [4,1,5,2])) (SB (SW 1264 0 1 0 0 [4,1,0,5,2,3])) (SB (SW 1517 0 1 0 0 [4,1,0,5,2,3])) (SB (SW 986 0 1 0 0 [4,1,0,5,2])) (SB (SW 832 0 1 0 0 [4,1,0,5,2])))
private theorem t2_ok : checkNarTree certNarTbl st_3344 3 t2 = true := rfl
private def t1 : NarTree := FR 1 t2 (SB (SW 1203 0 2 0 0 [2,0,1,3,4,5])) (SB (SW 1327 0 2 0 0 [2,0,1,3,4,5])) (SB (SW 1372 0 2 0 0 [2,0,1,3,4,5])) (SB (SW 766 0 2 0 0 [2,0,3,4])) (SB (SW 1264 0 2 0 0 [2,0,1,3,4,5])) (SB (SW 1517 0 2 0 0 [2,0,1,3,4,5])) (SB (SW 986 0 2 0 0 [2,0,1,3,4])) (SB (SW 832 0 2 0 0 [2,0,1,3,4]))
private theorem t1_ok : checkNarTree certNarTbl st_3344 1 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 0 t1 (SB (SW 1203 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 1327 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 1372 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 766 1 2 0 0 [0,2,1,5])) (SB (SW 1264 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 1517 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 986 1 2 0 0 [0,2,3,1,5])) (SB (SW 832 1 2 0 0 [0,2,3,1,5]))
private theorem t0_ok : checkNarTree certNarTbl st_3344 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_3344_ok : ∃ st tr, certNarTbl.get 3344 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3344) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def st_3345 : NState := [(NF [0,1,0] [[],[]] [] [] 7 7),(NF [0,2,0] [[],[0]] [] [] 7 7),(NF [1,0,1] [[],[]] [] [] 7 7),(NF [1,2,1] [[],[0]] [] [] 7 7),(NF [2,0,2] [[0],[]] [] [] 7 5),(NF [2,1,2] [[0],[]] [] [] 7 5)]
private def t5 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3347 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3355 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3355 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3418 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3349 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3418 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3370 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3349 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (BP 2 (DN (SW 3370 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3370 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3373 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DN (SW 3357 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5]))))))))) (SB (SW 766 0 1 0 0 [4,1,5,2])) (SB (SW 1517 0 1 0 0 [4,1,0,5,2,3])) (SB (SW 832 0 1 0 0 [4,1,0,5,2])) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (DG 0 1) (DN (SW 1090 0 1 0 0 [4,1,0,5,2])))))))) (DF 1) (SB (SW 1909 0 1 0 0 [4,4,1,0,5,5,2,3])) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (DG 0 0)) (DG 1 0))))))
private theorem t5_ok : checkNarTree certNarTbl st_3345 3 t5 = true := rfl
private def t4 : NarTree := FR 1 t5 (SB (SW 1204 0 2 0 0 [2,0,1,3,4,5])) (SB (SW 884 2 0 0 0 [3,5,4,2,0])) (DF 3) (DF 3) (SB (SW 1265 0 2 0 0 [2,0,1,3,4,5])) (SB (SW 1512 2 0 0 0 [3,5,4,2,1,0])) (SB (SW 987 0 2 0 0 [2,0,1,3,4])) (DF 3)
private theorem t4_ok : checkNarTree certNarTbl st_3345 1 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private def t3 : NarTree := FR 0 t4 (SB (SW 1204 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 884 2 1 0 0 [1,4,5,0,2])) (DF 1) (DF 1) (SB (SW 1265 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 1512 2 1 0 0 [1,4,5,0,3,2])) (SB (SW 987 1 2 0 0 [0,2,3,1,5])) (DF 1)
private theorem t3_ok : checkNarTree certNarTbl st_3345 0 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private theorem st_3345_ok : ∃ st tr, certNarTbl.get 3345 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3345) (tr := t3) rfl (checkNarRoot_of rfl t3_ok)

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3345 0 1 2 3 [0,1,2,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 3352 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3352 1 2 0 0 [3,2,5,4,0,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 3416 2 0 1 0 [4,5,1,0,3,2]))) (BP 2 (DG 1 1) (DN (SW 3384 2 0 1 0 [4,5,1,0,3,2]))))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1)))))))) (SB (SW 1264 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (SB (SW 1774 0 1 0 0 [4,4,1,0,5,5,2])) (DF 1) (SB (SW 964 0 1 0 0 [4,4,0,5,5])) (DF 1) (SB (SW 1922 0 1 0 0 [4,4,1,0,5,5,2,3]))) (SB (SW 450 0 2 0 0 [0,1,5])) (DF 3) (SB (SW 1359 2 0 0 0 [3,5,4,2,1,0])) (DF 3) (SB (SW 1266 0 2 0 0 [2,0,1,3,4,5])) (DF 3) (DF 3) (SB (SW 833 0 2 0 0 [2,0,1,3,4]))) (SB (SW 450 1 2 0 0 [2,3,4])) (DF 1) (SB (SW 1359 2 1 0 0 [1,4,5,0,3,2])) (DF 1) (SB (SW 1266 1 2 0 0 [0,2,3,1,5,4])) (DF 1) (DF 1) (SB (SW 833 1 2 0 0 [0,2,3,1,5])))
]
private theorem sl68_ok : checkNarSlice certNarTbl 3346 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3346 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3354 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3354 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3446 2 0 1 0 [4,5,1,0,3,2])) (DG 1 1)) (BP 2 (DN (SW 3400 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 1) (SB (SW 986 0 1 0 0 [4,1,0,5,2])) (DF 1) (DF 1) (SB (SW 1920 0 1 0 0 [4,4,1,0,5,5,2,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 1169 2 0 0 0 [3,5,4,2,1,0])) (DF 3) (DF 3) (SB (SW 426 0 2 0 0 [2,1,5])) (SB (SW 883 0 2 0 0 [2,0,1,3,5])) (DF 3) (DF 3) (DF 3)) (SB (SW 1169 2 1 0 0 [1,4,5,0,3,2])) (DF 1) (DF 1) (SB (SW 426 1 2 0 0 [0,3,4])) (SB (SW 883 1 2 0 0 [0,2,3,1,4])) (DF 1) (DF 1) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 3347 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3356 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3382 1 2 0 0 [3,2,5,4,0,1]))) (DG 3 0))) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 1225 0 1 0 0 [4,4,1,0,5,3])) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (SB (SW 1773 1 0 0 0 [5,5,3,2,4,0,1]))) (SB (SW 1225 0 2 0 0 [2,2,0,1,3,5])) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (SB (SW 1773 2 0 0 0 [3,3,5,4,2,1,0]))) (SB (SW 385 1 2 0 0 [0,3,4])) (SB (SW 1319 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 341 1 2 0 0 [0,3,4])) (SB (SW 226 1 2 0 0 [0,5,4])) (SB (SW 1352 1 2 0 0 [0,2,3,1,5,4])) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 3348 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1994 0 1 2 0 [0,1,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2235 1 2 0 0 [3,2,0,1])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3348 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 1) (SB (SW 1917 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 3) (DF 3)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 1917 2 0 0 0 [3,3,5,4,2,2,1,0])) (DF 0) (DF 3) (DF 3)) (SB (SW 427 1 2 0 0 [0,3,4])) (SB (SW 573 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (SB (SW 344 1 2 0 0 [0,3,1])) (SB (SW 424 1 2 0 0 [0,3,4])) (SB (SW 1355 1 2 0 0 [0,2,3,1,5,4])) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 3349 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3355 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3418 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3370 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3349 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (BP 2 (DN (SW 3370 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3373 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3373 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DN (SW 3359 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3362 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 3) (SB (SW 1512 1 0 0 0 [5,3,2,4,0,1])) (DF 3) (DF 1) (SB (SW 1511 0 1 0 0 [4,1,0,5,5,2])) (DF 1) (SB (SW 1906 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 3)) (DF 3) (SB (SW 1512 2 0 0 0 [3,5,4,2,1,0])) (DF 3) (DF 0) (SB (SW 1511 0 2 0 0 [2,0,1,3,3,4])) (DF 0) (SB (SW 1906 2 0 0 0 [3,3,5,4,2,2,1,0])) (DF 3)) (SB (SW 1428 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 885 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (SB (SW 1439 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 1513 1 2 0 0 [0,2,3,1,5,4])) (SB (SW 714 1 2 0 0 [0,2,3,1])) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 3350 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3352 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3416 2 0 1 0 [4,5,1,0,3,2]))) (BP 2 (DG 1 1) (DN (SW 3384 2 0 1 0 [4,5,1,0,3,2])))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 3) (DF 3) (SB (SW 833 0 2 0 0 [2,0,1,3,4])) (DF 0) (DF 5) (DF 0) (DF 3) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (DG 1 0)) (DG 0 0)))))) (SB (SW 1265 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 613 1 0 0 0 [5,5,2,4])) (DF 1) (DF 3)) (SB (SW 461 1 2 0 0 [2,3,4])) (DF 1) (DF 0) (DF 0) (SB (SW 589 2 1 0 0 [1,4,0,3])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3354 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3446 2 0 1 0 [4,5,1,0,3,2])) (DG 1 1)) (BP 2 (DN (SW 3400 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (DG 1 0)) (DG 0 0))))) (DF 3) (DF 3) (DF 0) (DF 5) (DF 0) (DF 3) (DF 3)) (DF 1) (SB (SW 987 0 1 0 0 [4,1,0,5,2])) (DF 1) (DF 1) (SB (SW 1919 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 336 1 2 0 0 [0,2,3])) (DF 1) (DF 0) (DF 0) (SB (SW 607 2 1 0 0 [1,4,0,3])) (DF 1) (DF 1) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 3351 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3350 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3379 1 2 0 0 [3,2,5,4,0,1]))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 1266 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1775 1 0 0 0 [5,5,3,2,4,0,1]))) (SB (SW 1266 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1775 2 0 0 0 [3,3,5,4,2,1,0]))) (SB (SW 484 1 2 0 0 [2,3,4])) (DF 0) (SB (SW 1361 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1074 1 2 0 0 [0,2,3,1,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3351 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3399 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 883 0 2 0 0 [2,0,1,3,5])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 833 0 2 0 0 [2,0,1,3,4])) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1921 0 1 0 0 [4,4,1,0,5,5,2,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 2 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl74_ok : checkNarSlice certNarTbl 3353 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3353 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3445 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1918 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1918 2 0 0 0 [3,3,5,4,2,2,1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 1170 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 392 1 2 0 0 [0,3,4])) (SB (SW 688 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 3355 sl75 = true := rfl

private def st_3356 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t7 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1992 0 1 2 0 [0,1,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 1 1)) (BP 2 (DN (SW 2218 0 2 1 0 [1,0,5,2])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2218 0 1 2 0 [0,1,3,4])) (DG 1 1)) (BP 2 (DN (SW 3367 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1989 0 1 2 0 [0,1,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2081 1 0 2 0 [2,3,4])) (DG 1 1)) (BP 2 (DN (SW 2227 1 2 0 0 [3,2,4,0])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2227 2 1 0 0 [5,4,2,1])) (DG 1 1)) (BP 2 (DN (SW 3366 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 1406 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (DN (SW 389 1 0 0 0 [5,2,1])) (DG 0 1)))) (BP 0 (BS 1 (DL 5) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1406 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 1 0)) (BS 2 (DL 3) (BP 2 (DN (SW 389 2 0 0 0 [3,4,0])) (DG 1 1)))) (BP 0 (BS 2 (DL 3) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
private theorem t7_ok : checkNarTree certNarTbl st_3356 1 t7 = true := rfl
private def t6 : NarTree := FR 0 t7 (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (SB (SW 918 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 418 1 2 0 0 [0,3,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 12 1 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))) (DF 0) (SB (SW 380 1 2 0 0 [0,3,1])) (DF 0)
private theorem t6_ok : checkNarTree certNarTbl st_3356 0 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private theorem st_3356_ok : ∃ st tr, certNarTbl.get 3356 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3356) (tr := t6) rfl (checkNarRoot_of rfl t6_ok)

private def st_3357 : NState := [(NF [0,1,0] [[0],[0]] [] [] 1 5),(NF [0,2,0] [[0],[0]] [] [] 7 5),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t9 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3460 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3418 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3370 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3373 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (BP 2 (DN (SW 3370 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3373 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3373 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DN (SW 3359 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3362 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5])))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3362 1 2 0 0 [3,2,5,4,0,1])) (DN (SW 3420 1 0 2 0 [2,3,0,1,5,4])))) (BS 2 (DG 1 0) (BP 2 (DN (SW 3420 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3462 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 1) (SB (SW 1513 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (SB (SW 1862 0 1 0 0 [4,4,1,0,5,5,2])) (DF 1) (SB (SW 1551 0 1 0 0 [4,1,0,5,2,3])) (DF 1)) (DF 0) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,4])) (DF 0) (SB (SW 1551 0 2 0 0 [2,0,1,3,4,5])) (DF 0))
private theorem t9_ok : checkNarTree certNarTbl st_3357 1 t9 = true := rfl
private def t8 : NarTree := FR 0 t9 (DF 0) (SB (SW 1513 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,2,3,1,1,5])) (DF 0) (SB (SW 1551 1 2 0 0 [0,2,3,1,5,4])) (DF 0)
private theorem t8_ok : checkNarTree certNarTbl st_3357 0 t8 = true := checkNarTree_freeze_fast_of rfl t9_ok rfl
private theorem st_3357_ok : ∃ st tr, certNarTbl.get 3357 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3357) (tr := t8) rfl (checkNarRoot_of rfl t8_ok)

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2086 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2078 0 2 1 0 [1,0,5])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2221 0 1 2 0 [0,1,3,4])) (DG 1 1)) (BP 2 (DN (SW 1961 0 1 2 0 [0,3])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2221 1 0 2 0 [2,3,1,5])) (DG 1 1)) (BP 2 (DN (SW 1961 1 0 2 0 [2,1])) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3368 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 2591 0 1 2 0 [0,1,3,4,5])) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [4,0,3])) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 293 0 1 0 0 [4,0,5])) (DG 0 1)) (DL 5)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1121 0 2 0 0 [2,0,1,3,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [2,1,4])) (DG 1 1)) (DL 3)) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 1121 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 325 1 2 0 0 [0,3,5])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 3358 sl76 = true := rfl

private def st_3359 : NState := [(NF [0,1,0] [[0],[0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t11 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3460 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3418 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3370 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3373 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (BP 2 (DN (SW 3370 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3373 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3373 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DN (SW 3359 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3362 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5])))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3362 1 2 0 0 [3,2,5,4,0,1])) (DN (SW 3420 1 0 2 0 [2,3,0,1,5,4])))) (BS 2 (DG 1 0) (BP 2 (DN (SW 3420 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3463 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 1) (SB (SW 1513 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (SB (SW 1862 0 1 0 0 [4,4,1,0,5,5,2])) (DF 1) (SB (SW 1551 0 1 0 0 [4,1,0,5,2,3])) (DF 1)) (DF 0) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,4])) (DF 0) (SB (SW 1551 0 2 0 0 [2,0,1,3,4,5])) (DF 0))
private theorem t11_ok : checkNarTree certNarTbl st_3359 1 t11 = true := rfl
private def t10 : NarTree := FR 0 t11 (DF 0) (SB (SW 1513 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,2,3,1,1,5])) (DF 0) (SB (SW 1551 1 2 0 0 [0,2,3,1,5,4])) (DF 0)
private theorem t10_ok : checkNarTree certNarTbl st_3359 0 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private theorem st_3359_ok : ∃ st tr, certNarTbl.get 3359 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3359) (tr := t10) rfl (checkNarRoot_of rfl t10_ok)

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3373 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3420 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DN (SW 3463 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1551 0 1 0 0 [4,1,0,5,2,3])) (DN (SW 1553 0 1 0 0 [4,1,0,5,2,3])))) (BS 1 (DG 0 0) (BP 1 (DN (SW 1553 1 0 0 0 [5,3,2,4,0,1])) (DN (SW 1565 0 1 0 0 [4,1,0,5,2,3])))))))) (DF 1)) (DF 0) (SB (SW 1515 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (SB (SW 1429 2 0 0 0 [3,5,4,2,1,0])) (DF 0)) (DF 0) (SB (SW 1515 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1429 2 1 0 0 [1,4,5,0,3,2])) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 3360 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3371 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DG 1 1) (DN (SW 3360 0 1 2 0 [0,1,2,3,4,5])))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 3388 0 2 1 0 [1,0,4,5,2,3])))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3388 1 2 0 0 [3,2,5,4,0,1])))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3434 2 0 1 0 [4,5,1,0,3,2]))))))))) (SB (SW 1862 0 1 0 0 [4,4,1,0,5,5,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (SB (SW 1552 0 2 0 0 [2,0,1,3,4,5])) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1552 1 2 0 0 [0,2,3,1,5,4])) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 3361 sl78 = true := rfl

private def st_3362 : NState := [(NF [0,1,0] [[0],[0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[0],[0]] [] [] 1 7),(NF [1,2,1] [[0],[2,0]] [] [] 1 7),(NF [2,0,2] [[2,0],[0]] [] [] 1 7),(NF [2,1,2] [[2,0],[0]] [] [] 1 7)]
private def t13 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3459 2 0 1 0 [4,5,1,0,3,2])) (DG 1 1)) (BP 2 (DN (SW 3413 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3415 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3406 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3409 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3415 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (BP 2 (DN (SW 3406 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3409 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3372 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3361 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3404 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3404 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DN (SW 3455 2 0 1 0 [4,5,1,0,3,2])) (DG 1 1)))))))) (DF 1) (SB (SW 1551 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1584 0 1 0 0 [4,1,0,5,2,3])) (DG 0 1)) (DL 5)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 740 0 2 0 0 [2,3,4,5])) (DG 1 1))) (DG 0 0)))) (DF 1) (SB (SW 201 0 0 0 0 [2,2,3,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 1553 0 2 0 0 [2,0,1,3,4,5])) (DF 0))
private theorem t13_ok : checkNarTree certNarTbl st_3362 1 t13 = true := rfl
private def t12 : NarTree := FR 0 t13 (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,5,4])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 201 1 0 0 0 [0,0,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [0,3])) (DF 0))) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,3,1,5,4])) (DF 0)
private theorem t12_ok : checkNarTree certNarTbl st_3362 0 t12 = true := checkNarTree_freeze_fast_of rfl t13_ok rfl
private theorem st_3362_ok : ∃ st tr, certNarTbl.get 3362 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3362) (tr := t12) rfl (checkNarRoot_of rfl t12_ok)

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3376 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3419 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 756 0 1 0 0 [4,1,0,5])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1561 0 1 0 0 [4,1,0,5,2,3]))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3419 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 1561 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 3392 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 3363 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (BS 2 (DG 1 0) (BP 2 (DN (SW 3386 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3435 0 2 1 0 [1,0,4,5,2,3]))))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 3 0) (DN (SW 430 0 1 0 0 [4,0,5])))))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3394 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3443 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))))))) (SB (SW 1561 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 3428 2 0 1 0 [4,5,1,0,3,2]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 3 0) (DN (SW 1097 0 1 0 0 [4,0,5,2,3])))))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 3366 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 2604 1 0 2 0 [2,3,0,1,5]))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 975 2 0 0 0 [3,5,4,2,1])) (DF 0) (DF 0) (SB (SW 213 2 0 0 0 [3,4])) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 2 0 1 0 [4,5,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2020 0 1 2 0 [0,1,3])) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 1 0 2 0 [2,3,1])) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3363 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2590 0 1 2 0 [0,1,3,4,5]))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 1090 0 1 0 0 [4,1,0,5,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1421 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (SB (SW 721 2 0 0 0 [3,2,2,1])) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 1421 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (SB (SW 721 2 1 0 0 [1,0,0,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 3369 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DN (SW 2590 0 1 2 0 [0,1,3,4,5])) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 744 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 744 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3364 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1561 0 1 0 0 [4,1,0,5,2,3])) (DG 3 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 745 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 3371 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2237 0 2 1 0 [1,0,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 1964 1 2 0 0 [3,2])) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1964 0 2 1 0 [1,0])) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3365 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [4,0,3])) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 746 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [2,1])) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 746 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 214 1 2 0 0 [0,3])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 3373 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2093 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2081 0 2 1 0 [1,0,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 1 0 0 [5,4,2,1])) (DG 1 1)) (BP 2 (DN (SW 2018 0 1 2 0 [0,1,3])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 0 1 0 [4,5,0,3])) (DG 3 1)) (BP 2 (DN (SW 2227 1 0 2 0 [2,3,1,5])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3367 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2593 0 1 2 0 [0,1,3,4,5]))) (BP 2 (DN (SW 3366 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2592 0 1 2 0 [0,1,3,4,5])))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1561 0 1 0 0 [4,1,0,5,2,3])) (DG 3 0))) (DG 1 0))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [4,0,3])) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 0) (SB (SW 1543 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DN (SW 389 0 2 0 0 [2,1,5])) (DR 3)) (DL 3)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 1543 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 389 1 2 0 0 [0,3,4])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 3374 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2086 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2078 0 2 1 0 [1,0,5])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2221 0 1 2 0 [0,1,3,4])) (DG 1 1)) (BP 2 (DN (SW 1961 0 1 2 0 [0,3])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2221 1 0 2 0 [2,3,1,5])) (DG 1 1)) (BP 2 (DN (SW 1961 1 0 2 0 [2,1])) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3368 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 2591 0 1 2 0 [0,1,3,4,5])) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [4,0,3])) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 293 0 1 0 0 [4,0,5])) (DG 0 1)) (DL 5)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1121 0 2 0 0 [2,0,1,3,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [2,1,4])) (DG 1 1)) (DL 3)) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 1121 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 325 1 2 0 0 [0,3,5])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 3375 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2088 0 2 1 0 [1,2,3])) (DG 1 1)) (BP 2 (DN (SW 2079 0 2 1 0 [1,0,5])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3414 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3369 2 1 0 0 [5,4,3,2,1,0])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2079 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2023 1 0 2 0 [2,0,1])) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1965 0 2 1 0 [1,0])) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3369 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 2589 1 0 2 0 [2,3,0,1,5])) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 2605 0 1 2 0 [0,1,2,3,5])) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (SB (SW 1199 1 0 0 0 [5,5,3,2,4,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1093 1 0 0 0 [5,2,4,0,1])) (DG 0 1))) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1199 1 2 0 0 [0,0,2,3,1,4])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1093 1 2 0 0 [0,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 0) (SB (SW 747 0 2 0 0 [2,0,1,3])) (DF 0) (DF 0) (SB (SW 430 0 2 0 0 [2,1,3])) (DF 0) (SB (SW 1554 0 2 0 0 [2,0,1,3,4,5])) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 3376 sl86 = true := rfl

private def st_3377 : NState := [(NF [0,1,0] [[0],[0]] [] [] 7 5),(NF [0,2,0] [[0],[0]] [] [] 7 5),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t15 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3418 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3370 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3373 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (BP 2 (DN (SW 3370 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3373 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3373 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DN (SW 3359 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3362 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5])))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3362 1 2 0 0 [3,2,5,4,0,1])) (DN (SW 3420 1 0 2 0 [2,3,0,1,5,4])))) (BS 2 (DG 1 0) (BP 2 (DN (SW 3420 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3462 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 1) (SB (SW 1513 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (SB (SW 1862 0 1 0 0 [4,4,1,0,5,5,2])) (DF 1) (SB (SW 1551 0 1 0 0 [4,1,0,5,2,3])) (DF 1)) (DF 0) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,4])) (DF 0) (SB (SW 1551 0 2 0 0 [2,0,1,3,4,5])) (DF 0))
private theorem t15_ok : checkNarTree certNarTbl st_3377 1 t15 = true := rfl
private def t14 : NarTree := FR 0 t15 (DF 0) (SB (SW 1513 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,2,3,1,1,5])) (DF 0) (SB (SW 1551 1 2 0 0 [0,2,3,1,5,4])) (DF 0)
private theorem t14_ok : checkNarTree certNarTbl st_3377 0 t14 = true := checkNarTree_freeze_fast_of rfl t15_ok rfl
private theorem st_3377_ok : ∃ st tr, certNarTbl.get 3377 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3377) (tr := t14) rfl (checkNarRoot_of rfl t14_ok)

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3416 2 0 1 0 [4,5,1,0,3,2]))) (BP 2 (DG 1 1) (DN (SW 3384 2 0 1 0 [4,5,1,0,3,2])))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (SB (SW 1439 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 614 0 1 0 0 [4,4,0,5])) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3446 2 0 1 0 [4,5,1,0,3,2])) (DG 1 1)) (BP 2 (DN (SW 3402 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 1) (SB (SW 714 0 1 0 0 [4,1,0,5])) (DF 1) (DF 1) (SB (SW 1054 0 1 0 0 [4,1,0,5,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 3378 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2093 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2081 0 2 1 0 [1,0,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 1 0 0 [5,4,2,1])) (DG 1 1)) (BP 2 (DN (SW 2227 0 1 2 0 [0,1,3,4])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2218 2 0 1 0 [4,5,0,3])) (DG 3 1)) (BP 2 (DN (SW 2227 1 0 2 0 [2,3,1,5])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3367 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2593 0 1 2 0 [0,1,3,4,5]))) (BP 2 (DN (SW 3366 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2592 0 1 2 0 [0,1,3,4,5])))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1561 0 1 0 0 [4,1,0,5,2,3])) (DG 3 0))) (DG 1 0))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [4,0,3])) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 0) (SB (SW 1543 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DN (SW 389 0 2 0 0 [2,1,5])) (DR 3)) (BP 2 (DG 5 0) (DR 3))) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1))) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 1543 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 389 1 2 0 0 [0,3,4])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 3380 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 2008 2 0 1 0 [4,5,0]))) (BP 2 (DG 1 1) (DN (SW 2214 2 0 1 0 [4,5,1,0])))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 418 0 1 0 0 [4,0,3])) (DG 0 1)) (DL 5)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 0)))) (SB (SW 12 0 0 0 0 [3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DG 3 1)) (BP 2 (DR 1) (DG 3 1))) (DR 0)))) (SB (SW 12 1 0 0 0 [3,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 3381 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2063 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2058 2 0 1 0 [4,5,0])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DR 1)) (BP 2 (DG 3 1) (DR 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0)) (DF 1) (SB (SW 380 0 1 0 0 [4,0,5])) (DF 1) (DF 1) (SB (SW 657 0 1 0 0 [4,0,5,2])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3382 1 2 0 0 [3,2,5,4,0,1]))) (DG 3 0))) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (BS 2 (DG 1 0) (DG 3 0))))))) (DF 2) (SB (SW 226 1 2 0 0 [0,5,4])) (DF 0) (DF 0) (SB (SW 353 1 2 0 0 [0,1,5])) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 380 1 2 0 0 [0,3,1]))) (DG 3 0))) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0))))) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 3382 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2235 1 2 0 0 [3,2,0,1])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (BS 2 (DG 1 0) (DG 3 0))))))) (DF 2) (SB (SW 424 1 2 0 0 [0,3,4])) (DF 0) (DF 0) (SB (SW 432 1 2 0 0 [0,3,1])) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1352 1 2 0 0 [0,2,3,1,5,4])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 2 0))))) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 845 0 1 0 0 [4,4,0,5,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 845 0 2 0 0 [2,2,1,3,5])) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3463 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1553 0 1 0 0 [4,1,0,5,2,3])) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DN (SW 1565 0 1 0 0 [4,1,0,5,2,3])) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 1553 0 2 0 0 [2,0,1,3,4,5])) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DN (SW 1565 0 2 0 0 [2,0,1,3,4,5])) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))) (DF 0)) (DF 0) (SB (SW 1120 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 704 1 2 0 0 [0,2,3,5])) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 3384 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2246 1 2 0 0 [3,2,0,1])) (DG 1 1)) (BP 2 (DN (SW 2027 0 2 1 0 [1,0,5])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2027 0 1 2 0 [0,1,3])) (DG 1 1)) (BP 2 (DN (SW 2229 0 1 2 0 [0,1,2,3])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2075 1 2 0 0 [3,2,0])) (DG 1 1))) (DG 0 1)))))) (DF 0) (SB (SW 430 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 381 1 2 0 0 [0,3,4])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 3388 0 2 1 0 [1,0,4,5,2,3])))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3434 2 0 1 0 [4,5,1,0,3,2])))) (DG 0 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DG 1 1) (DN (SW 1429 2 0 0 0 [3,5,4,2,1,0])))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 473 2 0 0 0 [5,4,0])))))))) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 337 1 2 0 0 [0,2,3])) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 3386 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3409 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3404 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3455 2 0 1 0 [4,5,1,0,3,2])) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 1552 0 2 0 0 [2,0,1,3,4,5])) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DN (SW 356 2 0 0 0 [3,4,0])) (DG 1 1))))))) (DF 0)) (DF 1) (SB (SW 1429 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 1 2 0 0 [2,3,4])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 3376 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3419 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1199 2 0 0 0 [3,3,5,4,2,0])) (DG 5 0)) (DG 1 0)))))) (DF 0)) (DF 1) (DF 1) (SB (SW 757 0 1 0 0 [4,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1557 1 0 0 0 [5,3,2,4,0,1]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 3388 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 3419 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (SB (SW 1557 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3392 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 774 0 2 0 0 [2,0,1,4]))) (DG 1 0)))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1965 0 2 1 0 [1,0])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2605 0 1 2 0 [0,1,2,3,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))))) (DF 1) (SB (SW 774 0 1 0 0 [4,1,0,2])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1097 0 2 0 0 [2,1,3,4,5])) (DF 0)) (DF 0) (SB (SW 774 2 1 0 0 [1,4,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 3390 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3376 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3421 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1199 0 1 0 0 [4,4,1,0,5,3])) (DG 3 0))) (DG 1 0)) (DL 0)))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 1199 0 2 0 0 [2,2,0,1,3,5])) (DR 3))) (DG 0 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))) (DF 0)) (DF 0) (DF 0) (SB (SW 772 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1558 1 2 0 0 [0,2,3,1,5,4])))
]
private theorem sl95_ok : checkNarSlice certNarTbl 3393 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3414 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (BP 2 (DN (SW 3369 2 0 1 0 [4,5,1,0,3,2])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3369 1 0 2 0 [2,3,0,1,5,4])) (DG 3 1)) (BP 2 (DN (SW 2589 0 1 2 0 [0,1,2,3,4])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2605 1 0 2 0 [2,3,0,1,4])) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 728 1 0 0 0 [5,2,4,1])) (DG 3 0)) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 0 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0)))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1093 0 1 0 0 [4,0,5,2,3])) (DG 3 0)) (DL 5)) (DG 1 0)) (DL 0)))) (DF 1) (DF 3) (DF 1)) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 728 2 0 0 0 [3,4,2,0])) (DR 3)) (BP 2 (DG 5 0) (DR 3))) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DR 3)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1093 0 2 0 0 [2,1,3,4,5])) (DR 3)) (DL 3)) (DG 0 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 0) (SB (SW 1554 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1097 1 2 0 0 [0,3,1,5,4])))
]
private theorem sl96_ok : checkNarSlice certNarTbl 3394 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3358 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 1559 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1256 2 0 0 0 [3,3,5,4,2,1])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1560 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3374 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 3358 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))))) (DL 0))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 1090 0 2 0 0 [2,0,1,3,4]))) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (SB (SW 340 0 2 0 0 [2,1,3])) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (DL 0)))) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1559 1 0 0 0 [5,3,2,4,0,1]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1559 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 1562 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1256 2 0 0 0 [3,3,5,4,2,1])) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1563 1 2 0 0 [0,2,3,1,5,4])))
]
private theorem sl97_ok : checkNarSlice certNarTbl 3395 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3379 1 2 0 0 [3,2,5,4,0,1]))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 589 1 0 0 0 [5,3,4,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 589 2 0 0 0 [3,5,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 1074 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 405 1 2 0 0 [0,3,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3399 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 992 0 1 0 0 [4,1,5,5,2])) (DF 1) (DF 1) (DF 1)) (SB (SW 607 2 0 0 0 [3,5,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2015 1 0 2 0 [2,3,1])) (DG 1 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3383 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 344 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 385 0 2 0 0 [2,1,5])) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DL 2)))) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1))
]
private theorem sl98_ok : checkNarSlice certNarTbl 3398 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3380 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 341 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 1090 0 2 0 0 [2,0,1,3,4]))) (DG 1 0))) (DL 2)))) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1562 1 0 0 0 [5,3,2,4,0,1]))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1562 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2015 1 0 2 0 [2,3,1])) (DG 1 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3383 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 344 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 385 0 2 0 0 [2,1,5])) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DL 2)))) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 3385 0 1 2 0 [0,1,2,3,4,5])))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3424 1 2 0 0 [3,2,5,4,0,1]))))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 1 2 0 0 [0,2,3,1,4])) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 3401 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3407 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3387 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 3433 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)))))))) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 740 0 2 0 0 [2,3,4,5])) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1552 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 1 2 0 0 [0,3,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3430 2 0 1 0 [4,5,1,0,3,2]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 213 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2003 2 0 1 0 [4,5,0])) (DG 3 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3389 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2596 0 1 2 0 [0,1,3,4,5]))) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 740 0 1 0 0 [4,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 721 2 0 0 0 [3,2,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 3404 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2596 0 1 2 0 [0,1,3,4,5])) (DG 1 1)) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3390 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (BP 1 (DG 0 1) (DN (SW 1557 1 0 0 0 [5,3,2,4,0,1])))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2038 1 0 2 0 [2,3,1])) (DG 1 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3391 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 5)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [2,1])) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 3407 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 3393 0 1 2 0 [0,1,2,3,4,5])))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 2607 1 2 0 0 [3,2,4,0,1]))))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (SB (SW 773 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3439 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))))) (DL 0))) (SB (SW 348 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 777 0 2 0 0 [2,0,1,3]))) (DG 1 0))) (DL 0)))) (DF 0) (DF 0)) (SB (SW 1490 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1490 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3395 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 0 1) (DN (SW 1559 1 0 0 0 [5,3,2,4,0,1])))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 3410 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2043 1 0 2 0 [2,3,1])) (DG 1 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3396 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 349 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 341 0 2 0 0 [2,1,5])) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DL 0)))) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3440 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 1093 1 0 0 0 [5,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1353 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 348 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1093 1 2 0 0 [0,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3397 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1562 1 0 0 0 [5,3,2,4,0,1])) (DG 0 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1354 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 3413 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3445 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1367 0 1 0 0 [4,4,1,5,2,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1367 0 2 0 0 [2,2,0,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 392 1 2 0 0 [0,3,4])) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3381 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (SB (SW 1352 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (SB (SW 842 1 0 0 0 [5,5,2,4,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 842 1 2 0 0 [0,0,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2056 0 2 1 0 [1,2,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3401 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1355 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 349 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 3416 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 0 2 1 0 [1,2,3])) (DG 1 1)) (BP 2 (DN (SW 2077 0 2 1 0 [1,0,5])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3411 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3405 2 1 0 0 [5,4,3,2,1,0])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2077 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2073 0 2 1 0 [1,0,2])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3405 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 2600 0 1 2 0 [0,1,2,3,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1490 1 0 0 0 [5,3,2,4,0,1])) (DG 0 1))) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1554 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 298 0 2 0 0 [2,1,3])) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1490 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (TR (D (BS 2 (BP 2 (DN (SW 121 2 0 0 0 [1,0,2])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 3419 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3458 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1)) (BP 2 (DN (SW 3412 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3412 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3410 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3452 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3454 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (BP 2 (DN (SW 3408 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3408 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3403 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3450 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 1553 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1581 1 0 0 0 [5,3,2,4,0,1])) (DG 0 1)) (DL 5)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1553 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1581 2 0 0 0 [3,5,4,2,1,0])) (DG 1 1)) (DL 3)) (DG 0 0)) (DL 2))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,2,3,1])) (DR 1))) (DR 0)))) (DF 1) (SB (SW 53 1 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 53 2 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 3420 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 0 2 1 0 [1,2,3])) (DG 1 1)) (BP 2 (DN (SW 2077 0 2 1 0 [1,0,5])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3411 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3405 2 1 0 0 [5,4,3,2,1,0])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2077 2 0 1 0 [4,5,0])) (DG 1 1)) (BP 2 (DN (SW 2073 0 2 1 0 [1,0,2])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3405 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 2600 0 1 2 0 [0,1,2,3,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1490 1 0 0 0 [5,3,2,4,0,1])) (DG 0 1))) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1554 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 298 0 2 0 0 [2,1,3])) (DG 1 1)) (DL 3)) (DG 0 0)) (DL 2))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1490 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (TR (D (BS 2 (BP 2 (DN (SW 121 2 0 0 0 [1,0,2])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 3421 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3463 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DG 0 0) (BP 1 (DN (SW 1565 0 1 0 0 [4,1,0,5,2,3])) (DG 0 1))) (DG 1 0))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (DL 2) (BP 0 (BS 2 (DG 1 0) (BP 2 (DN (SW 1565 0 2 0 0 [2,0,1,3,4,5])) (DG 1 1))) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3434 2 0 1 0 [4,5,1,0,3,2])))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 473 2 0 0 0 [5,4,0])))) (DG 0 0))))) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 473 2 1 0 0 [4,5,2])))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl108_ok : checkNarSlice certNarTbl 3422 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3455 2 0 1 0 [4,5,1,0,3,2])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DG 1 0) (BP 2 (DN (SW 356 2 0 0 0 [3,4,0])) (DG 1 1))) (DG 0 0))))) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 356 2 1 0 0 [1,5,2])) (DR 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 1) (SB (SW 704 0 1 0 0 [4,1,0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 3419 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (SB (SW 1558 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 3421 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (SB (SW 1558 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 3424 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3392 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DG 1 1) (DN (SW 774 0 2 0 0 [2,0,1,4]))) (DG 1 0)) (DG 0 0))))) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 774 1 2 0 0 [0,2,3,5]))) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2605 1 0 2 0 [2,3,0,1,4])) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 3 0) (DG 3 0))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DR 3))) (DG 0 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 1097 1 2 0 0 [0,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3375 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1560 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1131 0 2 0 0 [2,0,1,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 1560 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 3427 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2013 2 0 1 0 [4,0,3])) (DG 3 1)) (BP 2 (DN (SW 2025 1 0 2 0 [2,3,1])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 389 0 2 0 0 [2,1,5])) (DR 3)) (BP 2 (DG 5 0) (DR 3))) (DG 0 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [1,0,4,5,2,3])) (DG 3 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1563 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 0 2 0 0 [2,0,1,3,4])) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 1563 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3424 1 2 0 0 [3,2,5,4,0,1])))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 704 1 2 0 0 [0,2,3,5])))))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 3433 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 337 1 2 0 0 [0,2,3])) (DR 1))))))) (DF 0)) (DF 1) (SB (SW 337 0 1 0 0 [4,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 3430 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3452 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3450 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1127 1 2 0 0 [0,2,3,1,4])) (DR 1))) (DR 0))))) (DF 0)) (DF 1) (SB (SW 473 0 1 0 0 [1,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 473 0 2 0 0 [0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2085 0 2 1 0 [1,0,5])) (DG 1 1)) (BP 2 (DN (SW 1966 0 2 1 0 [1,0])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 1966 2 0 1 0 [4,5])) (DG 1 1)) (BP 2 (DN (SW 2074 0 2 1 0 [1,0,2])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 298 0 2 0 0 [2,1,3])) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 3434 sl112 = true := rfl

private def st_3436 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 2 1),(NF [0,2,0] [[0,1],[0,1]] [] [] 2 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 2 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 2 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 2 7)]
private def t17 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [3,2,5,4,0,1])) (DN (SW 3420 1 0 2 0 [2,3,0,1,5,4]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3462 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1574 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [4,1,0,5,2,3])) (DN (SW 1553 0 1 0 0 [4,1,0,5,2,3]))) (DG 0 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [5,3,2,4,0,1])) (DN (SW 1565 0 1 0 0 [4,1,0,5,2,3]))) (DG 0 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1574 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [2,0,1,3,4,5])) (DN (SW 1553 0 2 0 0 [2,0,1,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [3,5,4,2,1,0])) (DN (SW 1565 0 2 0 0 [2,0,1,3,4,5]))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))))
private theorem t17_ok : checkNarTree certNarTbl st_3436 1 t17 = true := rfl
private def t16 : NarTree := FR 0 t17 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,2,3,1,5,4])) (DN (SW 1553 1 2 0 0 [0,2,3,1,5,4]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,4,5,0,3,2])) (DN (SW 1565 1 2 0 0 [0,2,3,1,5,4]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t16_ok : checkNarTree certNarTbl st_3436 0 t16 = true := checkNarTree_freeze_fast_of rfl t17_ok rfl
private theorem st_3436_ok : ∃ st tr, certNarTbl.get 3436 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3436) (tr := t16) rfl (checkNarRoot_of rfl t16_ok)

private def st_3437 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 2 5),(NF [1,0,1] [[0,1],[0,1]] [] [] 2 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 5),(NF [2,0,2] [[0,1],[0,1]] [] [] 2 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 2 7)]
private def t19 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 3362 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3420 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [3,2,5,4,0,1])) (DN (SW 3420 1 0 2 0 [2,3,0,1,5,4]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [4,5,1,0,3,2])) (DN (SW 3462 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1574 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [4,1,0,5,2,3])) (DN (SW 1553 0 1 0 0 [4,1,0,5,2,3]))) (DG 0 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [5,3,2,4,0,1])) (DN (SW 1565 0 1 0 0 [4,1,0,5,2,3]))) (DG 0 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1574 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [2,0,1,3,4,5])) (DN (SW 1553 0 2 0 0 [2,0,1,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [3,5,4,2,1,0])) (DN (SW 1565 0 2 0 0 [2,0,1,3,4,5]))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))))
private theorem t19_ok : checkNarTree certNarTbl st_3437 1 t19 = true := rfl
private def t18 : NarTree := FR 0 t19 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,2,3,1,5,4])) (DN (SW 1553 1 2 0 0 [0,2,3,1,5,4]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,4,5,0,3,2])) (DN (SW 1565 1 2 0 0 [0,2,3,1,5,4]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t18_ok : checkNarTree certNarTbl st_3437 0 t18 = true := checkNarTree_freeze_fast_of rfl t19_ok rfl
private theorem st_3437_ok : ∃ st tr, certNarTbl.get 3437 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_3437) (tr := t18) rfl (checkNarRoot_of rfl t18_ok)

private def sl113 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3359 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 3362 0 2 1 0 [1,0,4,5,2,3]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3362 1 2 0 0 [3,2,5,4,0,1]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 3420 2 0 1 0 [4,5,1,0,3,2]))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 0 2 0 0 [2,0,1,3,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 1553 2 0 0 0 [3,5,4,2,1,0]))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1570 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1551 1 2 0 0 [0,2,3,1,5,4]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1553 2 1 0 0 [1,4,5,0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 1577 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1574 0 1 0 0 [4,1,0,5,2,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3367 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2593 0 1 2 0 [0,1,3,4,5]))) (BP 2 (DN (SW 3366 0 1 2 0 [0,1,2,3,4,5])) (DN (SW 2592 0 1 2 0 [0,1,3,4,5])))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1561 0 1 0 0 [4,1,0,5,2,3])) (DG 3 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl113_ok : checkNarSlice certNarTbl 3438 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3367 0 1 2 0 [0,1,2,3,4,5]))) (BP 2 (DG 1 1) (DN (SW 3366 0 1 2 0 [0,1,2,3,4,5])))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 777 0 1 0 0 [4,1,0,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3357 1 2 0 0 [3,2,5,4,0,1]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3362 1 2 0 0 [3,2,5,4,0,1]))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1551 1 2 0 0 [0,2,3,1,5,4]))) (DL 1))) (DL 0))))) (SB (SW 1567 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [5,3,2,4,0,1]))) (SB (SW 1567 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [3,5,4,2,1,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 269 1 0 0 0 [5,2,4])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1))
]
private theorem sl114_ok : checkNarSlice certNarTbl 3440 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3411 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3405 2 1 0 0 [5,4,3,2,1,0])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3405 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 2600 0 1 2 0 [0,1,2,3,5])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1490 1 0 0 0 [5,3,2,4,0,1])) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 348 0 2 0 0 [2,1,5])) (DG 1 1)) (BP 2 (DN (SW 213 0 2 0 0 [2,1])) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (DN (SW 213 2 0 0 0 [3,4])) (DG 1 1)) (BP 2 (DN (SW 216 0 2 0 0 [2,1])) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1490 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 3443 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3377 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1465 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1571 0 1 0 0 [4,1,0,5,2,3]))) (SB (SW 1465 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1571 0 2 0 0 [2,0,1,3,4,5]))) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1770 0 1 0 0 [4,4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 722 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 722 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3398 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 688 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 0 1 0 0 [4,4,0,5,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 0 2 0 0 [2,2,1,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 3444 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3422 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3425 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DN (SW 1558 0 1 0 0 [4,1,0,5,2,3])))))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 3422 0 1 2 0 [0,1,2,3,4,5]))))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 3423 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)))))))) (DF 1) (SB (SW 1127 0 1 0 0 [4,1,0,5,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 3447 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3426 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DN (SW 1558 0 1 0 0 [4,1,0,5,2,3])))))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3427 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (DL 5))) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3429 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DN (SW 1560 1 0 0 0 [5,3,2,4,0,1]))))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1560 1 2 0 0 [0,2,3,1,5,4]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 3451 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 3431 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DN (SW 1563 1 0 0 0 [5,3,2,4,0,1])) (DG 0 1)))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1563 1 2 0 0 [0,2,3,1,5,4]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1474 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2611 0 1 2 0 [0,1,2,3,4])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3432 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,2,3,1])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 356 0 1 0 0 [4,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 3454 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3436 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 1585 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DN (SW 1574 0 1 0 0 [4,1,0,5,2,3]))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 1 1) (DN (SW 1574 0 2 0 0 [2,0,1,3,4,5]))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1585 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1574 1 2 0 0 [0,2,3,1,5,4]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3437 0 1 2 0 [0,1,2,3,4,5]))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 1585 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DN (SW 1574 0 1 0 0 [4,1,0,5,2,3]))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DG 1 1) (DN (SW 1574 0 2 0 0 [2,0,1,3,4,5]))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1585 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1574 1 2 0 0 [0,2,3,1,5,4]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 3456 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3438 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 1581 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DN (SW 1570 2 0 0 0 [3,5,4,2,1,0])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1581 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1570 2 1 0 0 [1,4,5,0,3,2])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1585 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3441 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 1584 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1571 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1581 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1581 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3444 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1483 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1483 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1483 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 3458 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3444 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1483 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1483 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1483 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 3461 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3456 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3453 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3453 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3451 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3453 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (BP 2 (DN (SW 3448 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3448 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3447 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1))) (DR 0)))) (DF 1) (SB (SW 1565 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1585 0 1 0 0 [4,1,0,5,2,3])) (DG 0 1)) (DL 5)) (DR 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1565 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1585 0 2 0 0 [2,0,1,3,4,5])) (DG 1 1)) (DL 3)) (DR 0)) (DL 2))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 3462 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3457 0 1 2 3 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3453 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3453 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3451 1 2 0 0 [3,2,5,4,0,1])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3453 1 0 2 0 [2,3,0,1,5,4])) (DG 1 1)) (BP 2 (DN (SW 3451 0 2 1 0 [1,0,4,5,2,3])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3451 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1)) (BP 2 (DN (SW 3449 0 1 2 0 [0,1,2,3,4,5])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 1565 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1585 0 1 0 0 [4,1,0,5,2,3])) (DG 0 1)) (DL 5)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1565 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1585 0 2 0 0 [2,0,1,3,4,5])) (DG 1 1)) (DL 3)) (DG 0 0)) (DL 2))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,2,3,1,5,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 3463 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 551 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 551 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 1154 0 2 0 0 [0,4,1,2,3,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2077 2 0 1 0 [5,6,2])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 551 0 2 0 0 [0,1,3,5])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 1154 0 2 0 0 [0,4,1,2,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3553 0 1 2 0 [0,1,2,3,4,5,6])) (DG 6 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 3464 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3554 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 0) (DN (SW 241 0 1 0 0 [0,2,5]))) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 241 0 1 0 0 [0,2,4]))) (DL 5))) (DG 2 0)) (DG 1 0)))) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 241 0 1 0 0 [0,2,4]))) (DL 5))) (DG 2 0)) (DG 1 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 305 1 0 0 0 [3,4,2])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 70 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 3467 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 657 0 1 0 0 [0,2,4,5]))) (DG 3 0))) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DG 3 1)) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 3931 1 0 2 0 [2,4,3,0,1,5,6]))) (DG 6 1))) (DG 3 1))) (BP 0 (BS 1 (DG 3 1) (DG 3 1)) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DG 3 1)) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 3932 1 0 2 0 [2,4,3,0,1,5,6]))) (DG 5 1))) (DG 3 1))) (BP 0 (BS 1 (DG 3 1) (DG 3 1)) (DG 1 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 300 2 0 0 0 [3,6,4])) (DG 2 1)) (BP 2 (DN (SW 3579 2 0 1 0 [3,6,4,5,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 1) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 1) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 714 0 1 0 0 [3,2,1,4])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl127_ok : checkNarSlice certNarTbl 3472 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 2720 1 2 0 0 [3,5,4,6,1,2]))) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))))) (DF 0) (SB (SW 69 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 34 1 0 0 0 [2,0])) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 865 1 2 0 0 [2,0,3,4,1]))) (DG 4 0))) (DL 2)))) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [5,6,2,1,4,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 797 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 69 0 0 0 0 [5,0,2])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 5))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 3476 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3376 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3419 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 841 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1561 0 1 0 0 [5,2,1,6,3,4]))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 304 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 1134 2 0 0 0 [4,5,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 301 1 2 0 0 [2,3,6])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 1) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 87 2 0 0 0 [3,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 5) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl129_ok : checkNarSlice certNarTbl 3478 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3376 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3419 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1199 2 0 0 0 [4,4,6,5,3,1])) (DG 6 0)) (DG 2 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1199 2 1 0 0 [1,1,4,5,0,2])) (DG 4 0)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 2) (DF 2) (SB (SW 772 0 1 0 0 [5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1558 0 1 0 0 [5,2,1,6,3,4]))),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 300 2 0 0 0 [4,6,5])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2712 2 1 0 0 [4,6,5,2,0,1])) (DG 5 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2286 2 1 0 0 [4,6,5,2,1])) (DG 5 0)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (DG 3 0)) (DR 2)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (DG 3 0)) (DR 2)) (DG 1 0))))) (DF 0) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl130_ok : checkNarSlice certNarTbl 3481 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2282 1 2 0 0 [2,4,3,6,0])) (DG 5 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2283 1 2 0 0 [2,4,3,6,1])) (DG 5 0)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,6])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 241 0 2 0 0 [0,2,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 911 1 2 0 0 [2,0,3,1,5])) (DF 0) (DF 0) (SB (SW 286 2 1 0 0 [1,5,0])) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2903 1 2 0 0 [3,5,4,0,1,2]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 802 1 2 0 0 [0,2,4,1,5])) (DF 0) (DF 1) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 3484 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 3 0)) (BP 1 (DG 2 0) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 2 1) (BP 1 (DG 2 0) (BS 2 (DG 4 0) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (BS 1 (DG 2 1) (BP 1 (DG 2 0) (DG 2 0)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (SB (SW 0 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 1) (DF 1) (DF 2) (DF 3) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 184 0 0 0 0 [5,0,5,1]))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (DL 4))))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 806 0 1 0 0 [0,5,1,2,4]))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 806 0 1 0 0 [0,5,1,2,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 3488 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 0) (DN (SW 516 0 2 0 0 [0,1,3,6]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 184 0 0 0 0 [4,0,4,1]))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DL 5))) (DG 2 0))))) (SB (SW 184 0 0 0 0 [5,0,5,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 184 0 0 0 0 [5,0,5,1]))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DN (SW 516 0 1 0 0 [0,1,2,4]))))) (DG 2 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DL 5))) (DG 2 0))))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (SB (SW 6 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 3493 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,1,5])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 735 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 71 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 4) (DN (SW 516 2 1 0 0 [4,6,5,3]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6))
]
private theorem sl134_ok : checkNarSlice certNarTbl 3498 sl134 = true := rfl

theorem nar_part6_ok : ∀ i, 3000 ≤ i → i < 3500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 3348
  · 
    by_cases h1 : i < 3188
    · 
      by_cases h2 : i < 3093
      · 
        by_cases h3 : i < 3044
        · 
          by_cases h4 : i < 3018
          · 
            by_cases h5 : i < 3010
            · 
              by_cases h6 : i < 3005
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 3005; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 3010; omega)
            · 
              by_cases h7 : i < 3014
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 3014; omega)
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 3018; omega)
          · 
            by_cases h8 : i < 3028
            · 
              by_cases h9 : i < 3023
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 3023; omega)
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 3028; omega)
            · 
              by_cases h10 : i < 3033
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 3033; omega)
              · 
                by_cases h11 : i < 3039
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 3039; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 3044; omega)
        · 
          by_cases h12 : i < 3065
          · 
            by_cases h13 : i < 3054
            · 
              by_cases h14 : i < 3049
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 3049; omega)
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 3054; omega)
            · 
              by_cases h15 : i < 3059
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 3059; omega)
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 3065; omega)
          · 
            by_cases h16 : i < 3077
            · 
              by_cases h17 : i < 3071
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 3071; omega)
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 3077; omega)
            · 
              by_cases h18 : i < 3083
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 3083; omega)
              · 
                by_cases h19 : i < 3089
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 3089; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 3093; omega)
      · 
        by_cases h20 : i < 3138
        · 
          by_cases h21 : i < 3112
          · 
            by_cases h22 : i < 3102
            · 
              by_cases h23 : i < 3097
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 3097; omega)
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 3102; omega)
            · 
              by_cases h24 : i < 3107
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 3107; omega)
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 3112; omega)
          · 
            by_cases h25 : i < 3123
            · 
              by_cases h26 : i < 3118
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 3118; omega)
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 3123; omega)
            · 
              by_cases h27 : i < 3128
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 3128; omega)
              · 
                by_cases h28 : i < 3132
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 3132; omega)
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 3138; omega)
        · 
          by_cases h29 : i < 3160
          · 
            by_cases h30 : i < 3149
            · 
              by_cases h31 : i < 3143
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 3143; omega)
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 3149; omega)
            · 
              by_cases h32 : i < 3155
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 3155; omega)
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 3160; omega)
          · 
            by_cases h33 : i < 3171
            · 
              by_cases h34 : i < 3165
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 3165; omega)
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 3171; omega)
            · 
              by_cases h35 : i < 3177
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 3177; omega)
              · 
                by_cases h36 : i < 3183
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 3183; omega)
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 3188; omega)
    · 
      by_cases h37 : i < 3278
      · 
        by_cases h38 : i < 3233
        · 
          by_cases h39 : i < 3207
          · 
            by_cases h40 : i < 3197
            · 
              by_cases h41 : i < 3193
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 3193; omega)
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 3197; omega)
            · 
              by_cases h42 : i < 3202
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 3202; omega)
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 3207; omega)
          · 
            by_cases h43 : i < 3218
            · 
              by_cases h44 : i < 3212
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 3212; omega)
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 3218; omega)
            · 
              by_cases h45 : i < 3222
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 3222; omega)
              · 
                by_cases h46 : i < 3227
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 3227; omega)
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 3233; omega)
        · 
          by_cases h47 : i < 3253
          · 
            by_cases h48 : i < 3243
            · 
              by_cases h49 : i < 3238
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 3238; omega)
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 3243; omega)
            · 
              by_cases h50 : i < 3248
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 3248; omega)
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 3253; omega)
          · 
            by_cases h51 : i < 3263
            · 
              by_cases h52 : i < 3258
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 3258; omega)
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 3263; omega)
            · 
              by_cases h53 : i < 3268
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 3268; omega)
              · 
                by_cases h54 : i < 3273
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 3273; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 3278; omega)
      · 
        by_cases h55 : i < 3321
        · 
          by_cases h56 : i < 3300
          · 
            by_cases h57 : i < 3289
            · 
              by_cases h58 : i < 3284
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 3284; omega)
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 3289; omega)
            · 
              by_cases h59 : i < 3295
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 3295; omega)
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 3300; omega)
          · 
            by_cases h60 : i < 3307
            · 
              by_cases h61 : i < 3303
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 3303; omega)
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 3307; omega)
            · 
              by_cases h62 : i < 3312
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 3312; omega)
              · 
                by_cases h63 : i < 3316
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 3316; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 3321; omega)
        · 
          by_cases h64 : i < 3339
          · 
            by_cases h65 : i < 3330
            · 
              by_cases h66 : i < 3326
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 3326; omega)
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 3330; omega)
            · 
              by_cases h67 : i < 3334
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 3334; omega)
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 3339; omega)
          · 
            by_cases h68 : i < 3345
            · 
              by_cases h69 : i < 3344
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 3344; omega)
              · exact (by omega : 3344 = i) ▸ st_3344_ok
            · 
              by_cases h70 : i < 3346
              · exact (by omega : 3345 = i) ▸ st_3345_ok
              · 
                by_cases h71 : i < 3347
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 3347; omega)
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 3348; omega)
  · 
    by_cases h72 : i < 3407
    · 
      by_cases h73 : i < 3374
      · 
        by_cases h74 : i < 3359
        · 
          by_cases h75 : i < 3353
          · 
            by_cases h76 : i < 3350
            · 
              by_cases h77 : i < 3349
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 3349; omega)
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 3350; omega)
            · 
              by_cases h78 : i < 3351
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 3351; omega)
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 3353; omega)
          · 
            by_cases h79 : i < 3356
            · 
              by_cases h80 : i < 3355
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 3355; omega)
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 3356; omega)
            · 
              by_cases h81 : i < 3357
              · exact (by omega : 3356 = i) ▸ st_3356_ok
              · 
                by_cases h82 : i < 3358
                · exact (by omega : 3357 = i) ▸ st_3357_ok
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 3359; omega)
        · 
          by_cases h83 : i < 3363
          · 
            by_cases h84 : i < 3361
            · 
              by_cases h85 : i < 3360
              · exact (by omega : 3359 = i) ▸ st_3359_ok
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 3361; omega)
            · 
              by_cases h86 : i < 3362
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 3362; omega)
              · exact (by omega : 3362 = i) ▸ st_3362_ok
          · 
            by_cases h87 : i < 3369
            · 
              by_cases h88 : i < 3366
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 3366; omega)
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 3369; omega)
            · 
              by_cases h89 : i < 3371
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 3371; omega)
              · 
                by_cases h90 : i < 3373
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 3373; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 3374; omega)
      · 
        by_cases h91 : i < 3386
        · 
          by_cases h92 : i < 3378
          · 
            by_cases h93 : i < 3376
            · 
              by_cases h94 : i < 3375
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 3375; omega)
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 3376; omega)
            · 
              by_cases h95 : i < 3377
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 3377; omega)
              · exact (by omega : 3377 = i) ▸ st_3377_ok
          · 
            by_cases h96 : i < 3381
            · 
              by_cases h97 : i < 3380
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 3380; omega)
              · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 3381; omega)
            · 
              by_cases h98 : i < 3382
              · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 3382; omega)
              · 
                by_cases h99 : i < 3384
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 3384; omega)
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 3386; omega)
        · 
          by_cases h100 : i < 3394
          · 
            by_cases h101 : i < 3390
            · 
              by_cases h102 : i < 3388
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 3388; omega)
              · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 3390; omega)
            · 
              by_cases h103 : i < 3393
              · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 3393; omega)
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 3394; omega)
          · 
            by_cases h104 : i < 3398
            · 
              by_cases h105 : i < 3395
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 3395; omega)
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 3398; omega)
            · 
              by_cases h106 : i < 3401
              · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 3401; omega)
              · 
                by_cases h107 : i < 3404
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 3404; omega)
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 3407; omega)
    · 
      by_cases h108 : i < 3447
      · 
        by_cases h109 : i < 3427
        · 
          by_cases h110 : i < 3419
          · 
            by_cases h111 : i < 3413
            · 
              by_cases h112 : i < 3410
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 3410; omega)
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 3413; omega)
            · 
              by_cases h113 : i < 3416
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 3416; omega)
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 3419; omega)
          · 
            by_cases h114 : i < 3421
            · 
              by_cases h115 : i < 3420
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 3420; omega)
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 3421; omega)
            · 
              by_cases h116 : i < 3422
              · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 3422; omega)
              · 
                by_cases h117 : i < 3424
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 3424; omega)
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 3427; omega)
        · 
          by_cases h118 : i < 3437
          · 
            by_cases h119 : i < 3434
            · 
              by_cases h120 : i < 3430
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 3430; omega)
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 3434; omega)
            · 
              by_cases h121 : i < 3436
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 3436; omega)
              · exact (by omega : 3436 = i) ▸ st_3436_ok
          · 
            by_cases h122 : i < 3440
            · 
              by_cases h123 : i < 3438
              · exact (by omega : 3437 = i) ▸ st_3437_ok
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 3440; omega)
            · 
              by_cases h124 : i < 3443
              · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 3443; omega)
              · 
                by_cases h125 : i < 3444
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 3444; omega)
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 3447; omega)
      · 
        by_cases h126 : i < 3467
        · 
          by_cases h127 : i < 3458
          · 
            by_cases h128 : i < 3454
            · 
              by_cases h129 : i < 3451
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 3451; omega)
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 3454; omega)
            · 
              by_cases h130 : i < 3456
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 3456; omega)
              · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 3458; omega)
          · 
            by_cases h131 : i < 3462
            · 
              by_cases h132 : i < 3461
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 3461; omega)
              · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 3462; omega)
            · 
              by_cases h133 : i < 3463
              · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 3463; omega)
              · 
                by_cases h134 : i < 3464
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 3464; omega)
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 3467; omega)
        · 
          by_cases h135 : i < 3481
          · 
            by_cases h136 : i < 3476
            · 
              by_cases h137 : i < 3472
              · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 3472; omega)
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 3476; omega)
            · 
              by_cases h138 : i < 3478
              · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 3478; omega)
              · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 3481; omega)
          · 
            by_cases h139 : i < 3488
            · 
              by_cases h140 : i < 3484
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 3484; omega)
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 3488; omega)
            · 
              by_cases h141 : i < 3493
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 3493; omega)
              · 
                by_cases h142 : i < 3498
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 3498; omega)
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 3500; omega)

end NarP06

end XYXAvoid
