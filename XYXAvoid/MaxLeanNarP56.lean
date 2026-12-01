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
# Shared Narayana Library Verification Part 56 (states 23592..24025)
-/

@[expose] public section

namespace XYXAvoid

section NarP56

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
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22180 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (SB (SW 4509 1 0 2 0 [8,5,3,4,0,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (SB (SW 4509 0 1 3 0 [6,1,0,2,3,5,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22491 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (SB (SW 4509 1 0 2 0 [8,5,3,4,0,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (SB (SW 4509 0 1 3 0 [6,1,0,2,3,5,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22177 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (SB (SW 6032 1 0 3 0 [5,4,3,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 2) (DF 2) (SB (SW 4509 0 1 2 0 [7,2,0,1,3,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 23592 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22489 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (SB (SW 6032 1 0 3 0 [5,4,3,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 2) (DF 2) (SB (SW 4509 0 1 2 0 [7,2,0,1,3,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22178 2 3 0 1 [7,5,6,8,9,1,2,0,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (SB (SW 4513 0 1 2 0 [8,0,1,9,3,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)) (DF 1) (DF 1) (SB (SW 11030 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22490 2 3 1 0 [7,6,5,9,8,3,4,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (SB (SW 4513 0 1 2 0 [8,0,1,9,3,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)) (DF 1) (DF 1) (SB (SW 11030 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 23595 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22176 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 3) (DF 3) (SB (SW 6032 1 0 2 0 [8,3,2,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (SB (SW 6032 0 1 3 0 [4,1,0,3,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22488 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 3) (DF 3) (SB (SW 6032 1 0 2 0 [8,3,2,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (SB (SW 6032 0 1 3 0 [4,1,0,3,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl2_ok : checkNarSlice certNarTbl 23598 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22179 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 8 0)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22010 0 3 2 1 [2,1,0,7,9,8,6,5,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 0 2 0 0 [3,0,1,4,5])) (DG 8 0)) (DG 2 0)) (DR 4)) (DG 1 0)) (DG 0 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (SB (SW 11049 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 2) (SB (SW 4517 1 0 2 0 [8,3,4,7,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (SB (SW 8940 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22008 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22034 0 3 2 1 [2,1,0,9,8,6,7,3,5,4])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 8938 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (SB (SW 4566 0 1 3 0 [6,0,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1131 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6039 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 23600 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22008 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22034 0 2 3 1 [1,2,0,7,6,8,9,3,4,5]))) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4566 0 1 2 0 [8,0,5,4,9,6,7]))) (DF 1) (DF 1) (SB (SW 8927 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1256 0 3 0 0 [3,3,0,2,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6035 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2013 2 0 1 0 [5,0,3])) (DG 4 1)) (BP 3 (DN (SW 2013 2 0 1 0 [5,0,3])) (DG 4 1))) (DG 3 1)) (BP 2 (BS 3 (BP 3 (DN (SW 1966 3 2 1 0 [9,8])) (DG 4 1)) (BP 3 (DN (SW 2025 1 0 2 0 [2,3,1])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 296 2 0 0 0 [3,5,2])) (DR 4)) (BP 3 (DG 8 0) (DR 4))) (DR 3)) (BP 2 (BS 3 (BP 3 (DN (SW 296 3 0 0 0 [4,7,2])) (DR 4)) (BP 3 (DG 8 0) (DR 4))) (DR 3))) (DG 0 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4))
]
private theorem sl4_ok : checkNarSlice certNarTbl 23602 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2013 3 0 1 0 [7,0,3])) (DG 3 1)) (BP 3 (DN (SW 1966 2 3 1 0 [6,5])) (DG 3 1))) (DG 5 0)) (BP 2 (BS 3 (BP 3 (DN (SW 1966 3 2 1 0 [9,8])) (DG 3 1)) (BP 3 (DN (SW 2007 2 0 1 0 [4,5,0])) (DG 3 1))) (DG 5 0))) (BS 2 (DG 5 1) (DG 5 1)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 389 0 2 0 0 [2,1,5])) (DR 3)) (BP 3 (DG 8 0) (DR 3))) (DG 5 0)) (BP 2 (DG 5 0) (DG 5 0))) (DG 0 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22322 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22329 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 8938 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (SB (SW 4566 0 1 3 0 [6,0,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1131 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6039 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 23604 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22321 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22327 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 2 3 0 0 [3,6,7,4,9])) (DR 4)) (DG 2 0)) (DR 3)) (DG 1 0)) (DG 0 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 11049 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (SB (SW 8940 1 3 0 0 [6,3,4,7,9,8,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 4517 1 2 3 0 [0,3,4,1,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22322 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22329 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4566 0 1 2 0 [8,0,5,4,9,6,7]))) (DF 1) (DF 1) (SB (SW 8927 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1256 0 3 0 0 [3,3,0,2,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6035 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 23606 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22008 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 9057 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (SB (SW 4567 0 1 3 0 [6,0,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6095 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22179 3 0 1 2 [8,9,2,0,1,4,3,7,5,6])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 2 3 0 0 [3,6,7,4,9])) (DR 4)) (DG 2 0)) (DR 3)) (DG 1 0)) (DG 0 0)) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 11178 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (SB (SW 9059 1 3 0 0 [6,3,4,7,9,8,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 4528 1 2 3 0 [0,3,4,1,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 23608 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22033 0 2 3 1 [1,2,0,7,6,8,9,3,4,5]))) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4567 0 1 2 0 [8,0,5,4,9,6,7]))) (DF 1) (DF 1) (SB (SW 9043 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1256 0 3 0 0 [3,3,0,2,5,8])) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6090 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22322 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 9057 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (SB (SW 4567 0 1 3 0 [6,0,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6095 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 23610 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22321 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 2 3 0 0 [3,6,7,4,9])) (DR 4)) (DG 2 0)) (DR 3)) (DG 1 0)) (DG 0 0)) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 11178 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (SB (SW 9059 1 3 0 0 [6,3,4,7,9,8,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 4528 1 2 3 0 [0,3,4,1,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22322 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4567 0 1 2 0 [8,0,5,4,9,6,7]))) (DF 1) (DF 1) (SB (SW 9043 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1256 0 3 0 0 [3,3,0,2,5,8])) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 6090 1 3 2 0 [0,3,5,4,2,8,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 23612 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23545 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0)) (DF 2) (SB (SW 1375 0 1 0 0 [7,7,2,0,8,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22665 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 773 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23547 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 472 0 2 0 0 [2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 472 0 3 0 0 [1,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 23614 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23556 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 472 0 3 0 0 [1,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0)) (DF 2) (SB (SW 472 0 2 0 0 [2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23624 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 472 0 2 0 0 [2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 1) (SB (SW 5536 0 1 3 0 [5,1,0,2,6,4,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23166 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 1367 0 3 0 0 [5,5,1,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 356 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 23617 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22686 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0)) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 992 0 3 0 0 [4,1,6,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23180 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 712 0 2 0 0 [7,9,4,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 1367 0 3 0 0 [4,4,1,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 23540 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])))) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 1375 0 1 0 0 [4,4,1,0,5,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl12_ok : checkNarSlice certNarTbl 23620 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23590 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (BS 3 (DL 2) (BP 3 (DN (SW 337 1 3 0 0 [0,3,5])) (DR 2))))))))) (DF 0)) (DF 2) (SB (SW 337 0 1 0 0 [8,2,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23201 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 786 1 3 0 0 [2,4,8,7])) (DG 4 1)) (DG 4 0)))))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1127 1 2 0 0 [8,4,3,9,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23581 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 704 1 3 0 0 [0,2,4,8])))))))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 23623 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22744 1 3 2 0 [4,3,2,8,9,7,6,5,0,1]))) (DG 4 0)) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 337 1 2 0 0 [0,2,3]))) (DG 4 0)) (DR 1))))))) (DF 0)) (DF 1) (SB (SW 337 0 1 0 0 [5,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23209 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 337 1 2 0 0 [0,2,3])) (DG 4 1)) (DG 4 0)) (DR 1))))))) (DF 0)) (DF 1) (SB (SW 337 0 1 0 0 [5,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 356 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 23626 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23589 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 337 1 2 0 0 [0,2,3])))) (DR 1))))))) (DF 0)) (DF 1) (SB (SW 337 0 1 0 0 [5,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23623 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1))) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 337 1 2 0 0 [0,2,3])) (DG 4 1))) (DR 1))))))) (DF 0)) (DF 1) (SB (SW 337 0 1 0 0 [5,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 356 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 23628 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22761 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0)) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 471 3 1 0 0 [7,8,2]))) (DG 3 0)) (DR 1))))))) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 337 0 1 0 0 [4,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23226 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 1983 1 3 2 0 [2,3,6])) (DG 3 1)) (DG 3 0)) (DR 1))))))) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 707 0 2 0 0 [7,1,9,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 337 0 1 0 0 [4,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl16_ok : checkNarSlice certNarTbl 23630 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23628 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1))) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 337 1 3 0 0 [0,2,3])) (DG 3 1))) (DR 1))))))) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 707 0 2 0 0 [7,1,9,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 337 0 1 0 0 [4,1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22323 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1055 0 2 0 0 [3,0,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23934 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 472 0 1 0 0 [2,0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 472 0 1 0 0 [1,0,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 472 0 3 0 0 [0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 23632 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23819 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 472 0 1 0 0 [1,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 712 0 1 0 0 [7,8,2,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 1367 0 3 0 0 [2,2,0,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23961 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23957 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1127 1 3 0 0 [0,3,5,2,8])) (DR 2))) (DR 1))) (DR 0))))) (DF 0)) (DF 2) (SB (SW 473 0 1 0 0 [2,0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 473 0 1 0 0 [1,0,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 473 0 2 0 0 [0,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 23635 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23847 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23837 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 1127 1 2 0 0 [0,2,3,1,5])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0))))) (DF 0)) (DF 1) (SB (SW 473 0 1 0 0 [1,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 707 0 1 0 0 [7,0,8,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 5566 0 2 3 0 [2,0,1,3,4,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23960 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23956 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 1127 1 2 0 0 [0,2,3,1,5])) (DG 4 1))) (DR 1))) (DR 0))))) (DF 0)) (DF 1) (SB (SW 473 0 1 0 0 [1,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 707 0 1 0 0 [7,0,8,4])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 776 3 0 0 0 [4,8,7,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 23637 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23949 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23945 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1127 1 3 0 0 [0,3,5,2,8])) (DR 2))) (DR 1))) (DR 0))))) (DF 0)) (DF 2) (SB (SW 473 0 1 0 0 [2,0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 473 0 1 0 0 [1,0,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 473 0 2 0 0 [0,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23802 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23796 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 1127 1 2 0 0 [0,2,3,1,5])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0))))) (DF 0)) (DF 1) (SB (SW 473 0 1 0 0 [1,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 707 0 1 0 0 [7,0,8,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 5566 0 2 3 0 [2,0,1,3,4,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 23639 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23948 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23944 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 1127 1 2 0 0 [0,2,3,1,5])) (DG 4 1))) (DR 1))) (DR 0))))) (DF 0)) (DF 1) (SB (SW 473 0 1 0 0 [1,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 707 0 1 0 0 [7,0,8,4])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 776 3 0 0 0 [4,8,7,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 23641 sl21 = true := rfl

private def st_23642 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,3,0] [[0,1],[0,1]] [] [] 2 5),(NF [1,0,1] [[0,1],[0,1]] [] [] 2 5),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 5),(NF [1,3,1] [[0,1],[0,1]] [] [] 2 5),(NF [2,0,2] [[0,1],[0,1]] [] [] 2 5),(NF [2,3,2] [[0,1],[0,1]] [] [] 2 7),(NF [3,1,3] [[0,1],[0,1]] [] [] 2 5),(NF [3,2,3] [[0,1],[0,1]] [] [] 2 7)]
private def t4 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22201 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DN (SW 22001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DN (SW 22107 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22005 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DN (SW 22108 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22110 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DN (SW 23489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22005 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DN (SW 22110 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22108 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DN (SW 23489 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22114 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DN (SW 23491 2 0 3 1 [6,7,1,2,0,9,8,4,3,5]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23491 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 24024 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0)))
private theorem t4_ok : checkNarTree certNarTbl st_23642 15 t4 = true := rfl
private def t3 : NarTree := FR 3 t4 (DF 2) (DF 2) (SB (SW 11343 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10938 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 10944 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10951 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 11201 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10943 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 10956 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10960 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 11204 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0))))
private theorem t3_ok : checkNarTree certNarTbl st_23642 7 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private def t2 : NarTree := FR 2 t3 (DF 1) (DF 1) (SB (SW 11343 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10938 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DN (SW 10944 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10943 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DN (SW 10956 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10951 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DN (SW 11201 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10960 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DN (SW 11204 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))
private theorem t2_ok : checkNarTree certNarTbl st_23642 3 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private def t1 : NarTree := FR 1 t2 (DF 0) (DF 0) (SB (SW 11342 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10936 0 3 2 0 [3,0,2,1,5,8,9,4,6,7])) (DN (SW 10942 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10937 0 3 2 0 [3,0,2,1,5,8,9,4,6,7])) (DN (SW 10955 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10946 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DN (SW 10972 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10958 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DN (SW 11202 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))
private theorem t1_ok : checkNarTree certNarTbl st_23642 1 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 0 t1 (DF 0) (DF 0) (SB (SW 11342 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10936 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DN (SW 10937 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (DL 2)) (BS 3 (BP 3 (DN (SW 10942 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DN (SW 10955 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10946 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DN (SW 10958 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2)) (BS 3 (BP 3 (DN (SW 10972 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DN (SW 11202 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t0_ok : checkNarTree certNarTbl st_23642 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_23642_ok : ∃ st tr, certNarTbl.get 23642 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23642) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def st_23643 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,3,0] [[0,1],[1]] [] [] 2 5),(NF [1,0,1] [[0,1],[0,1]] [] [] 2 5),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 5),(NF [1,3,1] [[0,1],[1]] [] [] 2 5),(NF [2,0,2] [[0,1],[0,1]] [] [] 2 5),(NF [2,3,2] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[1],[0,1]] [] [] 2 7),(NF [3,2,3] [[1],[0,1]] [] [] 2 7)]
private def t8 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21999 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22110 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22108 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22114 2 3 0 1 [7,6,9,8,1,2,0,4,5,3]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 23491 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 11260 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10943 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11092 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10960 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (DG 2 0))) (DG 0 0))) (DL 0)))))
private theorem t8_ok : checkNarTree certNarTbl st_23643 11 t8 = true := rfl
private def t7 : NarTree := FR 1 t8 (DF 0) (DF 0) (SB (SW 11259 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 10936 0 3 2 0 [3,0,2,1,5,8,9,4,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10937 0 3 2 0 [3,0,2,1,5,8,9,4,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 10946 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10958 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))
private theorem t7_ok : checkNarTree certNarTbl st_23643 9 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private def t6 : NarTree := FR 0 t7 (DF 0) (DF 0) (SB (SW 11294 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10936 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10942 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10946 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10972 3 1 2 0 [2,8,9,0,5,3,4,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t6_ok : checkNarTree certNarTbl st_23643 8 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private def t5 : NarTree := FR 3 t6 (SB (SW 11216 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11343 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem t5_ok : checkNarTree certNarTbl st_23643 0 t5 = true := checkNarTree_freeze_fast_of rfl t6_ok rfl
private theorem st_23643_ok : ∃ st tr, certNarTbl.get 23643 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23643) (tr := t5) rfl (checkNarRoot_of rfl t5_ok)

private def st_23644 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 2 5),(NF [0,3,0] [[0,1],[1]] [] [] 2 5),(NF [1,0,1] [[0,1],[0,1]] [] [] 2 5),(NF [1,2,1] [[0,1],[0,1]] [] [] 2 5),(NF [2,1,2] [[0,1],[0,1]] [] [] 2 5),(NF [2,3,2] [[0,1],[1]] [] [] 2 5),(NF [3,0,3] [[1],[0,1]] [] [] 2 7),(NF [3,1,3] [[1],[0,1]] [] [] 2 7),(NF [3,2,3] [[1],[0,1]] [] [] 2 7)]
private def t12 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 3 0 1 2 [7,8,9,2,0,1,3,4,6,5]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22109 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22110 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22194 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 23481 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 11254 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10944 3 0 1 0 [6,9,7,8,2,1,0,5,3,4]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10943 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10956 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0))) (DG 0 0))) (DL 0)))))
private theorem t12_ok : checkNarTree certNarTbl st_23644 11 t12 = true := rfl
private def t11 : NarTree := FR 1 t12 (DF 0) (DF 0) (SB (SW 11344 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10944 0 3 2 0 [3,0,2,1,7,8,9,4,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 11092 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 11201 0 3 2 0 [3,0,2,1,7,8,9,4,6,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))
private theorem t11_ok : checkNarTree certNarTbl st_23644 9 t11 = true := checkNarTree_freeze_fast_of rfl t12_ok rfl
private def t10 : NarTree := FR 0 t11 (DF 0) (DF 0) (SB (SW 11253 3 2 1 0 [2,7,9,8,1,6,5,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10936 3 1 2 0 [2,7,8,9,0,3,4,1,6,5]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10937 3 1 2 0 [2,7,8,9,0,3,4,1,6,5]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10942 3 2 1 0 [2,7,9,8,1,6,5,0,4,3]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10955 3 2 1 0 [2,7,9,8,1,6,5,0,4,3]))) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t10_ok : checkNarTree certNarTbl st_23644 8 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private def t9 : NarTree := FR 3 t10 (SB (SW 11347 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11342 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem t9_ok : checkNarTree certNarTbl st_23644 0 t9 = true := checkNarTree_freeze_fast_of rfl t10_ok rfl
private theorem st_23644_ok : ∃ st tr, certNarTbl.get 23644 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23644) (tr := t9) rfl (checkNarRoot_of rfl t9_ok)

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22025 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2593 0 2 3 0 [1,2,6,7,9]))) (BP 3 (DN (SW 14866 0 1 2 3 [0,1,2,3,4,6,7,8,9])) (DN (SW 2592 0 2 3 0 [1,2,6,7,9])))) (BS 3 (DG 6 0) (DG 6 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 8 1)) (BS 3 (DG 6 0) (DG 6 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11165 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DG 6 0)) (DG 1 0)) (DR 8)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22024 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2593 1 2 3 0 [4,5,7,8,9]))) (BP 3 (DN (SW 22023 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2592 1 2 3 0 [4,5,7,8,9])))) (BS 3 (DG 7 0) (DG 7 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DG 5 0)) (BS 3 (DG 5 0) (DG 5 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11166 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 7 0)) (DG 1 0)) (DG 5 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl22_ok : checkNarSlice certNarTbl 23645 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22024 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 22023 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 7 0) (DG 7 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DG 5 0)) (BS 3 (DG 5 0) (DG 5 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 777 1 2 0 0 [8,5,4,9])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22025 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 14866 0 1 2 3 [0,1,2,3,4,6,7,8,9])))) (BS 3 (DG 6 0) (DG 6 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 8 1)) (BS 3 (DG 6 0) (DG 6 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (SB (SW 777 0 1 0 0 [7,2,0,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl23_ok : checkNarSlice certNarTbl 23647 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21999 2 0 3 1 [6,7,1,2,0,9,8,4,3,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22114 2 3 0 1 [7,6,9,8,1,2,0,4,5,3]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11265 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10936 0 3 2 0 [3,0,2,1,5,8,9,4,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10946 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11265 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10936 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10946 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11352 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11260 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (SB (SW 11352 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11260 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])))
]
private theorem sl24_ok : checkNarSlice certNarTbl 23649 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 3 (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 3 0 1 2 [7,8,9,2,0,1,3,4,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22108 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11270 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10938 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10951 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DG 2 0))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11256 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10936 3 1 2 0 [2,7,8,9,0,3,4,1,6,5]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10942 3 2 1 0 [2,7,9,8,1,6,5,0,4,3]))) (DL 2))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11217 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11254 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (SB (SW 11211 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11259 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])))
]
private theorem sl25_ok : checkNarSlice certNarTbl 23650 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 2 0 3 1 [5,7,6,1,2,0,8,9,3,4]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 2 1 3 0 [6,7,5,3,4,9,8,1,0,2]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22110 2 3 0 1 [7,5,6,8,9,1,2,0,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11258 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 2 3 0 0 [3,6,7,5,4,9,8,1,2,0]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10943 2 3 0 0 [3,6,7,5,4,9,8,1,2,0]))) (DG 2 0))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11255 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10936 2 3 1 0 [1,5,7,6,2,8,9,0,3,4]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10937 2 3 1 0 [1,5,7,6,2,8,9,0,3,4]))) (DL 2))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11212 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11344 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (SB (SW 11220 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11294 3 0 1 0 [7,8,9,5,2,1,0,6,4,3])))
]
private theorem sl26_ok : checkNarSlice certNarTbl 23651 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21997 2 3 1 0 [6,5,4,9,8,7,3,2,1,0]))) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22001 2 3 0 1 [6,4,5,9,7,8,1,0,3,2]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22001 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22109 2 3 0 1 [6,4,5,9,7,8,1,0,3,2]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11257 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 3) (DN (SW 11076 3 0 2 0 [3,8,7,9,2,0,1,6,4,5]))) (DL 3))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 3) (DN (SW 10944 3 2 0 0 [3,8,9,7,6,5,4,2,1,0]))) (DL 3))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11257 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 11076 2 1 3 0 [1,4,5,6,0,2,3,9,8,7]))) (DG 3 0))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 10944 2 3 1 0 [1,4,6,5,9,7,8,0,3,2]))) (DG 3 0))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11215 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11253 2 0 1 0 [9,6,4,5,7,1,0,8,2,3]))) (SB (SW 11215 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11253 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])))
]
private theorem sl27_ok : checkNarSlice certNarTbl 23652 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22146 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (BP 3 (DN (SW 22144 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1))) (BS 3 (DG 7 0) (DG 7 0))) (BP 2 (BS 3 (BP 3 (DN (SW 22144 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (BP 3 (DN (SW 12151 0 1 2 3 [0,1,2,3,4,6,7,8])) (DG 7 1))) (BS 3 (DG 7 0) (DG 7 0)))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5715 1 0 2 0 [8,3,4,2,1,9,6,7])) (DG 7 0)) (DL 9)) (DG 5 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5715 0 1 3 0 [6,0,2,4,5,7,8,9])) (DR 7)) (DL 7)) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl28_ok : checkNarSlice certNarTbl 23653 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22147 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (BP 3 (DN (SW 22145 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 6 1))) (BS 3 (DG 6 0) (DG 6 0))) (BP 2 (BS 3 (BP 3 (DN (SW 12158 0 1 2 3 [0,1,4,5,6,7,8,9])) (DG 6 1)) (BP 3 (DN (SW 12152 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 6 1))) (BS 3 (DG 6 0) (DG 6 0)))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4582 3 0 1 0 [6,9,7,8,2,1,0])) (DR 6)) (DL 6)) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4316 1 2 0 0 [8,4,5,6,7,0,1])) (DG 6 0)) (DL 9)) (DR 8)) (DG 0 0)) (DG 2 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl29_ok : checkNarSlice certNarTbl 23654 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22148 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (BP 3 (DN (SW 11836 0 1 3 2 [0,2,1,4,8,9,7])) (DG 7 1))) (BS 3 (DG 7 0) (DG 7 0))) (BP 2 (BS 3 (BP 3 (DN (SW 11837 0 1 2 3 [0,1,2,5,6,7,8])) (DG 7 1)) (BP 3 (DN (SW 2600 2 0 3 0 [5,7,1,2,8])) (DG 7 1))) (BS 3 (DG 7 0) (DG 7 0)))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4316 1 2 0 0 [9,3,6,7,8,0,1])) (DG 7 0)) (BP 2 (DG 7 0) (DG 7 0))) (DG 4 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10675 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DR 7)) (DL 7)) (DG 3 0)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl30_ok : checkNarSlice certNarTbl 23655 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22149 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (BP 3 (DN (SW 12159 1 0 3 2 [2,3,1,7,9,5,4,6])) (DG 6 1))) (BS 3 (DG 6 0) (DG 6 0))) (BP 2 (BS 3 (BP 3 (DN (SW 12159 0 1 2 3 [0,1,3,5,6,7,8,9])) (DG 6 1)) (BP 3 (DN (SW 12157 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 6 1))) (BS 3 (DG 6 0) (DG 6 0)))) (BS 2 (DG 5 1) (DG 5 1))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5651 1 0 2 0 [8,3,7,0,1,9,5,6])) (DG 6 0)) (DL 9)) (DG 3 0)) (DG 0 0)) (DR 7)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5651 0 1 3 0 [4,1,5,2,3,6,7,9])) (DR 6)) (DL 6)) (DR 5)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl31_ok : checkNarSlice certNarTbl 23656 sl31 = true := rfl

private def st_23657 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,3,0] [[0,1],[0,1]] [] [] 6 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,3,1] [[0,1],[0,1]] [] [] 6 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 1),(NF [2,3,2] [[0,1],[0,1]] [] [] 6 1),(NF [3,1,3] [[0,1],[0,1]] [] [] 6 1),(NF [3,2,3] [[0,1],[0,1]] [] [] 6 1)]
private def t17 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22201 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DN (SW 22185 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22185 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DN (SW 22193 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22187 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DN (SW 22194 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22195 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DN (SW 23501 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22187 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DN (SW 22195 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22194 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DN (SW 23501 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22196 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DN (SW 23504 2 0 3 1 [6,7,1,2,0,9,8,4,3,5]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23504 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 24025 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0)))
private theorem t17_ok : checkNarTree certNarTbl st_23657 15 t17 = true := rfl
private def t16 : NarTree := FR 3 t17 (DF 2) (DF 2) (SB (SW 11343 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11076 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 11078 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 11092 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 11201 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11077 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 11096 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10960 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 11203 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0))))
private theorem t16_ok : checkNarTree certNarTbl st_23657 7 t16 = true := checkNarTree_freeze_fast_of rfl t17_ok rfl
private def t15 : NarTree := FR 2 t16 (DF 1) (DF 1) (SB (SW 11343 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11076 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DN (SW 11078 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 11077 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DN (SW 11096 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11092 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DN (SW 11201 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10960 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DN (SW 11203 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))
private theorem t15_ok : checkNarTree certNarTbl st_23657 3 t15 = true := checkNarTree_freeze_fast_of rfl t16_ok rfl
private def t14 : NarTree := FR 1 t15 (DF 0) (DF 0) (SB (SW 11342 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10948 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DN (SW 10942 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10957 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DN (SW 10955 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10946 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DN (SW 10972 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10958 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DN (SW 11202 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))
private theorem t14_ok : checkNarTree certNarTbl st_23657 1 t14 = true := checkNarTree_freeze_fast_of rfl t15_ok rfl
private def t13 : NarTree := FR 0 t14 (DF 0) (DF 0) (SB (SW 11342 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10948 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DN (SW 10957 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2)) (BS 3 (BP 3 (DN (SW 10942 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DN (SW 10955 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10946 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DN (SW 10958 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2)) (BS 3 (BP 3 (DN (SW 10972 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DN (SW 11202 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t13_ok : checkNarTree certNarTbl st_23657 0 t13 = true := checkNarTree_freeze_fast_of rfl t14_ok rfl
private theorem st_23657_ok : ∃ st tr, certNarTbl.get 23657 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23657) (tr := t13) rfl (checkNarRoot_of rfl t13_ok)

private def st_23658 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,3,0] [[0,1],[1]] [] [] 6 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,3,1] [[0,1],[1]] [] [] 6 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 1),(NF [2,3,2] [[0,1],[1]] [] [] 6 1),(NF [3,1,3] [[1],[0,1]] [] [] 6 7),(NF [3,2,3] [[1],[0,1]] [] [] 6 7)]
private def t21 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22201 2 3 0 1 [7,6,9,8,1,2,0,4,5,3]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22185 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22195 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22194 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22196 2 3 0 1 [7,6,9,8,1,2,0,4,5,3]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 23504 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 11260 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 11077 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11092 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10960 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (DG 2 0))) (DG 0 0))) (DL 0)))))
private theorem t21_ok : checkNarTree certNarTbl st_23658 11 t21 = true := rfl
private def t20 : NarTree := FR 1 t21 (DF 0) (DF 0) (SB (SW 11259 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 10948 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10957 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 10946 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10958 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))
private theorem t20_ok : checkNarTree certNarTbl st_23658 9 t20 = true := checkNarTree_freeze_fast_of rfl t21_ok rfl
private def t19 : NarTree := FR 0 t20 (DF 0) (DF 0) (SB (SW 11294 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10948 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10942 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10946 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10972 3 1 2 0 [2,8,9,0,5,3,4,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t19_ok : checkNarTree certNarTbl st_23658 8 t19 = true := checkNarTree_freeze_fast_of rfl t20_ok rfl
private def t18 : NarTree := FR 3 t19 (SB (SW 11348 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11343 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem t18_ok : checkNarTree certNarTbl st_23658 0 t18 = true := checkNarTree_freeze_fast_of rfl t19_ok rfl
private theorem st_23658_ok : ∃ st tr, certNarTbl.get 23658 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23658) (tr := t18) rfl (checkNarRoot_of rfl t18_ok)

private def st_23659 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,3,0] [[0,1],[1]] [] [] 6 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 1),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 1),(NF [2,3,2] [[0,1],[1]] [] [] 6 1),(NF [3,0,3] [[1],[0,1]] [] [] 6 7),(NF [3,1,3] [[1],[0,1]] [] [] 6 7),(NF [3,2,3] [[1],[0,1]] [] [] 6 7)]
private def t25 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22201 1 2 0 3 [4,3,5,6,0,1,2,8,9,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22185 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22185 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22193 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22195 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22194 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 23501 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 11254 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 11078 3 0 1 0 [6,9,7,8,2,1,0,5,3,4]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11077 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 11096 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0))) (DG 0 0))) (DL 0)))))
private theorem t25_ok : checkNarTree certNarTbl st_23659 11 t25 = true := rfl
private def t24 : NarTree := FR 1 t25 (DF 0) (DF 0) (SB (SW 11344 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 11078 0 3 2 0 [3,0,2,1,7,8,9,4,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 11092 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 11201 0 3 2 0 [3,0,2,1,7,8,9,4,6,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))
private theorem t24_ok : checkNarTree certNarTbl st_23659 9 t24 = true := checkNarTree_freeze_fast_of rfl t25_ok rfl
private def t23 : NarTree := FR 0 t24 (DF 0) (DF 0) (SB (SW 11253 3 2 1 0 [2,7,9,8,1,6,5,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10948 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10957 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 10942 3 2 1 0 [2,7,9,8,1,6,5,0,4,3]))) (DL 2)) (BS 3 (BP 3 (DR 2) (DN (SW 10955 3 2 1 0 [2,7,9,8,1,6,5,0,4,3]))) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t23_ok : checkNarTree certNarTbl st_23659 8 t23 = true := checkNarTree_freeze_fast_of rfl t24_ok rfl
private def t22 : NarTree := FR 3 t23 (SB (SW 11347 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11342 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem t22_ok : checkNarTree certNarTbl st_23659 0 t22 = true := checkNarTree_freeze_fast_of rfl t23_ok rfl
private theorem st_23659_ok : ∃ st tr, certNarTbl.get 23659 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23659) (tr := t22) rfl (checkNarRoot_of rfl t22_ok)

private def st_23660 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,3,0] [[0,1],[2]] [] [] 6 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,3,1] [[0,1],[2]] [] [] 6 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 1),(NF [2,3,2] [[0,1],[2]] [] [] 6 1),(NF [3,1,3] [[2],[0,1]] [] [] 7 7),(NF [3,2,3] [[2],[0,1]] [] [] 7 7)]
private def t27 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22296 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22332 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22333 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22900 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22190 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22899 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22903 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23933 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7778 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DN (SW 7789 1 0 2 0 [8,5,3,4,2,1,9,6,7]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10334 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 10038 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7779 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DN (SW 7804 1 2 0 0 [8,5,4,3,9,7,6,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10343 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 10677 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5))
private theorem t27_ok : checkNarTree certNarTbl st_23660 1 t27 = true := rfl
private def t26 : NarTree := FR 0 t27 (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)
private theorem t26_ok : checkNarTree certNarTbl st_23660 0 t26 = true := checkNarTree_freeze_fast_of rfl t27_ok rfl
private theorem st_23660_ok : ∃ st tr, certNarTbl.get 23660 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23660) (tr := t26) rfl (checkNarRoot_of rfl t26_ok)

private def st_23661 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 1),(NF [0,3,0] [[0,1],[2]] [] [] 6 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 1),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 1),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 1),(NF [2,3,2] [[0,1],[2]] [] [] 6 1),(NF [3,0,3] [[2],[0,1]] [] [] 7 7),(NF [3,1,3] [[2],[0,1]] [] [] 7 7),(NF [3,2,3] [[2],[0,1]] [] [] 7 7)]
private def t29 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22197 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22188 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22189 0 2 3 1 [1,2,0,6,5,7,9,8,3,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22898 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22191 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23503 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22901 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23929 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7777 0 1 2 0 [7,2,0,1,8,3,9,5,6])) (DN (SW 5501 0 1 2 0 [7,2,0,1,8,4,9,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 5503 0 2 1 0 [7,2,1,0,6,5,8,3])) (DN (SW 4969 1 0 2 0 [8,3,7,2,1,9,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7780 2 1 0 0 [9,6,5,8,3,7,1,0,2])) (DN (SW 6893 2 1 0 0 [9,6,5,8,3,7,1,0,2]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 7805 2 1 0 0 [9,6,5,8,3,7,1,0,2])) (DN (SW 7059 2 1 0 0 [9,6,5,8,3,7,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8))
private theorem t29_ok : checkNarTree certNarTbl st_23661 1 t29 = true := rfl
private def t28 : NarTree := FR 0 t29 (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)
private theorem t28_ok : checkNarTree certNarTbl st_23661 0 t28 = true := checkNarTree_freeze_fast_of rfl t29_ok rfl
private theorem st_23661_ok : ∃ st tr, certNarTbl.get 23661 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23661) (tr := t28) rfl (checkNarRoot_of rfl t28_ok)

private def sl32 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22201 2 3 0 1 [7,6,9,8,1,2,0,4,5,3]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22196 2 3 0 1 [7,6,9,8,1,2,0,4,5,3]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11265 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10948 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10946 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DG 2 0))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11265 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10948 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10946 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11352 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11260 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (SB (SW 11352 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11260 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])))
]
private theorem sl32_ok : checkNarSlice certNarTbl 23662 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 3 (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22201 1 2 0 3 [4,3,5,6,0,1,2,8,9,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22185 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22194 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11270 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11092 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DG 2 0))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11256 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10948 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10942 3 2 1 0 [2,7,9,8,1,6,5,0,4,3]))) (DL 2))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11354 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11254 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (SB (SW 11349 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11259 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])))
]
private theorem sl33_ok : checkNarSlice certNarTbl 23663 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22201 1 3 2 0 [4,3,9,8,6,7,5,0,2,1]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22185 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 2 1 3 0 [6,7,5,3,4,9,8,1,0,2]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22195 2 3 0 1 [7,5,6,8,9,1,2,0,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11258 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11076 2 3 0 0 [3,6,7,5,4,9,8,1,2,0]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11077 2 3 0 0 [3,6,7,5,4,9,8,1,2,0]))) (DG 2 0))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11255 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10948 3 1 2 0 [2,8,9,0,4,3,1,7,6,5]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10957 3 1 2 0 [2,8,9,0,4,3,1,7,6,5]))) (DL 2))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11351 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11344 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (SB (SW 11350 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11294 3 0 1 0 [7,8,9,5,2,1,0,6,4,3])))
]
private theorem sl34_ok : checkNarSlice certNarTbl 23664 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22197 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22189 0 2 3 1 [1,2,0,6,5,7,9,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22191 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22901 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7777 0 1 2 0 [7,2,0,1,8,3,9,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 5503 0 2 1 0 [7,2,1,0,6,5,8,3]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7780 2 1 0 0 [9,6,5,8,3,7,1,0,2]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 7805 2 1 0 0 [9,6,5,8,3,7,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4556 3 1 0 0 [6,9,8,5,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl35_ok : checkNarSlice certNarTbl 23665 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22296 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22190 0 2 3 1 [1,2,0,7,6,8,9,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22333 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22903 2 3 1 0 [7,6,9,8,4,5,3,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7778 0 2 1 0 [8,2,1,0,9,7,6,3,5]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 7779 0 2 1 0 [8,2,1,0,9,7,6,3,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10334 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 10343 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3691 1 0 3 0 [6,3,5,1,2,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl36_ok : checkNarSlice certNarTbl 23666 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22296 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22332 2 0 3 1 [5,7,6,1,2,0,9,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22190 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22899 2 3 1 0 [7,6,5,9,8,4,3,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7778 2 1 0 0 [9,7,6,5,8,4,3,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 7789 2 0 1 0 [9,7,5,6,2,0,8,3,4]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7779 2 1 0 0 [9,7,6,5,8,4,3,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 7804 2 1 0 0 [9,7,6,5,8,4,3,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 3303 0 1 3 0 [5,0,2,6,4,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl37_ok : checkNarSlice certNarTbl 23667 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22197 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22188 0 2 3 1 [1,2,0,5,6,7,9,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22191 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23503 2 0 1 3 [5,6,1,0,2,3,4,9,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7777 0 2 1 0 [7,2,1,0,9,5,8,3,4]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 5501 0 2 1 0 [7,2,1,0,9,6,8,4]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7780 1 2 0 0 [8,4,3,9,5,7,0,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 6893 1 2 0 0 [8,4,3,9,5,7,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3303 0 1 3 0 [5,0,2,6,4,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl38_ok : checkNarSlice certNarTbl 23668 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22296 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22332 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22333 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22900 2 3 0 1 [7,5,6,8,9,1,2,0,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7778 0 1 2 0 [8,2,0,1,9,4,3,5,7]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 7789 0 2 1 0 [8,2,1,0,7,6,9,3,4]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10334 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 10038 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 4230 0 1 3 0 [5,1,0,2,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl39_ok : checkNarSlice certNarTbl 23669 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22201 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22185 2 3 0 1 [6,4,5,9,7,8,1,0,3,2]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22185 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22193 2 3 0 1 [6,4,5,9,7,8,1,0,3,2]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11257 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 3) (DN (SW 11076 3 0 2 0 [3,8,7,9,2,0,1,6,4,5]))) (DL 3))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 3) (DN (SW 11078 3 2 0 0 [3,8,9,7,6,5,4,2,1,0]))) (DL 3))) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 11257 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 11076 2 1 3 0 [1,4,5,6,0,2,3,9,8,7]))) (DG 3 0))) (DL 1)) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 11078 2 3 1 0 [1,4,6,5,9,7,8,0,3,2]))) (DG 3 0))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 11353 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11253 2 0 1 0 [9,6,4,5,7,1,0,8,2,3]))) (SB (SW 11353 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11253 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])))
]
private theorem sl40_ok : checkNarSlice certNarTbl 23670 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22197 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22188 2 0 3 1 [4,6,5,1,0,9,7,8,2,3])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22189 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22898 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7777 2 0 1 0 [9,6,4,5,7,1,8,2,3]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 5501 2 0 1 0 [9,6,4,5,7,0,8,3]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 5503 2 1 0 0 [9,6,5,4,3,2,7,1]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 4969 0 2 1 0 [7,1,9,6,5,8,2,3]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 4241 0 3 1 0 [4,1,6,7,9,5,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6))
]
private theorem sl41_ok : checkNarSlice certNarTbl 23671 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22202 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22896 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22896 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23764 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [9,7,8,4])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2793 1 0 2 0 [8,3,4,0,2,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [9,7,8,4])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2797 1 2 0 0 [8,4,3,7,6,0])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [7,9,6,2])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [7,9,6,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2793 0 1 3 0 [6,0,2,3,4,9])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 2797 0 3 1 0 [6,2,0,9,8,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl42_ok : checkNarSlice certNarTbl 23672 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22203 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22895 0 2 3 1 [1,2,0,5,7,6,9,8,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22902 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23762 2 3 1 0 [7,6,5,9,8,4,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3311 0 1 2 0 [2,0,1,4,5,7])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3120 2 0 1 0 [9,7,5,6,2,0])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3054 1 2 0 0 [8,9,7,5,0,2])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3129 2 0 1 0 [9,7,5,6,2,0])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [7,9,5,2])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [7,9,5,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [7,9,6,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 2797 0 3 1 0 [5,2,0,9,8,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl43_ok : checkNarSlice certNarTbl 23673 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22336 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22894 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22897 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23763 2 3 0 1 [7,5,6,8,9,1,2,0,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2417 0 1 2 0 [8,0,1,4,7])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2422 0 2 1 0 [8,1,0,7,3])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2316 0 1 2 0 [8,0,1,9,7])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2798 0 2 1 0 [8,1,0,7,6,3])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10325 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10338 0 3 1 0 [5,1,2,0,7,8,9,6,4,3])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5508 1 3 0 0 [6,3,4,7,8,5,0,1])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 6895 1 3 0 0 [6,3,4,7,8,5,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl44_ok : checkNarSlice certNarTbl 23674 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22357 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22904 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22904 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23761 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [9,6,7,1])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [9,6,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2316 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3129 2 1 0 0 [9,6,5,4,3,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [6,9,5,3])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 2316 1 0 3 0 [5,2,3,4,9])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [6,9,5,3])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 3129 3 0 1 0 [6,9,7,8,1,0])) (DG 3 1)) (DG 3 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl45_ok : checkNarSlice certNarTbl 23675 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 1 2 3 0 [4,5,3,6,7,9,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11261 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10936 1 3 2 0 [0,3,5,4,2,8,9,1,6,7]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 10607 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11270 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (SB (SW 11226 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11258 1 0 3 0 [6,4,3,5,0,1,2,7,8,9]))) (SB (SW 11218 0 3 2 0 [3,0,2,1,5,8,9,4,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11265 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])))
]
private theorem sl46_ok : checkNarSlice certNarTbl 23676 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21997 1 3 2 0 [4,3,2,8,9,7,6,5,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22001 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11262 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 10938 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (DG 4 0))) (DL 1))) (DL 0))))) (SB (SW 11357 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11257 3 0 1 0 [6,9,7,8,5,1,0,4,2,3]))) (SB (SW 11358 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11255 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (SB (SW 11356 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11256 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])))
]
private theorem sl47_ok : checkNarSlice certNarTbl 23677 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22296 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22333 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7778 0 2 1 0 [8,2,1,0,9,7,6,3,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10334 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 722 1 3 0 0 [6,4,5,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 4232 0 2 3 0 [3,0,1,2,6,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl48_ok : checkNarSlice certNarTbl 23678 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22201 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22185 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11262 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11076 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (DG 4 0))) (DL 1))) (DL 0))))) (SB (SW 11357 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11257 3 0 1 0 [6,9,7,8,5,1,0,4,2,3]))) (SB (SW 11358 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11255 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (SB (SW 11356 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11256 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])))
]
private theorem sl49_ok : checkNarSlice certNarTbl 23679 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22197 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22191 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7777 0 1 2 0 [7,2,0,1,8,3,9,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7780 2 1 0 0 [9,6,5,8,3,7,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4557 3 1 0 0 [6,9,8,5,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 722 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl50_ok : checkNarSlice certNarTbl 23680 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22201 2 3 0 1 [7,6,9,8,1,2,0,4,5,3]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22187 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10948 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 11370 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11258 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (SB (SW 10607 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11270 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (SB (SW 11355 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11265 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])))
]
private theorem sl51_ok : checkNarSlice certNarTbl 23681 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22296 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22190 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7778 1 2 0 0 [8,5,4,3,9,7,6,0,2]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7779 1 2 0 0 [8,5,4,3,9,7,6,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3113 0 1 3 0 [6,0,2,4,5,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 2292 0 3 2 0 [3,2,8,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22197 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22189 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7777 1 0 2 0 [8,4,2,3,7,0,9,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5503 1 2 0 0 [8,4,3,2,6,5,7,0]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (SB (SW 4239 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 3109 0 2 3 0 [2,0,3,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl52_ok : checkNarSlice certNarTbl 23682 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22203 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22902 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3311 0 1 3 0 [1,0,2,4,7,9])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3054 1 3 0 0 [5,6,9,7,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22202 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22896 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [7,9,6,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2793 0 1 3 0 [6,0,2,3,4,9])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 449 2 3 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 23684 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22336 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22897 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2417 0 1 2 0 [8,0,1,4,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2316 0 1 2 0 [8,0,1,9,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10325 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 5508 1 3 0 0 [6,3,4,7,8,5,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 449 2 3 0 0 [3,7,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl54_ok : checkNarSlice certNarTbl 23686 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22296 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22332 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 7782 3 0 1 0 [6,9,7,8,5,1,0,4,3]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 7789 3 1 0 0 [6,9,8,7,3,2,5,0,1]))) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 722 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 4287 3 0 2 0 [4,7,2,0,1,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22197 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22188 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 7777 3 1 0 0 [6,9,8,7,5,3,4,0,1]))) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 5501 3 1 0 0 [6,9,8,7,5,2,4,1]))) (DG 3 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 722 3 2 0 0 [3,8,9,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 2466 1 2 0 0 [8,9,6,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl55_ok : checkNarSlice certNarTbl 23687 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22335 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22895 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3311 1 0 3 0 [3,2,4,1,8,9])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3120 3 1 0 0 [6,9,8,7,3,2])) (DG 4 1)) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 449 2 3 0 0 [3,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22357 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22904 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [9,6,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2316 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 688 3 2 0 0 [3,8,9,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 23689 sl56 = true := rfl

private def st_23691 : NState := [(NF [0,1,0] [[0,1],[2]] [] [] 6 1),(NF [0,2,0] [[0,1],[2]] [] [] 7 1),(NF [1,0,1] [[2],[0,1]] [] [] 6 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,0,2] [[2],[0,1]] [] [] 6 7),(NF [2,3,2] [[2],[2]] [] [] 7 7),(NF [3,0,3] [[2],[0,1]] [] [] 6 7),(NF [3,1,3] [[2],[2]] [] [] 6 7),(NF [3,2,3] [[2],[2]] [] [] 7 7)]
private def t31 : NarTree := (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22906 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23699 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4285 3 0 1 0 [6,7,8,1,0,2,3])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3341 1 3 0 0 [3,4,2,9,0,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7997 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 247 1 3 0 0 [0,2,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 1 0 0 0 [8,4,7,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2801 0 1 2 0 [7,0,8,4,3,9])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,7,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4))
private theorem t31_ok : checkNarTree certNarTbl st_23691 2 t31 = true := rfl
private def t30 : NarTree := FR 1 t31 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3053 0 3 2 0 [2,4,7,8,9,3])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3125 3 2 0 0 [4,8,9,7,3,0])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (TR (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 163 2 0 0 0 [0,1,3])) (DR 2)) (DL 2)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0)
private theorem t30_ok : checkNarTree certNarTbl st_23691 0 t30 = true := checkNarTree_freeze_fast_of rfl t31_ok rfl
private theorem st_23691_ok : ∃ st tr, certNarTbl.get 23691 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23691) (tr := t30) rfl (checkNarRoot_of rfl t30_ok)

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22905 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23700 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4271 1 0 2 0 [8,5,3,4,0,2,9])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3125 1 2 0 0 [8,5,4,3,9,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [7,9,6,2])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3341 1 3 0 0 [4,5,3,9,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [5,8,3,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2801 0 3 2 0 [3,2,5,8,9,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 4938 1 2 3 0 [0,3,4,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 23692 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22336 3 0 1 2 [7,8,9,0,1,4,2,3,6,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22894 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 2417 3 0 1 0 [6,7,8,1,3]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 2422 3 1 0 0 [6,8,7,3,0]))) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 10325 3 0 2 0 [4,8,7,9,2,0,1,3,6,5]))) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 10338 3 2 0 0 [4,8,9,7,3,6,5,2,1,0]))) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 449 1 2 0 0 [8,3,9])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl58_ok : checkNarSlice certNarTbl 23693 sl58 = true := rfl

private def st_23694 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,2,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,3,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,0,2] [[2,0],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[0,1],[2,0]] [] [] 7 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t34 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23299 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23231 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 12460 0 1 2 3 [0,1,2,3,4,6,8,9])) (DG 2 1)) (BP 3 (DN (SW 11722 0 1 2 3 [0,1,2,4,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11954 0 1 3 2 [0,2,5,4,8,6,7])) (DG 2 1)) (BP 3 (DN (SW 2600 0 1 3 0 [0,2,3,5,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11717 0 1 2 3 [0,1,2,3,4,8])) (DG 2 1)) (BP 3 (DN (SW 2600 0 1 3 0 [0,2,3,5,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6099 1 2 0 0 [8,5,4,3,9,7,6,2])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4574 0 1 3 0 [6,0,4,5,7,8,9])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t34_ok : checkNarTree certNarTbl st_23694 3 t34 = true := rfl
private def t33 : NarTree := FR 1 t34 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 0 3 0 0 [3,2,8])) (DG 2 1)) (BP 3 (DN (SW 213 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 2 3 0 0 [4,7])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 213 2 0 0 0 [4,6])) (DG 2 1)) (BP 3 (DN (SW 216 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t33_ok : checkNarTree certNarTbl st_23694 1 t33 = true := checkNarTree_freeze_fast_of rfl t34_ok rfl
private def t32 : NarTree := FR 0 t33 (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9062 1 3 2 0 [0,3,5,4,2,9,1,7,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0)
private theorem t32_ok : checkNarTree certNarTbl st_23694 0 t32 = true := checkNarTree_freeze_fast_of rfl t33_ok rfl
private theorem st_23694_ok : ∃ st tr, certNarTbl.get 23694 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23694) (tr := t32) rfl (checkNarRoot_of rfl t32_ok)

private def st_23695 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,2,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[2,0]] [] [] 7 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[0,1],[2,0]] [] [] 7 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t37 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23300 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 11954 3 1 2 0 [8,9,4,3,5,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 12451 2 1 3 0 [5,6,3,9,8,7,1,0])) (DG 2 1)) (BP 3 (DN (SW 11719 3 1 2 0 [8,9,7,3,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11953 0 1 2 3 [0,1,2,3,5,6,8])) (DG 2 1)) (BP 3 (DN (SW 11718 0 1 3 2 [0,2,1,3,8,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2600 0 1 2 0 [0,1,3,4,5])) (DG 2 1)) (BP 3 (DN (SW 2600 0 1 2 0 [0,1,3,4,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3153 0 1 2 0 [7,0,1,8,5,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5723 1 0 2 0 [8,3,7,0,2,1,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10731 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t37_ok : checkNarTree certNarTbl st_23695 3 t37 = true := rfl
private def t36 : NarTree := FR 1 t37 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 0 2 0 0 [3,1,5])) (DG 2 1)) (BP 3 (DN (SW 213 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 2 3 0 0 [4,6])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 2 3 0 0 [4,6,8])) (DG 2 1)) (BP 3 (DN (SW 216 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)
private theorem t36_ok : checkNarTree certNarTbl st_23695 1 t36 = true := checkNarTree_freeze_fast_of rfl t37_ok rfl
private def t35 : NarTree := FR 0 t36 (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 3 (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10729 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 1) (DF 0)
private theorem t35_ok : checkNarTree certNarTbl st_23695 0 t35 = true := checkNarTree_freeze_fast_of rfl t36_ok rfl
private theorem st_23695_ok : ∃ st tr, certNarTbl.get 23695 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_23695) (tr := t35) rfl (checkNarRoot_of rfl t35_ok)

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21990 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))))) (SB (SW 11332 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 11069 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (DG 1 0)) (DG 4 0)) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11244 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10883 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0)) (DG 3 0)) (DG 0 0))) (DL 5))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 10643 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 3)) (SB (SW 10036 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 11339 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])))
]
private theorem sl59_ok : checkNarSlice certNarTbl 23696 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22468 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 8865 0 1 2 0 [8,2,0,1,9,4,3,5,7]))) (DG 1 0)) (DG 4 0)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10985 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0)) (DG 3 0)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22210 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 10598 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11262 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SB (SW 10598 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11262 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (SB (SW 10597 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11261 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SB (SW 10597 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))
]
private theorem sl60_ok : checkNarSlice certNarTbl 23697 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22211 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,5,4,9,7]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3341 1 0 3 0 [4,3,5,1,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 3125 0 2 3 0 [3,0,1,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 2801 3 1 2 0 [2,8,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22213 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 0 1 0 0 [7,2,0,8,4]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3125 0 1 3 0 [5,1,0,2,6,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9)) (SB (SW 3341 0 2 3 0 [0,1,2,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2801 3 2 1 0 [2,9,1,5,6,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl61_ok : checkNarSlice certNarTbl 23699 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22227 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11372 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11076 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10605 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11363 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SB (SW 10602 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11373 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SB (SW 10603 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11361 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])))
]
private theorem sl62_ok : checkNarSlice certNarTbl 23701 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22228 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11371 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10948 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10608 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11272 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 10604 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11375 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SB (SW 10606 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11268 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22300 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 10600 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl63_ok : checkNarSlice certNarTbl 23702 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22305 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 2) (SB (SW 10630 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22229 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 2542 1 2 0 0 [8,4,9,0,2]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 724 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 724 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 723 1 3 0 0 [0,3,5,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl64_ok : checkNarSlice certNarTbl 23704 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22230 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 2542 1 0 2 0 [8,3,7,5,6]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (SB (SW 2462 1 0 3 0 [5,3,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 724 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (SB (SW 3933 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22234 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2472 0 1 2 0 [8,0,1,9,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 688 2 3 0 0 [3,6,7,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10631 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [1,5,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl65_ok : checkNarSlice certNarTbl 23706 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22241 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22247 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10640 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22335 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8040 1 0 3 0 [5,4,3,0,1,2,6,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 722 0 2 0 0 [3,0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 0 2 0 0 [7,7,1,9,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 2776 3 2 1 0 [2,7,9,1,6,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl66_ok : checkNarSlice certNarTbl 23708 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22342 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 5636 0 1 3 0 [6,1,0,2,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22253 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22254 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22255 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl67_ok : checkNarSlice certNarTbl 23711 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22264 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11011 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10611 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22265 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11008 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 10612 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22266 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 10995 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl68_ok : checkNarSlice certNarTbl 23715 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22267 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 8111 1 2 0 0 [8,4,3,9,5,7,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11055 2 0 1 0 [9,5,6,7,1,2,0,8,3,4]))))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22268 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11083 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22270 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 3132 1 2 3 0 [0,3,4,6,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 23718 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22269 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 724 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22271 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22272 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 7 0)))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl70_ok : checkNarSlice certNarTbl 23721 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22273 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22281 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 10994 2 0 1 0 [9,6,4,5,7,1,0,8,2,3]))))) (DG 0 0))) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22282 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 23724 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22289 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11376 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11089 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11376 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11089 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10615 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11366 0 3 2 0 [3,0,2,1,5,8,9,4,6,7]))) (SB (SW 10615 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11366 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])))
]
private theorem sl72_ok : checkNarSlice certNarTbl 23727 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22290 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11378 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11095 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0))) (BP 0 (DR 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11373 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11087 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) (DG 1 0))) (DG 0 0))) (DL 7))) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10616 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11380 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SB (SW 10618 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11285 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])))
]
private theorem sl73_ok : checkNarSlice certNarTbl 23728 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22291 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11375 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11088 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (DG 1 0))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11374 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10965 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0))) (DG 0 0))) (DL 5))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10643 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11386 3 0 2 0 [4,9,8,2,0,1,3,7,5,6]))) (SB (SW 10623 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11369 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])))
]
private theorem sl74_ok : checkNarSlice certNarTbl 23729 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22292 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11377 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10950 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 11377 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 10950 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (DG 3 0))) (DG 0 0))) (DL 4))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10619 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11382 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (SB (SW 10619 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11382 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])))
]
private theorem sl75_ok : checkNarSlice certNarTbl 23730 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22226 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 10598 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11262 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SB (SW 10598 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11262 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (SB (SW 10597 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11261 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SB (SW 10597 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22234 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2472 0 1 2 0 [8,0,1,9,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 688 2 3 0 0 [3,6,7,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10631 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [1,5,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 23731 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22245 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 722 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 722 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1002 0 2 0 0 [7,7,1,9,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22294 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 10598 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11262 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SB (SW 10598 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11262 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (SB (SW 10597 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11261 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SB (SW 10597 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))
]
private theorem sl77_ok : checkNarSlice certNarTbl 23733 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22296 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8038 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 722 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 722 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 3123 1 2 3 0 [0,3,4,5,1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22297 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4957 3 0 1 0 [6,9,7,8,2,1,0,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 722 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10630 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 3747 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl78_ok : checkNarSlice certNarTbl 23735 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22300 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 10600 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22301 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22304 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 8038 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 5620 1 2 3 0 [0,3,4,5,1,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl79_ok : checkNarSlice certNarTbl 23737 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22305 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 2) (SB (SW 10630 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22293 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11262 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11076 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10605 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11363 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SB (SW 10602 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11360 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SB (SW 10603 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11361 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])))
]
private theorem sl80_ok : checkNarSlice certNarTbl 23740 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22308 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11261 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10948 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10608 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11272 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 10604 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11362 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SB (SW 10606 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11268 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22309 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 614 1 2 0 0 [8,8,4,9]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 724 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 724 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 3127 1 2 3 0 [0,3,4,5,1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl81_ok : checkNarSlice certNarTbl 23742 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22310 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 614 0 1 0 0 [7,7,0,8]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (SB (SW 2463 1 0 3 0 [5,3,1,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 724 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (SB (SW 3933 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22334 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 0 3 0 0 [6,6,2,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 722 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl82_ok : checkNarSlice certNarTbl 23744 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22335 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8040 1 0 3 0 [5,4,3,0,1,2,6,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 722 0 2 0 0 [3,0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 0 2 0 0 [7,7,1,9,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 2776 3 2 1 0 [2,7,9,1,6,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22336 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2472 0 1 2 0 [8,0,1,9,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 688 2 3 0 0 [3,6,7,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10631 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [1,5,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl83_ok : checkNarSlice certNarTbl 23746 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22342 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 5636 0 1 3 0 [6,1,0,2,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22343 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10642 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22344 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10637 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 2775 2 1 3 0 [1,5,6,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl84_ok : checkNarSlice certNarTbl 23748 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22345 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8039 0 1 3 0 [5,1,0,2,6,3,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22346 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6258 0 1 3 0 [1,0,2,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22347 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl85_ok : checkNarSlice certNarTbl 23751 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22348 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1002 0 2 0 0 [7,7,1,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22349 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 8040 1 0 2 0 [8,4,3,0,2,1,9,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 730 0 3 0 0 [5,2,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 3748 2 1 3 0 [1,5,6,0,3,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22350 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 2472 0 1 2 0 [8,0,1,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10638 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 23754 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22351 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (SB (SW 10631 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22357 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 722 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 722 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1002 0 2 0 0 [7,7,1,9,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22359 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10640 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 23757 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22360 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (SB (SW 1002 0 2 0 0 [7,7,1,9,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [5,3,6,9])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22363 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2547 1 0 2 0 [8,3,4,2,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2547 0 1 3 0 [6,0,2,4,9])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2800 2 0 3 0 [4,6,7,3,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2800 3 1 2 0 [2,8,9,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl88_ok : checkNarSlice certNarTbl 23760 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22364 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2544 3 1 0 0 [6,8,5,3,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2546 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (SB (SW 1295 0 3 0 0 [3,3,0,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2800 3 1 2 0 [2,8,9,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl89_ok : checkNarSlice certNarTbl 23762 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22365 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1054 0 1 0 0 [8,2,0,9,4])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [5,1,0,6,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 4628 0 2 3 0 [0,1,2,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 6895 3 1 2 0 [2,8,9,0,3,1,7,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 23763 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22371 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2546 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2546 1 0 3 0 [5,2,3,4,9])) (DG 3 1)) (DG 3 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (SB (SW 2800 3 0 2 0 [3,7,9,2,0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 2800 2 1 3 0 [1,5,6,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22394 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22395 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl91_ok : checkNarSlice certNarTbl 23764 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22396 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22398 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 5636 1 0 2 0 [8,5,3,4,2,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22399 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 10637 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl92_ok : checkNarSlice certNarTbl 23767 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22400 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 10642 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22401 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 6258 0 1 2 0 [2,0,1,4,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22402 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (SB (SW 8039 0 1 2 0 [7,2,0,1,8,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl93_ok : checkNarSlice certNarTbl 23770 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22408 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11011 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10611 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22409 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11008 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 10612 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl94_ok : checkNarSlice certNarTbl 23773 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22410 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 10995 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22412 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11083 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22411 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 9) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11055 2 0 1 0 [9,5,6,7,1,2,0,8,3,4]))))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl95_ok : checkNarSlice certNarTbl 23775 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22413 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 724 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22414 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 3934 3 1 2 0 [2,7,8,0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22415 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl96_ok : checkNarSlice certNarTbl 23778 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22416 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 7 0)))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22417 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22432 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl97_ok : checkNarSlice certNarTbl 23781 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 22433 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (SB (SW 10640 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22435 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 10994 2 0 1 0 [9,6,4,5,7,1,0,8,2,3]))))) (DG 0 0))) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22436 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 9))) (DG 0 0))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl98_ok : checkNarSlice certNarTbl 23784 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22440 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 792 0 2 0 0 [2,1,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (SB (SW 10638 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22455 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11363 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11089 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11363 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11089 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10615 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11366 0 3 2 0 [3,0,2,1,5,8,9,4,6,7]))) (SB (SW 10615 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11366 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])))
]
private theorem sl99_ok : checkNarSlice certNarTbl 23787 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22456 0 1 3 2 [0,2,1,3,4,7,8,9,5,6]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11272 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11095 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11360 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11087 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) (DG 1 0))) (DG 0 0))) (DL 7))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10617 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11367 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SB (SW 10618 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11285 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])))
]
private theorem sl100_ok : checkNarSlice certNarTbl 23789 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22457 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11362 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11088 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (DG 1 0))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11361 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10965 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0))) (DG 0 0))) (DL 5))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10643 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11386 3 0 2 0 [4,9,8,2,0,1,3,7,5,6]))) (SB (SW 10623 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11369 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])))
]
private theorem sl101_ok : checkNarSlice certNarTbl 23790 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22465 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11268 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10950 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 11268 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 10950 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (DG 3 0))) (DG 0 0))) (DL 4))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10620 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11288 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (SB (SW 10620 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11288 1 3 2 0 [0,2,3,8,7,9,1,5,6,4]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22619 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1127 0 3 0 0 [6,1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 23791 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22628 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (SB (SW 4301 1 2 0 0 [9,3,6,7,5,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 5638 1 3 0 0 [6,3,4,7,9,8,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22636 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 4343 3 1 0 0 [6,9,8,7,3,2,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22706 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 23793 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22708 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))))) (DF 2) (SB (SW 1127 0 2 0 0 [8,2,1,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22716 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11000 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22717 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11035 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 23796 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22718 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11003 0 1 2 0 [8,2,0,1,3,5,4,9,6,7]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22722 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11002 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22725 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11001 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 23799 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22727 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22728 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22729 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22730 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 23802 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22738 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0))))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11032 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))))) (DG 0 0)))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22740 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22741 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 2) (SB (SW 730 1 2 0 0 [8,4,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 23806 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22742 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 2) (SB (SW 356 0 2 0 0 [8,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 5638 1 3 0 0 [6,3,4,7,9,8,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22753 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22767 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 8767 1 0 3 0 [5,4,3,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5988 1 0 2 0 [8,3,7,2,1,9,5,6]))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 23809 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22768 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8871 0 1 2 0 [8,2,0,1,3,5,9,6,7]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 8985 1 0 3 0 [6,4,3,5,1,2,7,8,9]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22769 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0))))) (SB (SW 8105 1 0 2 0 [8,3,2,7,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8765 1 0 2 0 [8,3,2,7,1,9,5,4,6]))) (DG 1 0))) (DG 0 0)))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 8873 0 1 3 0 [4,1,0,5,2,3,6,7,9]))) (DG 3 0))) (DG 0 0))))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 23812 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22565 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8870 0 1 2 0 [8,2,0,1,9,4,3,5,7]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11006 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22566 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11014 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0))) (DG 0 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10676 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8951 0 1 2 0 [7,0,1,8,2,3,9,5,6]))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 23814 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22601 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 4310 0 1 3 0 [6,0,2,3,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22602 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 3161 1 3 0 0 [5,6,9,7,0,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22605 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4301 1 2 0 0 [9,3,6,7,5,0,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8042 1 3 0 0 [6,3,4,7,9,8,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 23816 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22619 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1127 0 3 0 0 [6,1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22620 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6260 1 0 3 0 [4,3,5,0,1,2,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22621 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10661 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 23819 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22622 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1127 0 3 0 0 [5,1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22623 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8048 1 3 0 0 [6,3,4,7,9,8,5,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22624 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 23822 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22625 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (SB (SW 4310 0 1 2 0 [8,0,1,3,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [6,5,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22626 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1129 3 0 0 0 [6,9,7,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22627 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (SB (SW 3161 1 2 0 0 [8,9,7,5,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [5,2,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 23825 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22628 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (SB (SW 4301 1 2 0 0 [9,3,6,7,5,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 5638 1 3 0 0 [6,3,4,7,9,8,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22629 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [5,2,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 8042 1 2 0 0 [8,4,3,9,6,5,7,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22636 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 4343 3 1 0 0 [6,9,8,7,3,2,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 23828 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22638 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22647 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 3161 1 2 0 0 [8,9,6,4,0,1])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22652 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 3161 1 2 0 0 [8,9,6,4,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [5,3,6,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl116_ok : checkNarSlice certNarTbl 23831 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22705 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22706 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22707 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))))) (DF 2) (SB (SW 6260 1 0 2 0 [5,3,4,0,2,1,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22708 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))))) (DF 2) (SB (SW 1127 0 2 0 0 [8,2,1,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 23834 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22709 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1127 0 2 0 0 [7,2,1,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22710 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))))) (DF 2) (SB (SW 10661 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22711 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 8048 1 2 0 0 [8,4,3,9,6,5,7,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 23838 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22719 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11035 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22720 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11003 0 1 2 0 [8,2,0,1,3,5,4,9,6,7]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22721 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11000 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 23841 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22723 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11002 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22724 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11001 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22726 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 23844 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22727 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22728 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22729 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 23847 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22730 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22734 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 8048 1 0 2 0 [8,4,2,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22736 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 8048 1 0 2 0 [8,4,2,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 23850 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22739 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0))))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11032 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))))) (DG 0 0)))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22740 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22741 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 2) (SB (SW 730 1 2 0 0 [8,4,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 23853 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22742 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 2) (SB (SW 356 0 2 0 0 [8,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 5638 1 3 0 0 [6,3,4,7,9,8,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22749 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0))))) (DF 1) (SB (SW 4343 3 1 0 0 [6,9,8,7,3,2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22751 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0))))) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 23856 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22753 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22755 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 730 1 3 0 0 [5,3,6,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl125_ok : checkNarSlice certNarTbl 23859 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22770 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8985 1 0 2 0 [8,5,3,4,2,1,9,6,7]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 8871 0 1 3 0 [6,1,0,2,3,4,7,8,9]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22771 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 8767 1 0 3 0 [5,4,3,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5988 1 0 2 0 [8,3,7,2,1,9,5,6]))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 23861 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22567 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8870 0 1 2 0 [8,2,0,1,9,4,3,5,7]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11006 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22568 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11014 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0))) (DG 0 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8951 0 1 2 0 [7,0,1,8,2,3,9,5,6]))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 23863 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22772 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0))))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8765 1 0 2 0 [8,3,2,7,1,9,5,4,6]))) (DG 1 0))) (DG 0 0)))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 8873 0 1 3 0 [4,1,0,5,2,3,6,7,9]))) (DG 3 0))) (DG 0 0))))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22814 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11047 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 11044 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10662 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl128_ok : checkNarSlice certNarTbl 23865 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22815 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DG 1 1)))) (DG 0 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 11103 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 11102 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (DL 2)) (DR 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 10643 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10663 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl129_ok : checkNarSlice certNarTbl 23867 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22816 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11367 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11121 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11386 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11340 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11366 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 11120 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 10665 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11393 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])))
]
private theorem sl130_ok : checkNarSlice certNarTbl 23868 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22817 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11288 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11124 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11369 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11134 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11285 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10967 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 10667 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11395 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])))
]
private theorem sl131_ok : checkNarSlice certNarTbl 23869 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22818 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11365 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11114 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11275 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 11113 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DR 2)) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11386 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 10192 3 0 2 0 [5,8,9,3,2,0,1,4,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11399 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])))
]
private theorem sl132_ok : checkNarSlice certNarTbl 23870 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22852 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11047 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 11044 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))) (DL 2))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10662 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl133_ok : checkNarSlice certNarTbl 23871 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22853 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11380 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11121 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11408 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11340 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11379 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 11120 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 10665 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11393 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])))
]
private theorem sl134_ok : checkNarSlice certNarTbl 23872 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22854 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11382 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11124 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0))) (BP 0 (DR 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11383 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11134 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (DG 1 0))) (DG 0 0))) (DL 7))) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11381 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10967 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 10666 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11410 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])))
]
private theorem sl135_ok : checkNarSlice certNarTbl 23873 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22885 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 11329 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10882 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11387 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11341 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11328 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 11196 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10665 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl136_ok : checkNarSlice certNarTbl 23874 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22886 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 11333 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11197 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11339 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10901 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11330 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 10885 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (DL 2))) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10667 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 23875 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22887 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 11322 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10875 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11321 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 11193 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DR 2)) (DL 2))) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11387 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10192 3 0 2 0 [5,8,9,3,2,0,1,4,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22934 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 5637 0 1 2 0 [8,2,0,1,3,5,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10659 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 23876 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22997 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 3277 2 3 1 0 [1,5,6,0,3,2])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 8043 0 1 3 0 [5,1,0,2,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5647 0 2 3 0 [2,1,3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 22940 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4529 2 1 3 0 [1,0,2,4,9,8,7])) (DG 4 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 4302 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4309 0 2 3 0 [2,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 23878 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 10887 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 2 0 0 [0,1,4,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 5642 0 1 3 0 [4,0,5,2,3,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl140_ok : checkNarSlice certNarTbl 23880 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22945 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6229 0 1 2 0 [2,0,1,3,5,4,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 6184 0 3 1 0 [6,1,2,0,7,8,3,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 6))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9257 0 2 3 0 [3,0,1,2,4,6,7,5,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 926 1 3 0 0 [0,3,5,2,8])) (DF 0) (DF 0) (SB (SW 7059 2 3 1 0 [1,6,7,2,8,0,4,5,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 23881 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22946 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 5702 1 0 2 0 [8,5,3,4,0,2,9,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 0 3 0 0 [6,6,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 0 3 0 0 [3,3,2,5,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (SB (SW 4938 1 2 3 0 [0,3,4,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22950 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 5637 0 1 3 0 [6,1,0,2,3,4,5,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10645 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 23882 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22951 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1337 1 3 0 0 [0,0,3,5,2,8])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5702 1 0 2 0 [8,5,3,4,0,2,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 730 0 3 0 0 [6,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 0 3 0 0 [3,2,5,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22952 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1002 0 2 0 0 [8,8,1,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 0 2 0 0 [3,3,1,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 23884 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22953 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,5])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 3 0 0 [0,2,7,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1002 0 2 0 0 [7,7,1,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl144_ok : checkNarSlice certNarTbl 23886 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22956 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11345 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0))) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8108 2 0 1 0 [9,6,7,1,0,8,3,2,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 7))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9258 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DR 4)) (DG 7 1)) (DG 1 1)) (DG 1 0))) (DL 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0)) (SB (SW 927 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (SB (SW 10677 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 23887 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22957 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7997 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8043 0 1 3 0 [5,1,0,2,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 0 1 0 0 [7,7,0,8,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5642 0 2 3 0 [2,1,3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 22959 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4251 1 2 3 0 [0,2,3,4,1,8,9])) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 4302 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 1002 0 1 0 0 [7,7,0,8,4])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3162 0 2 3 0 [2,3,6,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl146_ok : checkNarSlice certNarTbl 23888 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22986 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 5637 0 1 2 0 [8,2,0,1,3,5,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10659 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22987 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [4,6,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10645 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl147_ok : checkNarSlice certNarTbl 23890 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22990 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,6,7,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 792 0 2 0 0 [2,1,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 730 0 3 0 0 [6,2,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 0 3 0 0 [3,2,5,8])) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22991 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 3 2 0 0 [2,7,9,1])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 792 0 3 0 0 [1,2,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 3 0 0 [0,2,7,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl148_ok : checkNarSlice certNarTbl 23892 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22997 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 3277 2 3 1 0 [1,5,6,0,3,2])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 8043 0 1 3 0 [5,1,0,2,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5647 0 2 3 0 [2,1,3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 22999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4529 2 1 3 0 [1,0,2,4,9,8,7])) (DG 4 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 4302 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4309 0 2 3 0 [2,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 23894 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 10887 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 2 0 0 [0,1,4,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 5642 0 1 3 0 [4,0,5,2,3,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23003 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 3 1)) (BP 3 (DN (SW 4529 2 1 3 0 [1,0,2,3,9,8,7])) (DG 3 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 2 0 0 [0,1,4,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 730 0 2 0 0 [7,1,9,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 3162 0 1 3 0 [4,5,3,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl150_ok : checkNarSlice certNarTbl 23896 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23286 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23103 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2579 0 1 3 0 [1,0,2,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8142 2 3 0 0 [4,6,7,5,8,3,1,2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23279 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23146 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4251 1 2 3 0 [0,2,3,4,1,8,9])) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 4248 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 8102 0 1 2 0 [7,0,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3177 2 0 3 0 [3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 23898 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23284 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23115 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10689 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6261 0 1 3 0 [1,0,2,3,4,5,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5704 3 2 0 0 [5,8,9,4,6,3,2,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 4938 1 2 3 0 [0,3,4,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23285 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23126 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1337 1 3 0 0 [0,0,3,5,2,8])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10689 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl152_ok : checkNarSlice certNarTbl 23900 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23286 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23127 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1129 3 0 0 0 [7,9,8,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8142 2 3 0 0 [4,6,7,5,8,3,1,2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23287 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23128 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,5])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1129 3 0 0 0 [6,9,7,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5704 2 1 0 0 [9,6,5,8,3,7,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl153_ok : checkNarSlice certNarTbl 23902 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23289 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23144 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7997 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8099 0 1 3 0 [5,1,0,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 8102 0 1 2 0 [7,0,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8098 0 2 3 0 [2,0,1,3,5,4,7,9,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23290 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23146 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4251 1 2 3 0 [0,2,3,4,1,8,9])) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 4248 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 8102 0 1 2 0 [7,0,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3177 2 0 3 0 [3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 23904 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12458 0 1 3 2 [0,2,1,3,5,4,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23206 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,6,7,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1129 2 0 0 0 [9,7,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23293 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23207 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 3 2 0 0 [2,7,9,1])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1129 3 0 0 0 [6,9,7,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl155_ok : checkNarSlice certNarTbl 23906 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23294 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23214 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 3277 2 3 1 0 [1,5,6,0,3,2])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 8099 0 1 3 0 [5,1,0,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8101 0 2 3 0 [2,0,1,3,5,4,7,9,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23295 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23216 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4529 2 1 3 0 [1,0,2,4,9,8,7])) (DG 4 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 4248 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2456 0 3 2 0 [2,4,7,8,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 23908 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23296 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23218 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 10887 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 8098 0 1 3 0 [4,1,0,5,2,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23297 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23220 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 3 1)) (BP 3 (DN (SW 4529 2 1 3 0 [1,0,2,3,9,8,7])) (DG 3 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 3177 1 0 3 0 [5,2,3,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl157_ok : checkNarSlice certNarTbl 23910 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23350 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23103 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2579 0 1 3 0 [1,0,2,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8142 2 3 0 0 [4,6,7,5,8,3,1,2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23351 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23128 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,5])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2579 0 1 3 0 [1,0,2,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5704 2 1 0 0 [9,6,5,8,3,7,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl158_ok : checkNarSlice certNarTbl 23912 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23348 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23115 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10689 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5704 2 3 0 0 [4,6,7,5,8,3,1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 4938 1 3 2 0 [0,3,5,2,8,9,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23101 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1127 0 3 0 0 [6,1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 23914 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23124 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2483 1 0 3 0 [6,4,3,0,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2483 2 3 0 0 [4,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23125 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2483 1 0 3 0 [5,4,3,0,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2483 2 3 0 0 [4,5,6,9,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 23916 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23349 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23102 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 4251 1 2 3 0 [0,3,4,5,1,8,9])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10689 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23352 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23146 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4251 1 2 3 0 [0,2,3,4,1,8,9])) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 4248 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 8102 0 1 2 0 [7,0,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3177 2 0 3 0 [3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 23918 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23353 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23144 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7997 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8099 0 1 3 0 [5,1,0,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 8102 0 1 2 0 [7,0,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8098 0 2 3 0 [2,0,1,3,5,4,7,9,8])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23197 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 23920 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23198 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 1127 0 2 0 0 [8,2,1,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12480 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23206 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 3 2 0 0 [2,8,9,1])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 356 0 2 0 0 [8,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2579 0 1 3 0 [1,0,2,4,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [3,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 23922 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23354 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23207 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 3 2 0 0 [2,7,9,1])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 2579 0 1 3 0 [1,0,2,4,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23355 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23214 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 4667 1 3 2 0 [0,2,4,3,7,1,6,5])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 8099 0 1 3 0 [5,1,0,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8101 0 2 3 0 [2,0,1,3,5,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 23924 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23356 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23113 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 4634 3 1 2 0 [7,8,9,2,6,5,4])) (DG 3 1)) (DG 3 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 8098 0 1 3 0 [4,1,0,5,2,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23357 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23216 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4636 1 3 2 0 [2,4,3,8,7,9,5])) (DG 4 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 4248 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2456 0 3 2 0 [2,4,7,8,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 23926 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23358 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23220 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 3 1)) (BP 3 (DN (SW 4254 1 3 2 0 [0,2,3,8,7,9,1])) (DG 3 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 356 0 2 0 0 [7,1,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 3177 1 0 3 0 [5,2,3,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl166_ok : checkNarSlice certNarTbl 23928 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23359 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23114 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4331 1 0 2 0 [8,3,4,2,1,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4317 1 0 2 0 [8,5,3,4,1,9,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 6217 0 3 1 0 [6,1,2,0,7,8,3,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 769 0 3 0 0 [6,2,7,9])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4327 3 0 2 0 [5,8,3,2,0,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 3 0 0 [3,2,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 7059 2 3 1 0 [1,6,7,2,8,0,4,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 23929 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23123 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1127 0 3 0 0 [6,1,2,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23124 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2483 1 0 3 0 [6,4,3,0,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2483 2 3 0 0 [4,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23125 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2483 1 0 3 0 [5,4,3,0,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2483 2 3 0 0 [4,5,6,9,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 23930 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23363 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23143 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4331 3 0 1 0 [6,7,8,1,0,2,3])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2482 3 0 1 0 [6,5,0,4,3])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5667 1 0 2 0 [8,4,2,3,7,0,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 769 0 1 0 0 [7,0,8,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4179 0 2 3 0 [2,0,3,5,6,4,7])) (DR 4)) (DG 7 1)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4317 3 0 2 0 [4,8,7,9,1,3,5])) (DR 4)) (DG 7 1)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0)) (SB (SW 10677 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 23933 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23197 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23198 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 1127 0 2 0 0 [8,2,1,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23199 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2190 3 0 2 0 [4,8,7,1])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 2483 1 2 0 0 [8,4,3,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 23934 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23202 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 2483 1 0 2 0 [8,4,2,0,1])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2483 3 2 0 0 [4,8,9,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 23204 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 2483 1 0 2 0 [8,4,2,0,1])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,6,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 23937 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23577 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 4314 1 2 0 0 [9,3,6,7,8,0,1]))) (DG 1 0)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10673 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0)) (DG 3 0)))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23576 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 4314 1 2 0 0 [9,3,6,7,8,0,1]))) (DG 1 0)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10673 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0)) (DG 3 0)))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 23939 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23572 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 356 1 2 0 0 [9,3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 10659 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23572 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 356 1 2 0 0 [9,3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 10659 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23578 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl173_ok : checkNarSlice certNarTbl 23941 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23579 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))))))) (DF 2) (SB (SW 1127 1 2 0 0 [8,5,4,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23580 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1127 0 2 0 0 [7,2,1,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23583 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11027 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])))))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 23944 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23582 1 0 2 3 [3,4,5,0,1,2,6,7,8,9]))) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11028 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])))))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23586 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (DL 8))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23587 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (DL 8))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl175_ok : checkNarSlice certNarTbl 23947 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23588 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))))))) (DF 2) (SB (SW 356 1 2 0 0 [8,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23593 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4509 1 0 2 0 [8,5,3,4,0,1,7]))) (DG 1 0)))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 4509 0 1 3 0 [6,1,0,2,3,5,9]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 23950 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23595 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 6032 1 0 3 0 [5,4,3,2,6,8,7,9]))) (DG 2 0)))))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4509 0 1 2 0 [7,2,0,1,3,4,6]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23597 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4513 0 1 2 0 [8,0,1,9,3,6,7]))) (DG 1 0)))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11030 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 23952 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 23599 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 6032 1 0 2 0 [8,3,2,1,9,5,4,6]))) (DG 1 0)))))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 6032 0 1 3 0 [4,1,0,3,6,7,8,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23578 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23579 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))))))) (DF 2) (SB (SW 1127 1 2 0 0 [8,5,4,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl178_ok : checkNarSlice certNarTbl 23954 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23580 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1127 0 2 0 0 [7,2,1,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23584 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11028 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])))))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23585 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 11027 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])))))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl179_ok : checkNarSlice certNarTbl 23957 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23586 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 0 0) (DL 8))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23587 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 0 0) (DL 8))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23588 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))))))) (DF 2) (SB (SW 356 1 2 0 0 [8,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 356 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl180_ok : checkNarSlice certNarTbl 23960 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23592 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4509 1 0 2 0 [8,5,3,4,0,1,7]))) (DG 1 0)))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 4509 0 1 3 0 [6,1,0,2,3,5,9]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23594 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 6032 1 0 3 0 [5,4,3,2,6,8,7,9]))) (DG 2 0)))))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4509 0 1 2 0 [7,2,0,1,3,4,6]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl181_ok : checkNarSlice certNarTbl 23963 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23596 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4513 0 1 2 0 [8,0,1,9,3,6,7]))) (DG 1 0)))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11030 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 23598 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 7) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 6032 1 0 2 0 [8,3,2,1,9,5,4,6]))) (DG 1 0)))))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 6032 0 1 3 0 [4,1,0,3,6,7,8,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl182_ok : checkNarSlice certNarTbl 23965 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23601 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8938 1 2 0 0 [8,5,4,3,9,7,6,0,2]))) (DG 1 0))))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 4566 0 1 3 0 [6,0,4,5,7,8,9]))) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 6039 1 3 2 0 [0,3,5,4,2,8,1,6]))) (DL 2))) (DL 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl183_ok : checkNarSlice certNarTbl 23967 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23600 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11049 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4517 1 0 2 0 [8,3,4,7,9,5,6]))) (DG 1 0))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 8940 1 2 3 0 [0,3,4,1,5,6,2,8,7]))) (DL 2))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23602 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 8927 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DG 2 1)) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 6035 1 3 2 0 [0,3,5,4,2,8,1,6])) (DR 2)) (DL 2))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 23968 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23606 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11049 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0))))) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 8940 1 3 0 0 [6,3,4,7,9,8,5,0,1]))) (DG 2 0))))) (DL 5))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 6145 1 2 3 0 [0,3,1,6,5,7,2,9])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 4517 1 2 3 0 [0,3,4,1,2,9,8]))) (DL 2))) (DL 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl185_ok : checkNarSlice certNarTbl 23970 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23605 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8938 1 2 0 0 [8,5,4,3,9,7,6,0,2]))) (DG 1 0))))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 4566 0 1 3 0 [6,0,4,5,7,8,9]))) (DG 2 0))))) (DL 6))) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 6039 1 3 2 0 [0,3,5,4,2,8,1,6]))) (DL 2))) (DL 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23607 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 8927 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DG 2 1)) (DG 2 0))))) (BP 0 (DR 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 6035 1 3 2 0 [0,3,5,4,2,8,1,6])) (DR 2)) (DL 2))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl186_ok : checkNarSlice certNarTbl 23971 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23608 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 9057 1 2 0 0 [8,5,4,3,9,7,6,0,2]))) (DG 1 0)) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 4567 0 1 3 0 [6,0,4,5,7,8,9]))) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 6095 1 3 2 0 [0,3,5,4,2,8,1,6]))) (DL 2))) (DL 1)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10665 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl187_ok : checkNarSlice certNarTbl 23973 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23609 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 11178 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0)) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 9059 1 3 0 0 [6,3,4,7,9,8,5,0,1]))) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 4528 1 2 3 0 [0,3,4,1,2,9,8]))) (DL 2))) (DL 1)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10667 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23610 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DN (SW 9043 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 6090 1 3 2 0 [0,3,5,4,2,8,1,6])) (DR 2)) (DL 2))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 10192 3 0 2 0 [5,8,9,3,2,0,1,4,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl188_ok : checkNarSlice certNarTbl 23974 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23612 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 11178 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0)) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 9059 1 3 0 0 [6,3,4,7,9,8,5,0,1]))) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 4528 1 2 3 0 [0,3,4,1,2,9,8]))) (DL 2))) (DL 1)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10666 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl189_ok : checkNarSlice certNarTbl 23976 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23612 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 11178 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0)) (DG 0 1)))) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 9059 1 3 0 0 [6,3,4,7,9,8,5,0,1]))) (DG 2 0)) (DG 0 1)))) (DL 5))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5658 2 1 3 0 [1,5,6,7,0,3,4,2])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 4528 1 2 3 0 [0,3,4,1,2,9,8]))) (DL 2))) (DL 1)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10666 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl190_ok : checkNarSlice certNarTbl 23977 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23611 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 9057 1 2 0 0 [8,5,4,3,9,7,6,0,2]))) (DG 1 0)) (DG 0 1)))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 4567 0 1 3 0 [6,0,4,5,7,8,9]))) (DG 2 0)) (DG 0 1)))) (DL 6))) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 6095 1 3 2 0 [0,3,5,4,2,8,1,6]))) (DL 2))) (DL 1)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10665 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl191_ok : checkNarSlice certNarTbl 23978 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23613 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 3 (BP 3 (DN (SW 9043 1 3 0 0 [6,4,5,3,7,9,8,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (DR 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 6090 1 3 2 0 [0,3,5,4,2,8,1,6])) (DR 2)) (DL 2))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 10192 3 0 2 0 [5,8,9,3,2,0,1,4,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23615 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 773 1 2 0 0 [0,2,3,1])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 792 0 1 0 0 [1,0,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 730 0 1 0 0 [7,0,8,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 5647 0 2 3 0 [2,1,3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl192_ok : checkNarSlice certNarTbl 23979 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 2611 0 1 2 0 [0,1,2,3,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23625 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 773 1 2 0 0 [0,2,3,1])) (DG 4 1))) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 356 0 1 0 0 [5,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 356 0 1 0 0 [7,0,4])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 2456 0 3 2 0 [2,4,7,8,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 12028 0 1 2 3 [0,1,2,3,5,7,8])) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23625 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 773 1 2 0 0 [0,2,3,1])) (DG 4 1))) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 356 0 1 0 0 [5,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 356 0 1 0 0 [7,0,4])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 2456 0 3 2 0 [2,4,7,8,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl193_ok : checkNarSlice certNarTbl 23981 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23670 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11419 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11257 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11419 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11257 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11415 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11415 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl194_ok : checkNarSlice certNarTbl 23983 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23642 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11395 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11343 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11395 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11343 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11393 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11342 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11393 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 11342 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl195_ok : checkNarSlice certNarTbl 23984 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23643 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11392 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11260 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11390 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11259 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11399 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 11294 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DR 2)) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11395 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 2))
]
private theorem sl196_ok : checkNarSlice certNarTbl 23985 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23644 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11396 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11254 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11391 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11344 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11394 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 11253 3 2 1 0 [2,7,9,8,1,6,5,0,4,3])) (DR 2)) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11393 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2))
]
private theorem sl197_ok : checkNarSlice certNarTbl 23986 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23649 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11397 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11265 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11397 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11265 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DR 2)) (DL 2)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11392 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11392 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl198_ok : checkNarSlice certNarTbl 23987 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 3 (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23650 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11398 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11270 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11400 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11256 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DR 2)) (DL 2)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11396 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11390 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl199_ok : checkNarSlice certNarTbl 23988 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23651 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11405 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11258 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11402 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11255 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DR 2)) (DL 2)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11391 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11412 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl200_ok : checkNarSlice certNarTbl 23989 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23652 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 11401 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11257 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11401 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11257 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11415 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11415 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl201_ok : checkNarSlice certNarTbl 23990 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 23657 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11410 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11343 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11410 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11343 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11409 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11342 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DG 2 0))) (DG 1 0))) (DL 3))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11409 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 11342 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl202_ok : checkNarSlice certNarTbl 23991 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23658 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11414 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11260 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 6)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11411 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11259 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 3))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11412 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 11294 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DR 2)) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11410 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2))
]
private theorem sl203_ok : checkNarSlice certNarTbl 23992 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23659 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11416 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11254 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DR 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11413 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11344 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 3))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11415 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 11253 3 2 1 0 [2,7,9,8,1,6,5,0,4,3])) (DR 2)) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11409 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl204_ok : checkNarSlice certNarTbl 23993 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23662 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11417 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11265 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 3)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11417 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11265 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DR 2)) (DL 2)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11414 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11414 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl205_ok : checkNarSlice certNarTbl 23994 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 3 (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23663 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 10696 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11270 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 3)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11418 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11256 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DR 2)) (DL 2)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11416 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11411 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl206_ok : checkNarSlice certNarTbl 23995 sl206 = true := rfl

private def sl207 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11421 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11258 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11420 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11255 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DR 2)) (DL 2)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11413 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11412 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl207_ok : checkNarSlice certNarTbl 23996 sl207 = true := rfl

private def sl208 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23670 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 11419 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11257 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 2)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 11419 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11257 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11415 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11415 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23676 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 11406 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11405 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10696 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11397 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl208_ok : checkNarSlice certNarTbl 23997 sl208 = true := rfl

private def sl209 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23677 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 11407 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11262 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11419 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11402 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11418 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23679 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 10684 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11262 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11419 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11420 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11418 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl209_ok : checkNarSlice certNarTbl 23999 sl209 = true := rfl

private def sl210 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23681 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 10683 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11421 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10696 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11417 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23681 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 10683 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11421 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10696 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11417 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl210_ok : checkNarSlice certNarTbl 24001 sl210 = true := rfl

private def sl211 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23698 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10684 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10684 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23698 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10684 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10684 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10683 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl211_ok : checkNarSlice certNarTbl 24003 sl211 = true := rfl

private def sl212 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23698 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10684 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10684 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23731 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10684 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10684 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl212_ok : checkNarSlice certNarTbl 24005 sl212 = true := rfl

private def sl213 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23701 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23737 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 10684 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11372 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10693 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10690 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10691 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl213_ok : checkNarSlice certNarTbl 24007 sl213 = true := rfl

private def sl214 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23702 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23738 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10604 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10683 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11371 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1463 0 2 0 0 [3,7,2,1,4,6])) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10698 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10695 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl214_ok : checkNarSlice certNarTbl 24008 sl214 = true := rfl

private def sl215 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23727 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23715 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23715 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23712 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 10693 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11376 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10693 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11376 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 9) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10713 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10713 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl215_ok : checkNarSlice certNarTbl 24009 sl215 = true := rfl

private def sl216 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23728 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23717 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23716 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23713 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 10698 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11378 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10616 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 0)) (DL 3))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10690 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11373 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1467 0 2 0 0 [3,2,1,4,8,6])) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 0)) (DL 3)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10716 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl216_ok : checkNarSlice certNarTbl 24010 sl216 = true := rfl

private def sl217 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23729 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23718 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23719 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23714 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10604 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11375 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10691 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11374 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 8111 1 3 0 0 [6,3,4,7,8,5,0,2,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1463 0 1 0 0 [7,5,1,0,8,3])) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11200 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10723 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl217_ok : checkNarSlice certNarTbl 24011 sl217 = true := rfl

private def st_24012 : NState := [(NF [0,1,0] [[2],[2]] [] [] 7 6),(NF [0,2,0] [[2,0],[2]] [] [] 7 6),(NF [1,0,1] [[2],[2]] [] [] 7 6),(NF [1,3,1] [[2,0],[2]] [] [] 7 6),(NF [2,0,2] [[2],[2,0]] [] [] 3 6),(NF [2,1,2] [[2],[2,0]] [] [] 3 6),(NF [2,3,2] [[2,0],[2,0]] [] [] 3 6),(NF [3,0,3] [[2],[2,0]] [] [] 3 6),(NF [3,1,3] [[2],[2,0]] [] [] 3 6),(NF [3,2,3] [[2,0],[2,0]] [] [] 3 6)]
private def t39 : NarTree := (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23730 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 23725 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23725 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 23783 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10619 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DR 3)) (BP 3 (DG 8 0) (DR 3))) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10619 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DG 3 1)) (BP 3 (DG 7 0) (DG 3 1))) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 10695 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11377 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1478 2 1 0 0 [8,6,5,7,2,3])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))) (DF 3) (DF 3) (DF 3))
private theorem t39_ok : checkNarTree certNarTbl st_24012 4 t39 = true := rfl
private def t38 : NarTree := FR 2 t39 (DF 1) (SB (SW 10695 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11377 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DG 3 1)) (BP 3 (DG 9 0) (DG 3 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 3 (BP 3 (DN (SW 1478 3 0 0 0 [5,8,6,4,0,1])) (DR 3)) (BP 3 (DG 7 0) (DR 3))) (DG 0 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)
private theorem t38_ok : checkNarTree certNarTbl st_24012 0 t38 = true := checkNarTree_freeze_fast_of rfl t39_ok rfl
private theorem st_24012_ok : ∃ st tr, certNarTbl.get 24012 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_24012) (tr := t38) rfl (checkNarRoot_of rfl t38_ok)

private def sl218 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23734 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10684 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10684 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10683 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23741 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23737 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 10684 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11262 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10693 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10690 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10691 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl218_ok : checkNarSlice certNarTbl 24013 sl218 = true := rfl

private def sl219 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23742 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23738 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 10683 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11261 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10698 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10692 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10695 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl219_ok : checkNarSlice certNarTbl 24015 sl219 = true := rfl

private def sl220 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23788 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23773 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23773 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23765 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 10693 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11363 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10693 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11363 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10713 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10713 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl220_ok : checkNarSlice certNarTbl 24016 sl220 = true := rfl

private def sl221 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23789 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23775 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23774 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23766 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 10698 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11272 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 10690 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11360 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10714 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10716 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl221_ok : checkNarSlice certNarTbl 24017 sl221 = true := rfl

private def sl222 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23790 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23777 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23776 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23767 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 10692 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11362 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10691 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11361 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11200 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10723 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl222_ok : checkNarSlice certNarTbl 24018 sl222 = true := rfl

private def sl223 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23791 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 23785 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23785 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 23783 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 3) (SB (SW 10695 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11268 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 10695 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11268 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DG 3 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10718 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10718 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl223_ok : checkNarSlice certNarTbl 24019 sl223 = true := rfl

private def st_24020 : NState := [(NF [0,1,0] [[2],[2,0]] [] [] 1 7),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[2]] [] [] 7 7),(NF [1,2,1] [[2,0],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[2,0],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t42 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23868 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23864 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23866 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23853 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23861 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23842 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23841 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23834 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (SB (SW 10714 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11367 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 11200 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11386 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t42_ok : checkNarTree certNarTbl st_24020 3 t42 = true := rfl
private def t41 : NarTree := FR 0 t42 (DF 0) (SB (SW 10713 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11366 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t41_ok : checkNarTree certNarTbl st_24020 2 t41 = true := checkNarTree_freeze_fast_of rfl t42_ok rfl
private def t40 : NarTree := FR 1 t41 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11202 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t40_ok : checkNarTree certNarTbl st_24020 0 t40 = true := checkNarTree_freeze_fast_of rfl t41_ok rfl
private theorem st_24020_ok : ∃ st tr, certNarTbl.get 24020 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_24020) (tr := t40) rfl (checkNarRoot_of rfl t40_ok)

private def st_24021 : NState := [(NF [0,1,0] [[2],[2,0]] [] [] 1 7),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[2]] [] [] 7 7),(NF [1,2,1] [[2,0],[2]] [] [] 7 7),(NF [2,1,2] [[2],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t45 : NarTree := (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23869 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23863 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23865 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 23845 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23862 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23844 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23843 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23835 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 10718 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11288 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 10723 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11369 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2))
private theorem t45_ok : checkNarTree certNarTbl st_24021 3 t45 = true := rfl
private def t44 : NarTree := FR 0 t45 (DF 0) (SB (SW 10716 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11285 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)
private theorem t44_ok : checkNarTree certNarTbl st_24021 2 t44 = true := checkNarTree_freeze_fast_of rfl t45_ok rfl
private def t43 : NarTree := FR 1 t44 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11204 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t43_ok : checkNarTree certNarTbl st_24021 0 t43 = true := checkNarTree_freeze_fast_of rfl t44_ok rfl
private theorem st_24021_ok : ∃ st tr, certNarTbl.get 24021 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_24021) (tr := t43) rfl (checkNarRoot_of rfl t43_ok)

private def st_24022 : NState := [(NF [0,1,0] [[2],[2,0]] [] [] 3 6),(NF [0,2,0] [[2,0],[2,0]] [] [] 3 6),(NF [0,3,0] [[2,0],[2,0]] [] [] 3 6),(NF [1,0,1] [[2,0],[2]] [] [] 7 6),(NF [1,2,1] [[2,0],[2]] [] [] 7 6),(NF [1,3,1] [[2,0],[2]] [] [] 7 6),(NF [2,0,2] [[2,0],[2,0]] [] [] 3 6),(NF [2,3,2] [[2,0],[2,0]] [] [] 3 6),(NF [3,1,3] [[2],[2,0]] [] [] 3 6),(NF [3,2,3] [[2,0],[2,0]] [] [] 3 6)]
private def t48 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23872 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23815 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23871 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23806 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23812 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)) (BP 3 (DN (SW 23799 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23798 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23834 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10616 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11380 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 11200 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11408 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 9) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t48_ok : checkNarTree certNarTbl st_24022 3 t48 = true := rfl
private def t47 : NarTree := FR 0 t48 (DF 0) (SB (SW 10713 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11379 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DR 2)) (BP 3 (DN (SW 10676 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DR 2))) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1467 1 2 0 0 [7,2,3,8,1,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t47_ok : checkNarTree certNarTbl st_24022 2 t47 = true := checkNarTree_freeze_fast_of rfl t48_ok rfl
private def t46 : NarTree := FR 1 t47 (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 11202 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t46_ok : checkNarTree certNarTbl st_24022 0 t46 = true := checkNarTree_freeze_fast_of rfl t47_ok rfl
private theorem st_24022_ok : ∃ st tr, certNarTbl.get 24022 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_24022) (tr := t46) rfl (checkNarRoot_of rfl t46_ok)

private def st_24023 : NState := [(NF [0,1,0] [[2],[2,0]] [] [] 3 6),(NF [0,2,0] [[2,0],[2,0]] [] [] 3 6),(NF [0,3,0] [[2,0],[2,0]] [] [] 3 6),(NF [1,0,1] [[2,0],[2]] [] [] 7 6),(NF [1,2,1] [[2,0],[2]] [] [] 7 6),(NF [2,1,2] [[2],[2,0]] [] [] 3 6),(NF [2,3,2] [[2,0],[2,0]] [] [] 3 6),(NF [3,0,3] [[2,0],[2,0]] [] [] 3 6),(NF [3,1,3] [[2],[2,0]] [] [] 3 6),(NF [3,2,3] [[2,0],[2,0]] [] [] 3 6)]
private def t51 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23873 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23814 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23813 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 23801 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23811 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23800 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23797 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23795 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10619 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11382 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10666 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
private theorem t51_ok : checkNarTree certNarTbl st_24023 9 t51 = true := rfl
private def t50 : NarTree := FR 3 t51 (DF 2) (SB (SW 10723 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11383 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1470 0 2 0 0 [3,7,2,1,8,5])) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)
private theorem t50_ok : checkNarTree certNarTbl st_24023 1 t50 = true := checkNarTree_freeze_fast_of rfl t51_ok rfl
private def t49 : NarTree := FR 0 t50 (DF 0) (SB (SW 10716 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 3 (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11381 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DR 2)) (BP 3 (DG 7 0) (DR 2))) (DR 1)) (BP 2 (BS 3 (BP 3 (DN (SW 8105 1 2 3 0 [0,3,4,1,6,2,8,9,7])) (DR 2)) (BP 3 (DG 7 0) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1478 3 1 0 0 [1,6,7,0,3,2])) (DR 1)) (BP 3 (DG 6 0) (DR 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)
private theorem t49_ok : checkNarTree certNarTbl st_24023 0 t49 = true := checkNarTree_freeze_fast_of rfl t50_ok rfl
private theorem st_24023_ok : ∃ st tr, certNarTbl.get 24023 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_24023) (tr := t49) rfl (checkNarRoot_of rfl t49_ok)

private def st_24024 : NState := [(NF [0,1,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[2,0]] [] [] 1 7),(NF [1,2,1] [[2,0],[2,0]] [] [] 1 7),(NF [1,3,1] [[2,0],[2,0]] [] [] 1 7),(NF [2,0,2] [[2,0],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2,0],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t56 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23984 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23968 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23968 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1)) (BP 3 (DN (SW 23966 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23967 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23964 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23965 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1)) (BP 3 (DN (SW 23959 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23967 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1)) (BP 3 (DN (SW 23965 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23964 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1)) (BP 3 (DN (SW 23959 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23963 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23958 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23958 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23955 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0)))))
private theorem t56_ok : checkNarTree certNarTbl st_24024 15 t56 = true := rfl
private def t55 : NarTree := FR 3 t56 (DF 2) (SB (SW 11204 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11395 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DG 1 1)) (DL 9)) (DG 0 1)) (DL 8)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)
private theorem t55_ok : checkNarTree certNarTbl st_24024 7 t55 = true := checkNarTree_freeze_fast_of rfl t56_ok rfl
private def t54 : NarTree := FR 2 t55 (DF 1) (SB (SW 11204 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11395 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DG 2 1)) (DL 7)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))) (DG 1 0)) (DL 6))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)
private theorem t54_ok : checkNarTree certNarTbl st_24024 3 t54 = true := checkNarTree_freeze_fast_of rfl t55_ok rfl
private def t53 : NarTree := FR 1 t54 (DF 0) (SB (SW 11202 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11393 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 4)) (DG 0 0)) (DL 3))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t53_ok : checkNarTree certNarTbl st_24024 1 t53 = true := checkNarTree_freeze_fast_of rfl t54_ok rfl
private def t52 : NarTree := FR 0 t53 (DF 0) (SB (SW 11202 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11393 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)
private theorem t52_ok : checkNarTree certNarTbl st_24024 0 t52 = true := checkNarTree_freeze_fast_of rfl t53_ok rfl
private theorem st_24024_ok : ∃ st tr, certNarTbl.get 24024 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_24024) (tr := t52) rfl (checkNarRoot_of rfl t52_ok)

private def st_24025 : NState := [(NF [0,1,0] [[2,0],[2,0]] [] [] 3 6),(NF [0,2,0] [[2,0],[2,0]] [] [] 3 6),(NF [0,3,0] [[2,0],[2,0]] [] [] 3 6),(NF [1,0,1] [[2,0],[2,0]] [] [] 3 6),(NF [1,2,1] [[2,0],[2,0]] [] [] 3 6),(NF [1,3,1] [[2,0],[2,0]] [] [] 3 6),(NF [2,0,2] [[2,0],[2,0]] [] [] 3 6),(NF [2,3,2] [[2,0],[2,0]] [] [] 3 6),(NF [3,1,3] [[2,0],[2,0]] [] [] 3 6),(NF [3,2,3] [[2,0],[2,0]] [] [] 3 6)]
private def t61 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23991 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23970 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23970 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1)) (BP 3 (DN (SW 23954 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23971 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23952 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23953 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1)) (BP 3 (DN (SW 23946 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23971 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1)) (BP 3 (DN (SW 23953 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23952 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1)) (BP 3 (DN (SW 23946 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23951 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23947 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23947 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 23943 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0)))))
private theorem t61_ok : checkNarTree certNarTbl st_24025 15 t61 = true := rfl
private def t60 : NarTree := FR 3 t61 (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10666 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11410 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)
private theorem t60_ok : checkNarTree certNarTbl st_24025 7 t60 = true := checkNarTree_freeze_fast_of rfl t61_ok rfl
private def t59 : NarTree := FR 2 t60 (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10666 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11410 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 9) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)
private theorem t59_ok : checkNarTree certNarTbl st_24025 3 t59 = true := checkNarTree_freeze_fast_of rfl t60_ok rfl
private def t58 : NarTree := FR 1 t59 (DF 0) (SB (SW 11202 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11409 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 6145 2 0 3 0 [4,6,3,1,0,2,5,9])) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (TR (D (BS 0 (BP 0 (BS 3 (BP 3 (DN (SW 1470 0 3 0 0 [5,3,0,2,4,8])) (DG 2 1)) (BP 3 (DG 7 0) (DG 2 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)
private theorem t58_ok : checkNarTree certNarTbl st_24025 1 t58 = true := checkNarTree_freeze_fast_of rfl t59_ok rfl
private def t57 : NarTree := FR 0 t58 (DF 0) (SB (SW 11202 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11409 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DR 2)) (BP 3 (DN (SW 6145 3 1 2 0 [2,8,0,5,3,4,1,7])) (DR 2))) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0)))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1470 1 2 0 0 [7,0,2,3,1,6])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)
private theorem t57_ok : checkNarTree certNarTbl st_24025 0 t57 = true := checkNarTree_freeze_fast_of rfl t58_ok rfl
private theorem st_24025_ok : ∃ st tr, certNarTbl.get 24025 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_24025) (tr := t57) rfl (checkNarRoot_of rfl t57_ok)

theorem nar_part56_ok : ∀ i, 23592 ≤ i → i < 24026 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 23814
  · 
    by_cases h1 : i < 23682
    · 
      by_cases h2 : i < 23652
      · 
        by_cases h3 : i < 23628
        · 
          by_cases h4 : i < 23608
          · 
            by_cases h5 : i < 23600
            · 
              by_cases h6 : i < 23595
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 23595; omega)
              · 
                by_cases h7 : i < 23598
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 23598; omega)
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 23600; omega)
            · 
              by_cases h8 : i < 23604
              · 
                by_cases h9 : i < 23602
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 23602; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 23604; omega)
              · 
                by_cases h10 : i < 23606
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 23606; omega)
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 23608; omega)
          · 
            by_cases h11 : i < 23617
            · 
              by_cases h12 : i < 23612
              · 
                by_cases h13 : i < 23610
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 23610; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 23612; omega)
              · 
                by_cases h14 : i < 23614
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 23614; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 23617; omega)
            · 
              by_cases h15 : i < 23623
              · 
                by_cases h16 : i < 23620
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 23620; omega)
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 23623; omega)
              · 
                by_cases h17 : i < 23626
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 23626; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 23628; omega)
        · 
          by_cases h18 : i < 23642
          · 
            by_cases h19 : i < 23635
            · 
              by_cases h20 : i < 23630
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 23630; omega)
              · 
                by_cases h21 : i < 23632
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 23632; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 23635; omega)
            · 
              by_cases h22 : i < 23639
              · 
                by_cases h23 : i < 23637
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 23637; omega)
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 23639; omega)
              · 
                by_cases h24 : i < 23641
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 23641; omega)
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 23642; omega)
          · 
            by_cases h25 : i < 23647
            · 
              by_cases h26 : i < 23644
              · 
                by_cases h27 : i < 23643
                · exact (by omega : 23642 = i) ▸ st_23642_ok
                · exact (by omega : 23643 = i) ▸ st_23643_ok
              · 
                by_cases h28 : i < 23645
                · exact (by omega : 23644 = i) ▸ st_23644_ok
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 23647; omega)
            · 
              by_cases h29 : i < 23650
              · 
                by_cases h30 : i < 23649
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 23649; omega)
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 23650; omega)
              · 
                by_cases h31 : i < 23651
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 23651; omega)
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 23652; omega)
      · 
        by_cases h32 : i < 23667
        · 
          by_cases h33 : i < 23659
          · 
            by_cases h34 : i < 23655
            · 
              by_cases h35 : i < 23653
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 23653; omega)
              · 
                by_cases h36 : i < 23654
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 23654; omega)
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 23655; omega)
            · 
              by_cases h37 : i < 23657
              · 
                by_cases h38 : i < 23656
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 23656; omega)
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 23657; omega)
              · 
                by_cases h39 : i < 23658
                · exact (by omega : 23657 = i) ▸ st_23657_ok
                · exact (by omega : 23658 = i) ▸ st_23658_ok
          · 
            by_cases h40 : i < 23663
            · 
              by_cases h41 : i < 23661
              · 
                by_cases h42 : i < 23660
                · exact (by omega : 23659 = i) ▸ st_23659_ok
                · exact (by omega : 23660 = i) ▸ st_23660_ok
              · 
                by_cases h43 : i < 23662
                · exact (by omega : 23661 = i) ▸ st_23661_ok
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 23663; omega)
            · 
              by_cases h44 : i < 23665
              · 
                by_cases h45 : i < 23664
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 23664; omega)
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 23665; omega)
              · 
                by_cases h46 : i < 23666
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 23666; omega)
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 23667; omega)
        · 
          by_cases h47 : i < 23674
          · 
            by_cases h48 : i < 23670
            · 
              by_cases h49 : i < 23668
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 23668; omega)
              · 
                by_cases h50 : i < 23669
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 23669; omega)
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 23670; omega)
            · 
              by_cases h51 : i < 23672
              · 
                by_cases h52 : i < 23671
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 23671; omega)
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 23672; omega)
              · 
                by_cases h53 : i < 23673
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 23673; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 23674; omega)
          · 
            by_cases h54 : i < 23678
            · 
              by_cases h55 : i < 23676
              · 
                by_cases h56 : i < 23675
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 23675; omega)
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 23676; omega)
              · 
                by_cases h57 : i < 23677
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 23677; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 23678; omega)
            · 
              by_cases h58 : i < 23680
              · 
                by_cases h59 : i < 23679
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 23679; omega)
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 23680; omega)
              · 
                by_cases h60 : i < 23681
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 23681; omega)
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 23682; omega)
    · 
      by_cases h61 : i < 23737
      · 
        by_cases h62 : i < 23704
        · 
          by_cases h63 : i < 23693
          · 
            by_cases h64 : i < 23687
            · 
              by_cases h65 : i < 23684
              · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 23684; omega)
              · 
                by_cases h66 : i < 23686
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 23686; omega)
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 23687; omega)
            · 
              by_cases h67 : i < 23691
              · 
                by_cases h68 : i < 23689
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 23689; omega)
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 23691; omega)
              · 
                by_cases h69 : i < 23692
                · exact (by omega : 23691 = i) ▸ st_23691_ok
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 23693; omega)
          · 
            by_cases h70 : i < 23697
            · 
              by_cases h71 : i < 23695
              · 
                by_cases h72 : i < 23694
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 23694; omega)
                · exact (by omega : 23694 = i) ▸ st_23694_ok
              · 
                by_cases h73 : i < 23696
                · exact (by omega : 23695 = i) ▸ st_23695_ok
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 23697; omega)
            · 
              by_cases h74 : i < 23701
              · 
                by_cases h75 : i < 23699
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 23699; omega)
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 23701; omega)
              · 
                by_cases h76 : i < 23702
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 23702; omega)
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 23704; omega)
        · 
          by_cases h77 : i < 23724
          · 
            by_cases h78 : i < 23711
            · 
              by_cases h79 : i < 23706
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 23706; omega)
              · 
                by_cases h80 : i < 23708
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 23708; omega)
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 23711; omega)
            · 
              by_cases h81 : i < 23718
              · 
                by_cases h82 : i < 23715
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 23715; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 23718; omega)
              · 
                by_cases h83 : i < 23721
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 23721; omega)
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 23724; omega)
          · 
            by_cases h84 : i < 23730
            · 
              by_cases h85 : i < 23728
              · 
                by_cases h86 : i < 23727
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 23727; omega)
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 23728; omega)
              · 
                by_cases h87 : i < 23729
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 23729; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 23730; omega)
            · 
              by_cases h88 : i < 23733
              · 
                by_cases h89 : i < 23731
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 23731; omega)
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 23733; omega)
              · 
                by_cases h90 : i < 23735
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 23735; omega)
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 23737; omega)
      · 
        by_cases h91 : i < 23773
        · 
          by_cases h92 : i < 23754
          · 
            by_cases h93 : i < 23744
            · 
              by_cases h94 : i < 23740
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 23740; omega)
              · 
                by_cases h95 : i < 23742
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 23742; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 23744; omega)
            · 
              by_cases h96 : i < 23748
              · 
                by_cases h97 : i < 23746
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 23746; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 23748; omega)
              · 
                by_cases h98 : i < 23751
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 23751; omega)
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 23754; omega)
          · 
            by_cases h99 : i < 23763
            · 
              by_cases h100 : i < 23760
              · 
                by_cases h101 : i < 23757
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 23757; omega)
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 23760; omega)
              · 
                by_cases h102 : i < 23762
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 23762; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 23763; omega)
            · 
              by_cases h103 : i < 23767
              · 
                by_cases h104 : i < 23764
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 23764; omega)
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 23767; omega)
              · 
                by_cases h105 : i < 23770
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 23770; omega)
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 23773; omega)
        · 
          by_cases h106 : i < 23791
          · 
            by_cases h107 : i < 23784
            · 
              by_cases h108 : i < 23778
              · 
                by_cases h109 : i < 23775
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 23775; omega)
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 23778; omega)
              · 
                by_cases h110 : i < 23781
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 23781; omega)
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 23784; omega)
            · 
              by_cases h111 : i < 23789
              · 
                by_cases h112 : i < 23787
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 23787; omega)
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 23789; omega)
              · 
                by_cases h113 : i < 23790
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 23790; omega)
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 23791; omega)
          · 
            by_cases h114 : i < 23802
            · 
              by_cases h115 : i < 23796
              · 
                by_cases h116 : i < 23793
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 23793; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 23796; omega)
              · 
                by_cases h117 : i < 23799
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 23799; omega)
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 23802; omega)
            · 
              by_cases h118 : i < 23809
              · 
                by_cases h119 : i < 23806
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 23806; omega)
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 23809; omega)
              · 
                by_cases h120 : i < 23812
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 23812; omega)
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 23814; omega)
  · 
    by_cases h121 : i < 23934
    · 
      by_cases h122 : i < 23880
      · 
        by_cases h123 : i < 23859
        · 
          by_cases h124 : i < 23834
          · 
            by_cases h125 : i < 23822
            · 
              by_cases h126 : i < 23816
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 23816; omega)
              · 
                by_cases h127 : i < 23819
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 23819; omega)
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 23822; omega)
            · 
              by_cases h128 : i < 23828
              · 
                by_cases h129 : i < 23825
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 23825; omega)
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 23828; omega)
              · 
                by_cases h130 : i < 23831
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 23831; omega)
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 23834; omega)
          · 
            by_cases h131 : i < 23847
            · 
              by_cases h132 : i < 23841
              · 
                by_cases h133 : i < 23838
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 23838; omega)
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 23841; omega)
              · 
                by_cases h134 : i < 23844
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 23844; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 23847; omega)
            · 
              by_cases h135 : i < 23853
              · 
                by_cases h136 : i < 23850
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 23850; omega)
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 23853; omega)
              · 
                by_cases h137 : i < 23856
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 23856; omega)
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 23859; omega)
        · 
          by_cases h138 : i < 23870
          · 
            by_cases h139 : i < 23865
            · 
              by_cases h140 : i < 23861
              · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 23861; omega)
              · 
                by_cases h141 : i < 23863
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 23863; omega)
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 23865; omega)
            · 
              by_cases h142 : i < 23868
              · 
                by_cases h143 : i < 23867
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 23867; omega)
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 23868; omega)
              · 
                by_cases h144 : i < 23869
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 23869; omega)
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 23870; omega)
          · 
            by_cases h145 : i < 23874
            · 
              by_cases h146 : i < 23872
              · 
                by_cases h147 : i < 23871
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 23871; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 23872; omega)
              · 
                by_cases h148 : i < 23873
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 23873; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 23874; omega)
            · 
              by_cases h149 : i < 23876
              · 
                by_cases h150 : i < 23875
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 23875; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 23876; omega)
              · 
                by_cases h151 : i < 23878
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 23878; omega)
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 23880; omega)
      · 
        by_cases h152 : i < 23906
        · 
          by_cases h153 : i < 23890
          · 
            by_cases h154 : i < 23884
            · 
              by_cases h155 : i < 23881
              · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 23881; omega)
              · 
                by_cases h156 : i < 23882
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 23882; omega)
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 23884; omega)
            · 
              by_cases h157 : i < 23887
              · 
                by_cases h158 : i < 23886
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 23886; omega)
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 23887; omega)
              · 
                by_cases h159 : i < 23888
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 23888; omega)
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 23890; omega)
          · 
            by_cases h160 : i < 23898
            · 
              by_cases h161 : i < 23894
              · 
                by_cases h162 : i < 23892
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 23892; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 23894; omega)
              · 
                by_cases h163 : i < 23896
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 23896; omega)
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 23898; omega)
            · 
              by_cases h164 : i < 23902
              · 
                by_cases h165 : i < 23900
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 23900; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 23902; omega)
              · 
                by_cases h166 : i < 23904
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 23904; omega)
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 23906; omega)
        · 
          by_cases h167 : i < 23920
          · 
            by_cases h168 : i < 23912
            · 
              by_cases h169 : i < 23908
              · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 23908; omega)
              · 
                by_cases h170 : i < 23910
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 23910; omega)
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 23912; omega)
            · 
              by_cases h171 : i < 23916
              · 
                by_cases h172 : i < 23914
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 23914; omega)
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 23916; omega)
              · 
                by_cases h173 : i < 23918
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 23918; omega)
                · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 23920; omega)
          · 
            by_cases h174 : i < 23928
            · 
              by_cases h175 : i < 23924
              · 
                by_cases h176 : i < 23922
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 23922; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 23924; omega)
              · 
                by_cases h177 : i < 23926
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 23926; omega)
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 23928; omega)
            · 
              by_cases h178 : i < 23930
              · 
                by_cases h179 : i < 23929
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 23929; omega)
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 23930; omega)
              · 
                by_cases h180 : i < 23933
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 23933; omega)
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 23934; omega)
    · 
      by_cases h181 : i < 23989
      · 
        by_cases h182 : i < 23970
        · 
          by_cases h183 : i < 23952
          · 
            by_cases h184 : i < 23941
            · 
              by_cases h185 : i < 23937
              · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 23937; omega)
              · 
                by_cases h186 : i < 23939
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 23939; omega)
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 23941; omega)
            · 
              by_cases h187 : i < 23947
              · 
                by_cases h188 : i < 23944
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 23944; omega)
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 23947; omega)
              · 
                by_cases h189 : i < 23950
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 23950; omega)
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 23952; omega)
          · 
            by_cases h190 : i < 23963
            · 
              by_cases h191 : i < 23957
              · 
                by_cases h192 : i < 23954
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 23954; omega)
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 23957; omega)
              · 
                by_cases h193 : i < 23960
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 23960; omega)
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 23963; omega)
            · 
              by_cases h194 : i < 23967
              · 
                by_cases h195 : i < 23965
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 23965; omega)
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 23967; omega)
              · 
                by_cases h196 : i < 23968
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 23968; omega)
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 23970; omega)
        · 
          by_cases h197 : i < 23979
          · 
            by_cases h198 : i < 23974
            · 
              by_cases h199 : i < 23971
              · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 23971; omega)
              · 
                by_cases h200 : i < 23973
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 23973; omega)
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 23974; omega)
            · 
              by_cases h201 : i < 23977
              · 
                by_cases h202 : i < 23976
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 23976; omega)
                · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 23977; omega)
              · 
                by_cases h203 : i < 23978
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 23978; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 23979; omega)
          · 
            by_cases h204 : i < 23985
            · 
              by_cases h205 : i < 23983
              · 
                by_cases h206 : i < 23981
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 23981; omega)
                · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 23983; omega)
              · 
                by_cases h207 : i < 23984
                · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 23984; omega)
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 23985; omega)
            · 
              by_cases h208 : i < 23987
              · 
                by_cases h209 : i < 23986
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 23986; omega)
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 23987; omega)
              · 
                by_cases h210 : i < 23988
                · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 23988; omega)
                · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 23989; omega)
      · 
        by_cases h211 : i < 24009
        · 
          by_cases h212 : i < 23996
          · 
            by_cases h213 : i < 23992
            · 
              by_cases h214 : i < 23990
              · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 23990; omega)
              · 
                by_cases h215 : i < 23991
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 23991; omega)
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 23992; omega)
            · 
              by_cases h216 : i < 23994
              · 
                by_cases h217 : i < 23993
                · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 23993; omega)
                · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 23994; omega)
              · 
                by_cases h218 : i < 23995
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 23995; omega)
                · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 23996; omega)
          · 
            by_cases h219 : i < 24003
            · 
              by_cases h220 : i < 23999
              · 
                by_cases h221 : i < 23997
                · exact nar_step_of_checkSlice sl207_ok i (by omega) (by change i < 23997; omega)
                · exact nar_step_of_checkSlice sl208_ok i (by omega) (by change i < 23999; omega)
              · 
                by_cases h222 : i < 24001
                · exact nar_step_of_checkSlice sl209_ok i (by omega) (by change i < 24001; omega)
                · exact nar_step_of_checkSlice sl210_ok i (by omega) (by change i < 24003; omega)
            · 
              by_cases h223 : i < 24007
              · 
                by_cases h224 : i < 24005
                · exact nar_step_of_checkSlice sl211_ok i (by omega) (by change i < 24005; omega)
                · exact nar_step_of_checkSlice sl212_ok i (by omega) (by change i < 24007; omega)
              · 
                by_cases h225 : i < 24008
                · exact nar_step_of_checkSlice sl213_ok i (by omega) (by change i < 24008; omega)
                · exact nar_step_of_checkSlice sl214_ok i (by omega) (by change i < 24009; omega)
        · 
          by_cases h226 : i < 24018
          · 
            by_cases h227 : i < 24013
            · 
              by_cases h228 : i < 24011
              · 
                by_cases h229 : i < 24010
                · exact nar_step_of_checkSlice sl215_ok i (by omega) (by change i < 24010; omega)
                · exact nar_step_of_checkSlice sl216_ok i (by omega) (by change i < 24011; omega)
              · 
                by_cases h230 : i < 24012
                · exact nar_step_of_checkSlice sl217_ok i (by omega) (by change i < 24012; omega)
                · exact (by omega : 24012 = i) ▸ st_24012_ok
            · 
              by_cases h231 : i < 24016
              · 
                by_cases h232 : i < 24015
                · exact nar_step_of_checkSlice sl218_ok i (by omega) (by change i < 24015; omega)
                · exact nar_step_of_checkSlice sl219_ok i (by omega) (by change i < 24016; omega)
              · 
                by_cases h233 : i < 24017
                · exact nar_step_of_checkSlice sl220_ok i (by omega) (by change i < 24017; omega)
                · exact nar_step_of_checkSlice sl221_ok i (by omega) (by change i < 24018; omega)
          · 
            by_cases h234 : i < 24022
            · 
              by_cases h235 : i < 24020
              · 
                by_cases h236 : i < 24019
                · exact nar_step_of_checkSlice sl222_ok i (by omega) (by change i < 24019; omega)
                · exact nar_step_of_checkSlice sl223_ok i (by omega) (by change i < 24020; omega)
              · 
                by_cases h237 : i < 24021
                · exact (by omega : 24020 = i) ▸ st_24020_ok
                · exact (by omega : 24021 = i) ▸ st_24021_ok
            · 
              by_cases h238 : i < 24024
              · 
                by_cases h239 : i < 24023
                · exact (by omega : 24022 = i) ▸ st_24022_ok
                · exact (by omega : 24023 = i) ▸ st_24023_ok
              · 
                by_cases h240 : i < 24025
                · exact (by omega : 24024 = i) ▸ st_24024_ok
                · exact (by omega : 24025 = i) ▸ st_24025_ok

end NarP56

end XYXAvoid
