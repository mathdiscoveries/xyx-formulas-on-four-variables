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
# Shared Narayana Library Verification Part 16 (states 8000..8499)
-/

@[expose] public section

namespace XYXAvoid

section NarP16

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7933 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 2 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7936 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 2 0 0 0 0 [0,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 2 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7937 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2)) (SB (SW 1086 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 8000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7960 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1585 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7955 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7957 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl1_ok : checkNarSlice certNarTbl 8003 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7959 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1085 1 2 0 0 [0,3,1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7713 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 336 0 2 0 0 [0,1,3]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,3])) (DF 3) (SB (SW 131 0 0 0 0 [7,0,1])) (DF 3) (DF 8) (DF 3) (DF 3) (SB (SW 91 0 0 0 0 [7,0,1]))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 237 2 0 0 0 [5,7,0]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 8006 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7714 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7715 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7716 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 8008 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7717 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [4,0,1]))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7719 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7720 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7721 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7722 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 8011 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7723 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7727 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1036 2 0 0 0 [6,8,0,3,1])) (DN (SW 2998 1 0 2 0 [4,5,0,1,3,7])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 463 0 1 0 0 [1,2,5])) (DN (SW 463 0 1 0 0 [1,2,5]))))))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2998 1 0 2 0 [4,5,0,1,3,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 463 0 1 0 0 [1,2,5])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 153 0 0 0 0 [0,1,3])) (DN (SW 51 1 0 0 0 [4,6]))))) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 8016 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1042 0 2 0 0 [0,1,6,7,8])) (DN (SW 703 0 2 0 0 [0,1,6,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 463 0 1 0 0 [1,2,4])) (DN (SW 463 0 1 0 0 [1,2,4]))))))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 131 0 0 0 0 [3,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 703 0 2 0 0 [0,1,6,7])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 463 0 1 0 0 [1,2,4])) (DG 5 1)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 91 0 0 0 0 [6,0,1])) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3356 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3382 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))))) (DL 0))) (DF 3) (SB (SW 1005 0 2 0 0 [3,0,2,4,7])) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 22 0 0 0 0 [3,0])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl6_ok : checkNarSlice certNarTbl 8020 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3356 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3382 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 1319 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 22 0 0 0 0 [3,0])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3356 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 22 0 0 0 0 [3,0])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3356 1 0 2 0 [3,5,1,2,7,6]))) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 22 0 0 0 0 [3,0])) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 7761 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 7761 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl7_ok : checkNarSlice certNarTbl 8023 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7757 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1367 0 1 0 0 [6,0,2,7,3,5])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7745 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,1,7,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7746 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [5,2,1,6,4]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7754 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 692 0 2 0 0 [0,3,2,4])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [3,7])) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 8028 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7755 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [3,7])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [5,4])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7756 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 335 0 1 0 0 [0,6,7])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 335 0 2 0 0 [0,3,4])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7758 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [2,7])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 335 0 2 0 0 [0,2,3])) (DR 3)) (DG 4 1))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 8032 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7760 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1367 0 2 0 0 [2,0,1,3,4,5])) (DR 3)) (DG 4 1))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 6) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7759 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [2,7])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,3])) (DR 3)) (DL 4))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7762 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1092 2 1 0 0 [6,8,7,3,5])) (DG 2 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 172 1 0 0 0 [3,6,5])) (DN (SW 170 1 0 0 0 [3,6,5]))))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl10_ok : checkNarSlice certNarTbl 8035 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7782 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7791 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3311 1 0 2 0 [4,3,5,1,7,8])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4591 0 1 2 0 [1,2,3,4,5,6,8])) (DG 8 0))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 7800 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 8038 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4285 2 0 1 0 [6,7,8,1,2,3,4])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 247 1 2 0 0 [0,2,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 7806 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1441 0 1 0 0 [0,3,2,4,5,6])) (DG 5 0)))) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7807 0 2 1 0 [0,1,3,2,6,8,7,4,5])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 55 2 0 0 0 [5,6]))))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 7821 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 55 2 0 0 0 [4,6]))))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl12_ok : checkNarSlice certNarTbl 8043 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7808 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7809 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7810 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 2 0 0 0 [5,1,6]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7811 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,6,3]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 2 0 0 0 [4,1,5]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl13_ok : checkNarSlice certNarTbl 8047 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7812 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1540 1 2 0 0 [2,0,4,1,6,5]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7813 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))) (DL 0))) (SB (SW 1084 0 1 0 0 [0,6,3,2,4])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,6,3]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1541 1 2 0 0 [2,0,1,5,6,4]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7813 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,6,3]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1541 1 2 0 0 [2,0,1,5,6,4]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl14_ok : checkNarSlice certNarTbl 8051 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7814 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1119 1 2 0 0 [2,0,1,6,5])) (DR 1)) (DL 1)))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7815 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1119 1 2 0 0 [2,0,1,6,4])) (DR 1)) (DL 1)))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1084 0 1 0 0 [0,6,3,2,4])) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7708 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 159 0 0 0 0 [0,7,3])) (DG 2 1)))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 159 2 0 0 0 [5,1,6]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl15_ok : checkNarSlice certNarTbl 8054 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7816 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 159 0 0 0 0 [0,7,3])) (DG 2 1)))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1400 1 2 0 0 [0,2,4,1,6,5]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7709 1 0 2 0 [4,5,0,2,1,3,6,8,7]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 159 0 0 0 0 [0,6,3])) (DG 2 1)))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 159 2 0 0 0 [4,1,5]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7817 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 159 0 0 0 0 [0,6,3])) (DG 2 1)))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1401 1 2 0 0 [0,2,1,5,6,4]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl16_ok : checkNarSlice certNarTbl 8057 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7817 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (SB (SW 1476 0 1 0 0 [0,6,3,2,7,4])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 159 0 0 0 0 [0,6,3])) (DG 2 1)))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1401 1 2 0 0 [0,2,1,5,6,4]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 7819 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1018 1 2 0 0 [0,2,1,6,5])) (DR 1)) (DL 1)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 7820 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1018 1 2 0 0 [0,2,1,6,4])) (DR 1)) (DL 1)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3))
]
private theorem sl17_ok : checkNarSlice certNarTbl 8060 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 7818 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1017 1 2 0 0 [0,2,1,6,4])) (DR 1)) (DL 1)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1476 0 1 0 0 [0,6,3,2,7,4])) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7822 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 0 0 0 0 [0,4,2]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 8063 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7823 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1929 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 0 0 0 0 [0,4,2]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7824 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 0 0 0 0 [0,4,2]))) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1469 0 1 0 0 [0,6,3,2,4,7])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,6,3]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 8065 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7824 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 0 0 0 0 [0,4,2]))) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,6,3]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7825 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1052 0 1 0 0 [0,3,2,4,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1046 2 0 0 0 [5,4,6,0,2]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1436 1 2 0 0 [2,0,3,4,5,1]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 8067 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7826 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1471 0 1 0 0 [0,7,3,2,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1470 0 2 0 0 [0,4,2,3,5,7])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 0 0 0 0 [0,4,2]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1573 1 2 0 0 [0,3,2,4,1,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7826 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 0 0 0 0 [0,4,2]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1573 1 2 0 0 [0,3,2,4,1,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 8069 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7827 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 159 1 0 0 0 [2,0,3])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1929 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7828 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 159 1 0 0 0 [2,0,3])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1469 0 1 0 0 [0,6,3,2,4,7])) (DF 3) (DF 3) (DF 3))
]
private theorem sl22_ok : checkNarSlice certNarTbl 8071 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7829 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1081 0 2 0 0 [0,4,2,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 778 2 1 0 0 [1,0,3,2])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1471 0 1 0 0 [0,7,3,2,5,6])) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7830 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1082 0 2 0 0 [0,4,2,3,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 778 2 1 0 0 [1,0,3,2])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1470 0 1 0 0 [0,6,3,2,7,5])) (DF 3) (DF 3) (DF 3))
]
private theorem sl23_ok : checkNarSlice certNarTbl 8073 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7829 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 778 2 1 0 0 [1,0,3,2])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7830 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 778 2 1 0 0 [1,0,3,2])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3))
]
private theorem sl24_ok : checkNarSlice certNarTbl 8075 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7831 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1046 0 1 0 0 [0,6,1,3,5]))) (DG 2 0))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 1046 2 0 0 0 [4,3,6,0,2]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1046 1 2 0 0 [1,0,2,4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7832 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1130 1 2 0 0 [0,3,2,4,1])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1082 0 1 0 0 [0,7,3,2,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1081 0 2 0 0 [0,4,2,3,5])) (DF 2) (DF 2) (DF 2))
]
private theorem sl25_ok : checkNarSlice certNarTbl 8077 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4153 0 1 2 0 [0,1,3,4,5,6,8])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [5,8,7,3])) (DG 4 1)) (DL 5))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 237 1 2 0 0 [0,2,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7859 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7860 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7861 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1541 1 2 0 0 [2,0,1,6,7,5]))) (DL 1)))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 159 0 0 0 0 [0,6,2]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl26_ok : checkNarSlice certNarTbl 8079 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7862 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1573 1 2 0 0 [0,3,2,4,1,7]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1470 0 1 0 0 [0,6,2,1,7,4])) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 159 0 0 0 0 [0,6,2]))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1470 0 2 0 0 [0,3,1,2,4,7])) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 159 0 0 0 0 [0,3,1]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7863 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 778 2 1 0 0 [1,0,3,2])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1583 2 0 0 0 [4,6,5,3,2,1])) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1470 0 1 0 0 [0,6,2,1,7,4])) (DF 2) (DF 2) (DF 2))
]
private theorem sl27_ok : checkNarSlice certNarTbl 8083 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7865 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 159 0 0 0 0 [0,3,1]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 159 0 0 0 0 [0,6,2]))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7867 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 159 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 159 1 0 0 0 [2,0,3])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1469 0 1 0 0 [0,6,2,1,3,7])) (DF 2) (DF 2) (DF 2))
]
private theorem sl28_ok : checkNarSlice certNarTbl 8085 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7869 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1130 1 2 0 0 [0,3,2,4,1])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1081 0 1 0 0 [0,6,2,1,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1081 0 2 0 0 [0,3,1,2,4])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7871 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 104 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 1674 1 2 0 0 [2,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7872 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (TR (D (BS 0 (DL 3) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1582 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1582 2 1 0 0 [1,6,7,0,4,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 7965 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))))) (DL 2))) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 1496 2 1 0 0 [4,1,5,6,0,3])) (DR 1))))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl29_ok : checkNarSlice certNarTbl 8087 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 7966 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))))) (DL 2))) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 1826 2 1 0 0 [5,1,6,2,0,4,3])) (DR 1))))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7967 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))) (BP 0 (DR 0) (DG 1 0)))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1542 2 1 0 0 [4,1,5,6,0,3])))))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 7968 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))))) (BP 0 (DR 0) (DG 1 0)))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 1496 2 1 0 0 [4,1,5,6,0,3])) (DR 1))))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 7969 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))))) (BP 0 (DR 0) (DG 1 0)))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DN (SW 1816 2 1 0 0 [5,1,6,2,0,4,3])) (DR 1))))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl30_ok : checkNarSlice certNarTbl 8091 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 7710 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))) (DG 2 1)))) (DL 2))) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1825 1 2 0 0 [2,0,3,4,1,1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 7710 1 0 2 0 [4,5,0,2,1,3,6,8,7])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (DG 1 0)))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1815 2 1 0 0 [4,1,5,6,0,0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4596 0 1 2 0 [1,2,3,4,5,7,8])) (DG 8 0))) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1071 0 2 0 0 [0,1,5,6,8])) (DR 5)) (DL 5)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3126 2 1 0 0 [5,8,7,6,3,4])) (DR 5)) (DL 5)) (DG 2 1)) (DG 2 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 163 1 0 0 0 [0,1,2])) (DR 3)) (DL 3)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl31_ok : checkNarSlice certNarTbl 8095 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1071 0 2 0 0 [0,1,5,6,8])) (DR 5)) (DL 5)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3137 2 1 0 0 [5,7,6,4,3,2])) (DR 5)) (DL 5)) (DG 2 1)) (DG 2 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 247 1 2 0 0 [0,2,3])) (DR 3)) (DL 3)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1071 0 2 0 0 [0,1,5,6,8])) (DG 4 1)) (DG 4 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3130 2 1 0 0 [5,8,7,6,4,3])) (DG 4 1)) (DG 4 0)) (DG 3 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,1])) (DG 2 1)) (DG 2 0)) (DR 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1071 0 2 0 0 [0,1,5,6,8])) (DR 5)) (DL 5)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3131 2 0 1 0 [5,8,6,7,3,4])) (DR 5)) (DL 5)) (DG 2 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 203 1 0 0 0 [1,1,0,2])) (DR 3)) (DL 3)) (DR 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl32_ok : checkNarSlice certNarTbl 8099 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7971 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 954 1 0 0 0 [2,2,4,3,1])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,1,3])) (DG 4 1)) (DG 4 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7976 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7977 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 7978 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5575 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1451 2 0 0 0 [5,6,7,4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 8102 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7979 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 5)) (DL 5))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 5925 1 2 0 0 [2,4,3,5,7,8,6,1]))) (DL 5)) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 2 2 0 0 0 [3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4263 2 1 0 0 [5,8,7,6,4,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 22 2 0 0 0 [3,4])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7983 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 7986 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl34_ok : checkNarSlice certNarTbl 8107 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8089 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5216 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 2 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1582 0 1 0 0 [6,2,1,7,3,5]))) (BP 1 (DG 1 1) (DN (SW 160 1 0 0 0 [7,7,4])))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1582 2 1 0 0 [1,6,7,0,4,2])) (DR 1)) (DG 4 0))) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 160 1 0 0 0 [0,0,3])) (DR 1)) (DG 4 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1674 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 4293 0 1 2 0 [0,2,3,4,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1080 0 1 0 0 [0,7,3,2,4])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1480 0 2 0 0 [0,4,1,3,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 8112 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 3150 0 1 2 0 [0,2,3,4,6,7])) (DG 3 1)) (BP 2 (DN (SW 4311 2 0 1 0 [7,8,3,2,4,6,5])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1932 0 2 0 0 [0,4,2,1,3,6,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 4293 0 1 2 0 [0,2,3,4,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1080 0 1 0 0 [0,7,3,2,4])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1809 0 2 0 0 [0,4,1,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 4262 2 1 0 0 [6,8,7,3,4,0,2])) (DR 6)) (DG 5 0)) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1446 2 0 0 0 [4,5,7,0,3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3153 0 1 2 0 [0,1,2,3,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3405 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl36_ok : checkNarSlice certNarTbl 8114 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 4293 0 1 2 0 [0,1,2,3,5,6,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 4101 0 1 2 0 [0,1,2,3,4,5,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1080 0 1 0 0 [0,6,2,1,3])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7994 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 734 1 2 0 0 [0,1,6,4])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2))
]
private theorem sl37_ok : checkNarSlice certNarTbl 8118 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7995 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,7])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1085 2 1 0 0 [1,6,0,3,2])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7993 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,7])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1807 2 1 0 0 [1,6,5,0,4,3,2])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 8120 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8002 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1086 1 2 0 0 [0,3,2,4,1])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8000 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,7])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,4])) (DG 3 1)) (DL 6)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [2,0])) (DR 1)) (DL 5)) (DR 0)) (DL 2))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 8122 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5595 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,4])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (DL 2))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7999 1 2 0 0 [4,5,6,7,8,0,2,3,1])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1462 0 1 0 0 [0,1,3,2,4,6])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [5,4])) (DG 3 1)) (DL 5)) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [2,0])) (DR 1)) (DL 5)) (DR 0)) (DL 2))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 8124 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5595 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,7])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (DL 2))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8001 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,3])) (DR 3)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [1,0])) (DG 3 1)) (DL 4)) (DR 0)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 8126 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8006 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1085 2 1 0 0 [1,7,0,3,2])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8005 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 2 1)) (DL 6)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [5,1])) (DR 1)) (DL 5)) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl42_ok : checkNarSlice certNarTbl 8128 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8003 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [0,2,4,1,6,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8004 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (DL 2))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2))
]
private theorem sl43_ok : checkNarSlice certNarTbl 8130 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7992 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 5601 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 842 1 0 0 0 [4,4,5,0,1])) (DG 3 1)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 1057 0 2 0 0 [4,0,1,3,7])) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 5602 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5608 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 3 1)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 728 2 1 0 0 [7,8,4,5])) (DG 3 1)) (BP 2 (DN (SW 5603 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4265 0 1 2 0 [0,1,2,3,4,7,8])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 8132 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3104 2 0 1 0 [5,8,0,2,4,3]))) (BP 2 (DG 4 1) (DN (SW 5616 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 722 0 1 0 0 [0,1,2,3]))))) (DG 2 0)) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 237 1 0 0 0 [6,3,0])) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 7) (DF 2) (DF 2) (DF 3) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8012 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8014 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8015 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8016 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 8136 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 3 1)) (BP 2 (DG 6 1) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 6 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3141 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1)) (BP 2 (DN (SW 5623 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 84 0 0 0 0 [7,0,1])) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3070 2 0 1 0 [5,8,6,0,1,2]))) (BP 2 (DG 4 1) (DN (SW 2458 0 2 1 0 [0,1,5,6,7])))) (DG 2 1))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 91 0 0 0 0 [5,0,1])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5629 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 22 0 0 0 0 [3,0]))) (DG 2 0)) (DR 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl46_ok : checkNarSlice certNarTbl 8141 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8023 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (SB (SW 47 0 0 0 0 [0,1])) (DF 1) (SB (SW 1355 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 22 0 0 0 0 [3,0])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 22 0 0 0 0 [3,0])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DG 2 1) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2431 2 1 0 0 [6,7,3,5,0]))) (BP 2 (DG 2 1) (DN (SW 8037 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0))) (DR 0)) (DL 0))) (SB (SW 201 1 0 0 0 [6,6,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 7) (DF 1) (DF 3) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 8144 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8514 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1827 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1521 0 2 0 0 [0,1,2,3,5,4])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8483 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8468 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1))))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8485 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,5])) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 8147 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5854 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 8506 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8465 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 8 0)) (DG 3 0)))) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 5 0)) (DL 1)) (DG 3 0))))) (DF 0)) (DF 3) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (SB (SW 1696 2 0 0 0 [5,5,7,6,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8506 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8465 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0)) (DG 5 0))) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DG 5 0)) (DL 1)) (DG 2 0))))) (DF 0)) (DF 3) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1502 0 1 0 0 [0,1,2,7,4,5]))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2))
]
private theorem sl49_ok : checkNarSlice certNarTbl 8150 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1537 0 2 0 0 [0,1,3,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 175 2 0 0 0 [4,5,7])) (DG 7 0)) (DG 3 0)) (DG 1 0))))) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 5 0)) (DL 1)) (DG 2 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 3) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 8466 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 175 2 0 0 0 [3,4,6])) (DG 6 0)) (DL 3)) (DG 1 0))))) (DF 2)) (DF 5) (DF 5) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [1,0,2])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5856 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [2,3])) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 8153 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8506 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8465 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1547 0 2 0 0 [4,2,1,3,5,6])) (DG 7 0)) (DG 3 0)) (DG 1 0)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 5 0)) (DL 1)) (DG 3 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))) (DF 0)) (DF 3) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1537 0 1 0 0 [0,1,2,4,5,6])) (DG 8 0)) (DG 3 0)) (DG 6 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 175 1 0 0 0 [7,4,6])) (DG 6 0)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 176 1 0 0 0 [0,3,4])) (DG 6 0)) (DL 1)) (DG 3 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6))) (DF 0)) (DF 2) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6))
]
private theorem sl51_ok : checkNarSlice certNarTbl 8156 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8466 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 175 2 0 0 0 [3,4,6])) (DG 6 0)) (DL 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 175 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))) (DF 0)) (DF 5) (DF 5) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3356 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3382 1 2 0 0 [5,3,7,6,1,2]))) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 0) (SB (SW 1319 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 976 1 2 0 0 [0,3,4,1,7])) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 8)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4))
]
private theorem sl52_ok : checkNarSlice certNarTbl 8158 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6610 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6610 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8462 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))))))) (DF 1) (SB (SW 1488 0 2 0 0 [0,1,2,4,7,6])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1)) (DF 0) (SB (SW 1488 1 2 0 0 [2,3,4,1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 6607 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6612 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8462 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0)))))) (DF 2) (DF 2) (SB (SW 1495 0 1 0 0 [0,6,2,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1547 1 0 0 0 [7,5,4,3,6,1])) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1550 1 0 0 0 [7,5,4,3,1,2])) (DG 4 0)))))))) (DF 0) (SB (SW 1274 2 1 0 0 [1,6,7,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 8160 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8506 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DG 8 0)) (DG 2 0)) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5852 0 2 1 0 [0,2,1,5,6,8,7,4])) (DG 8 0)) (DG 2 0)) (DG 3 0)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [3,6,7])) (DG 6 0)) (DG 2 0)) (DG 1 0))))) (DF 1)) (DF 0) (SB (SW 1556 1 2 0 0 [0,2,3,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [1,5,7])) (DG 5 0)) (DL 1)) (DG 2 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 2) (DF 2) (SB (SW 1495 0 1 0 0 [0,5,2,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5851 0 2 1 0 [0,2,1,6,8,7,4,5])) (DN (SW 3443 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1561 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl54_ok : checkNarSlice certNarTbl 8162 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 6609 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6609 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6506 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6609 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6644 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6644 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1594 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))))))) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,7,6,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (SB (SW 1577 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 8164 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8506 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8465 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [7,6,5])) (DG 5 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [4,5,6])) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (SB (SW 1697 2 1 0 0 [1,1,7,6,2,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,4,3,5,1,7])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6607 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6612 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8462 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1547 2 0 0 0 [4,6,7,5,3,2])) (DG 7 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1550 2 0 0 0 [4,6,7,5,2,1])) (DG 7 0)) (DG 2 0))))))) (DF 0) (SB (SW 1577 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,6,5])) (DF 0)) (DF 2) (DF 2) (SB (SW 1594 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl56_ok : checkNarSlice certNarTbl 8165 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6468 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8461 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1199 2 0 0 0 [4,4,6,5,0,1])) (DG 6 0)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 1162 0 1 0 0 [0,6,2,1,7,5]))) (DG 1 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 2 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 6473 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 1410 0 2 0 0 [0,3,2,4,5,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4390 1 2 0 0 [3,5,4,6,8,7,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))
]
private theorem sl57_ok : checkNarSlice certNarTbl 8167 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 6869 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DN (SW 777 2 1 0 0 [1,4,5,0]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 3301 2 1 0 0 [5,8,7,6,3,1]))) (DL 5))) (DL 2))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 1576 2 1 0 0 [3,6,4,5,2,1]))) (DL 3))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 3443 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 3443 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,5,1,6])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl58_ok : checkNarSlice certNarTbl 8170 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1131 1 2 0 0 [0,3,5,1,6])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8430 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8433 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 172 1 0 0 0 [3,7,5])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1489 0 2 0 0 [0,3,1,2,4,6])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8431 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 172 1 0 0 0 [3,7,5])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1489 0 2 0 0 [0,3,1,2,4,5])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8433 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 5 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1124 1 0 0 0 [7,6,5,4,2])) (DG 5 0))))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 54 2 0 0 0 [5,6])) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 8175 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5841 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1))) (DG 5 0)))))) (DF 2) (SB (SW 172 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 51 2 0 0 0 [5,6])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5841 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 5 0)))))) (DF 2) (SB (SW 172 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 179 2 0 0 0 [4,6,5])) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5842 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1))) (DG 4 0)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 51 2 0 0 0 [3,5])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 172 1 0 0 0 [3,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8432 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 8439 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 51 2 0 0 0 [4,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 1489 0 1 0 0 [0,5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl60_ok : checkNarSlice certNarTbl 8179 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5842 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 2 1))) (DG 3 0)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 51 2 0 0 0 [4,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 1489 0 1 0 0 [0,5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8434 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8438 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (SB (SW 1820 1 0 0 0 [2,7,4,5,3,0,6])) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 172 1 0 0 0 [2,7,4])) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1824 2 0 0 0 [4,3,6,5,0,2,1])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 8435 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 172 1 0 0 0 [2,7,4])) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1477 0 2 0 0 [2,0,3,4,6,5])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8436 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 4 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (SB (SW 172 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 51 2 0 0 0 [4,6])) (DF 1))
]
private theorem sl61_ok : checkNarSlice certNarTbl 8183 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 8437 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 4 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (SB (SW 172 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 179 2 0 0 0 [3,6,5])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8438 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 4 0)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1544 0 1 0 0 [6,1,7,3,5,4])) (DG 4 0))))))) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 337 2 0 0 0 [3,6,5])) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8439 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1))) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 355 2 0 0 0 [3,5,1])) (DG 2 1))))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 54 1 0 0 0 [3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5844 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 51 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (SB (SW 179 2 0 0 0 [4,6,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl62_ok : checkNarSlice certNarTbl 8187 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8440 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8441 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 51 1 0 0 0 [2,5])) (DF 5)) (DF 1) (SB (SW 1824 2 0 0 0 [4,3,6,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5845 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 51 1 0 0 0 [2,5])) (DF 5)) (DF 1) (SB (SW 1477 0 2 0 0 [2,0,3,4,6,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8441 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 1 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 706 0 1 0 0 [6,1,7,4])) (DG 1 1))))))) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (SB (SW 54 2 0 0 0 [4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5847 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 5 1))) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (SB (SW 51 1 0 0 0 [2,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (SB (SW 179 2 0 0 0 [3,6,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl63_ok : checkNarSlice certNarTbl 8191 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4660 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 594 2 1 0 0 [1,7,6,0]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3205 1 0 2 0 [4,5,0,1,3,8]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 6) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (SB (SW 105 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4380 1 2 0 0 [4,5,6,8,0,2,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4380 1 2 0 0 [4,5,6,7,0,2,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5808 1 2 0 0 [3,5,4,6,8,7,2,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (SB (SW 1254 1 2 0 0 [0,1,2,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 8195 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3227 0 1 2 0 [0,1,2,3,5,8])) (DG 8 0))) (DG 5 0))) (DR 0)))) (DF 3) (SB (SW 49 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 1847 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 6842 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 197 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 6842 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 197 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 6851 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 197 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 8200 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 4423 0 2 1 0 [0,1,3,2,6,8,7]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 197 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 6842 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1344 1 2 0 0 [0,2,3,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 6851 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1746 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 8444 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 197 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 4633 0 1 2 0 [1,2,3,4,5,6,8])) (DG 8 0))) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 172 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 8204 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4896 1 2 0 0 [3,5,4,6,8,7,2,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 197 1 0 0 0 [0,1,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4908 1 2 0 0 [3,5,4,6,8,7,2,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 197 1 0 0 0 [0,1,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3245 0 1 2 0 [0,1,2,6,7,8])) (DG 8 0))) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 6) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 170 0 0 0 0 [0,6,1])) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1810 1 2 0 0 [0,2,1,3,4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8495 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8446 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5848 0 2 1 0 [0,1,3,2,8,4,5,6])) (DN (SW 5869 0 1 2 0 [0,1,2,3,4,5,6,8])))))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 1822 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 8209 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8496 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5848 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 8 0))))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 1495 1 2 0 0 [2,0,3,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 5861 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 5865 0 2 1 0 [0,1,3,2,8,7,4,5])) (DG 8 0))))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3)) (DF 0) (SB (SW 1495 1 2 0 0 [2,0,3,1,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 5861 0 2 1 0 [0,1,3,2,7,8,6,5])) (DN (SW 5865 0 1 2 0 [0,1,2,3,5,6,7,8])))) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 8213 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8446 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5869 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1534 1 0 0 0 [4,6,5,7,2,1])) (DN (SW 356 0 1 0 0 [7,2,6])))) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 1494 1 2 0 0 [2,0,3,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5848 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 5869 0 2 1 0 [0,1,3,2,6,7,8,5])) (DG 3 1))))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1555 1 0 0 0 [7,5,6,2,3,1])) (DN (SW 1564 0 1 0 0 [6,3,1,2,7,5])))) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 54 2 0 0 0 [5,7])) (DF 2)) (DF 0) (SB (SW 54 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5848 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 3 1))) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1493 0 1 0 0 [0,1,2,7,4,5])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 54 2 0 0 0 [5,7])) (DF 2)) (DF 0) (SB (SW 54 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 8216 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5862 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5868 0 2 1 0 [0,1,3,2,8,4,5,6])) (DG 3 1))))) (DR 0)))) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 179 2 0 0 0 [1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5864 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DN (SW 5867 0 2 1 0 [0,1,3,2,8,7,4,5])) (DG 3 1))))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 6157 1 0 2 0 [2,4,3,1,5,7,6,8]))) (DL 5))) (DL 2)) (DR 0)))) (DF 0) (SB (SW 1870 2 1 0 0 [3,4,6,5,0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl70_ok : checkNarSlice certNarTbl 8219 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (SB (SW 49 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 49 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3440 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1344 1 2 0 0 [0,2,3,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4799 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1353 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8482 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 8490 1 0 2 0 [3,5,4,6,0,1,2,7,8])))) (DG 5 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 8222 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8490 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1))) (DG 5 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1125 1 0 0 0 [7,6,5,4,1])) (DG 5 0))) (DR 0))))) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8489 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1))) (DG 5 0))) (DR 0)))) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8480 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 5858 1 0 2 0 [2,4,3,5,1,6,8,7])))) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 1849 0 1 0 0 [6,1,7,7,3,4,5])) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 172 1 0 0 0 [2,7,4])) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1))
]
private theorem sl72_ok : checkNarSlice certNarTbl 8226 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8484 1 2 0 0 [2,4,5,3,7,8,6,0,1])) (DG 8 0))) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (SB (SW 172 1 0 0 0 [2,7,4])) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5858 1 0 2 0 [2,4,3,5,1,6,8,7])) (DG 5 1))) (DG 4 0))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 1125 1 0 0 0 [7,5,4,3,1])) (DG 4 0))) (DR 0))))) (DF 5)) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (BP 2 (DN (SW 5856 1 0 2 0 [2,4,3,5,0,1,6,8])) (DG 5 1))) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 172 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1))
]
private theorem sl73_ok : checkNarSlice certNarTbl 8229 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8473 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8486 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5852 1 0 2 0 [4,5,6,0,2,1,3,8])) (DN (SW 5872 1 0 2 0 [4,5,6,0,2,1,3,8])))))) (DG 1 0)))) (DF 3) (SB (SW 1846 0 1 0 0 [7,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3)) (DF 2) (SB (SW 1506 0 2 0 0 [4,1,2,3,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1822 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8474 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5852 1 0 2 0 [4,5,6,0,2,1,3,7])) (DG 8 0))))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3)) (DF 2) (SB (SW 1525 0 2 0 0 [4,1,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1495 1 2 0 0 [2,0,3,1,6,5])) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 8232 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8475 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8487 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0))))) (DG 1 0)))) (DF 2) (SB (SW 1507 0 2 0 0 [4,1,2,3,7,6])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1495 1 2 0 0 [2,0,3,1,6,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8476 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1827 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 2 0 0 0 [5,4,6])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8478 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1545 1 2 0 0 [0,3,2,4,1,6])) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 8234 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8486 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5872 1 0 2 0 [4,5,6,0,2,1,3,8])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1858 1 0 0 0 [4,6,5,7,2,3,1])) (DN (SW 1550 0 1 0 0 [7,3,1,2,5,6])))) (DG 1 0))))) (DF 3)) (DF 2) (SB (SW 1935 0 2 0 0 [0,4,1,2,3,6,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [5,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5852 2 0 1 0 [6,7,8,0,3,1,2,5])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 5872 2 0 1 0 [6,7,8,0,3,1,2,5])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1547 0 1 0 0 [6,3,1,2,7,5])) (DN (SW 1549 0 1 0 0 [6,3,1,2,7,5])))) (DG 1 0))))) (DF 3)) (DF 2) (SB (SW 1936 0 2 0 0 [0,4,1,2,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 54 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [4,5])) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 8237 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8487 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1866 0 1 0 0 [7,3,1,2,4,6,5])) (DG 5 0))) (DG 1 0))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [5,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5852 2 0 1 0 [6,7,8,0,3,1,2,4])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1502 0 1 0 0 [0,1,2,7,4,5])) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 54 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [4,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8472 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1827 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1830 0 2 0 0 [0,1,2,3,5,4,6])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 8239 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8481 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5858 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1526 0 2 0 0 [4,1,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8483 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8491 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1))))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8485 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,5])) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 8242 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5854 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8488 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0))) (DG 1 0)))) (DF 5) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 172 2 0 0 0 [4,3,6])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [1,0,2])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8491 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 1125 0 2 0 0 [4,2,1,3,5])) (DG 3 1))) (DG 1 0))))) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 8245 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5858 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 54 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1493 2 0 0 0 [5,7,6,0,3,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5857 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 433 1 0 0 0 [2,4,3])) (DG 5 1))) (DG 3 0))) (BS 1 (DL 2) (DG 3 1))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0)) (DF 5) (TR (D (BS 1 (DL 2) (BP 1 (DG 5 0) (DG 5 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 1412 2 0 0 0 [3,4,6,5,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))))))) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [7,0,0,3]))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 8248 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [7,0,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 3189 2 1 0 0 [5,8,7,6,0,1])) (DG 4 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 1092 2 0 0 0 [5,8,6,0,1])) (DG 4 1))) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,5,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 170 0 0 0 0 [0,5,1])) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))))))) (DF 4)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 8232 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8212 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 8234 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8214 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 8) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 8252 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 8235 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5750 0 1 2 0 [0,2,3,4,5,6,7,8]))))))))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 8236 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8]))))))))) (DF 8) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 8) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DN (SW 8232 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8228 2 0 1 0 [7,8,0,3,1,2,4,6,5])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 8212 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5713 1 0 2 0 [4,5,0,2,1,3,7,8]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 1846 0 1 0 0 [7,1,3,2,4,5,6])))) (DG 3 0))))) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 8256 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 8232 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8225 2 0 1 0 [6,7,8,0,3,1,2,4,5])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 8212 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 5713 1 0 2 0 [4,5,0,2,1,3,6,7]))))))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 1506 0 1 0 0 [6,1,3,2,7,5])))) (DG 3 0))))) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 8235 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DN (SW 5737 2 1 0 0 [6,8,7,4,5,0,3,1])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5750 0 2 1 0 [0,3,2,6,8,7,4,5])) (DN (SW 1092 0 2 0 0 [0,1,3,6,8]))))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 8259 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DN (SW 8234 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 8229 2 0 1 0 [7,8,0,3,1,2,6,4,5])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 8214 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1507 0 1 0 0 [7,1,3,2,5,6])))) (DG 3 0))))) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DR 5) (DN (SW 8235 2 0 1 0 [5,8,6,7,0,1,2,3,4])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DR 5) (DN (SW 5737 0 1 2 0 [0,1,2,3,4,5,6,8]))))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl84_ok : checkNarSlice certNarTbl 8261 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8232 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8228 2 0 1 0 [7,8,0,3,1,2,4,6,5])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8225 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DN (SW 8227 1 0 2 0 [4,5,6,0,2,1,3,7,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8212 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5736 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5736 0 2 1 0 [0,1,3,2,7,8,4,5])) (DN (SW 5742 0 1 2 0 [0,1,2,3,4,5,7,8]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1941 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1940 0 2 0 0 [0,4,1,2,3,6,5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 8263 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8233 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8242 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5749 1 0 2 0 [4,5,6,0,2,1,3,8])) (DN (SW 5751 1 0 2 0 [4,5,6,0,2,1,3,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8213 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8219 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8]))))))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1942 0 2 0 0 [0,4,1,2,3,5,6,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8234 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8243 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8229 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DN (SW 8231 1 0 2 0 [4,5,0,2,1,3,7,6,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8214 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8220 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1844 0 2 0 0 [0,4,1,2,3,7,6])) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 8264 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8235 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8241 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5737 1 2 0 0 [4,5,6,7,8,0,2,1])) (DN (SW 1092 1 2 0 0 [4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5750 0 1 2 0 [0,2,3,4,5,6,7,8])) (DN (SW 1092 0 2 0 0 [0,1,3,7,8])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8236 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8244 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8245 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 8249 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,8])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4413 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,8]))))))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 8266 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8228 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8227 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5736 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5742 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1943 0 2 0 0 [0,4,1,2,3,6,5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 8268 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8242 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5751 1 0 2 0 [4,5,6,0,2,1,3,8])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8219 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1944 0 2 0 0 [0,4,1,2,3,5,6,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 8269 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8225 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 8227 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5736 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5742 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 55 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 8270 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8243 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8231 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8220 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1505 0 2 0 0 [0,4,2,3,7,6])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8241 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 1407 1 2 0 0 [4,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1407 0 2 0 0 [0,0,1,3,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1827 0 1 0 0 [0,1,3,2,4,5,6])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 8271 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5737 2 1 0 0 [6,8,7,4,5,0,3,1])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 1092 2 1 0 0 [6,8,7,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,6,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 1 0 0 0 [4,6,5])) (DN (SW 170 1 0 0 0 [4,6,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8229 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8231 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 2 1 0 [0,1,3,2,7,8,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 172 0 0 0 0 [0,7,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 8273 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8244 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8249 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 172 0 0 0 0 [0,7,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8245 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8249 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4413 0 1 2 0 [0,1,2,3,5,6,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 8275 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 8237 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8226 1 0 2 0 [4,5,6,0,2,1,3,7,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8216 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5740 0 2 1 0 [0,1,3,2,7,8,4,5]))))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1945 0 2 0 0 [0,4,1,2,3,6,5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 8238 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 8230 1 0 2 0 [4,5,0,2,1,3,6,8,7])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8217 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5740 0 2 1 0 [0,1,3,2,6,7,4,5]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1946 0 2 0 0 [0,4,1,2,3,5,6,7])) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 8239 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8247 0 2 1 0 [0,1,3,2,7,8,4,6,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5735 0 1 2 0 [0,1,2,3,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5741 0 2 1 0 [0,1,3,2,7,8,6,5]))))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 8277 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 8240 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 8248 0 2 1 0 [0,1,3,2,6,7,8,4,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8218 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5739 0 2 1 0 [0,1,3,2,6,7,8,5]))))))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8184 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8186 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8191 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5720 2 0 1 0 [7,8,0,3,1,2,4,5])) (DG 3 1)))))))) (DF 3) (SB (SW 1941 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1845 0 2 0 0 [0,4,1,2,3,6,5])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 8280 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8176 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 8179 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8182 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5720 2 0 1 0 [6,7,0,3,1,2,4,5])) (DG 3 1)))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2)) (DF 3) (SB (SW 1940 0 1 0 0 [0,6,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8185 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8187 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8192 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 8194 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)))))))) (DF 3) (SB (SW 1844 0 1 0 0 [0,7,1,3,2,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 8282 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8177 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 8180 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8183 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 8190 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)))))))) (DF 3) (SB (SW 1942 0 1 0 0 [0,6,1,3,2,7,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8246 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5737 2 0 1 0 [6,8,7,0,1,3,5,4])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5737 1 2 0 0 [3,4,5,6,8,0,2,1])) (DN (SW 1092 1 2 0 0 [3,4,5,6,8])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5737 0 1 2 0 [0,1,2,3,4,6,7,8])) (DN (SW 1092 2 0 0 0 [6,8,7,0,1])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,3,4])) (DN (SW 1092 0 1 0 0 [0,1,2,3,4]))))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 8284 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5737 2 0 1 0 [6,8,7,0,1,3,5,4])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1092 1 2 0 0 [3,4,5,6,8])) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1092 2 0 0 0 [6,8,7,0,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,3,4])) (DG 5 1)))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5])))))))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 287 2 0 0 0 [6,7,1]))) (BP 2 (DG 5 1) (DN (SW 743 2 0 0 0 [6,8,7,1])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 7 1)) (BS 2 (DG 5 0) (DG 5 0))))))) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 8286 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 5750 2 0 1 0 [5,6,7,0,1,2,3,4])) (DR 5))) (BS 2 (DL 5) (BP 2 (DN (SW 1092 2 1 0 0 [5,8,7,3,4])) (DR 5))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1092 2 0 0 0 [5,8,6,0,1])) (DR 5))) (BS 2 (DL 5) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,3,4])) (DR 5)))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 172 0 0 0 0 [0,5,1])) (DN (SW 172 0 0 0 0 [0,5,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 172 1 0 0 0 [3,6,4])) (DN (SW 170 0 0 0 0 [0,5,1])))))))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 8215 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 4412 2 0 1 0 [5,8,6,7,1,3,4])) (DG 4 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1092 2 0 0 0 [5,8,6,0,1])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 1092 2 0 0 0 [5,8,6,0,1])) (DG 4 1)))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 172 0 0 0 0 [0,5,1])) (DN (SW 51 1 0 0 0 [3,4])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,5,1])) (DN (SW 51 1 0 0 0 [3,4])))))))) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 55 2 0 0 0 [4,6])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 8288 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8227 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5742 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 51 2 0 0 0 [5,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8231 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 8290 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8249 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,8])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1))))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8226 1 0 2 0 [4,5,6,0,2,1,3,7,8])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5740 0 2 1 0 [0,1,3,2,7,8,4,5])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2])))))))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 8292 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 8230 1 0 2 0 [4,5,0,2,1,3,6,8,7])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5740 0 2 1 0 [0,1,3,2,6,7,4,5])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))))))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 8247 0 2 1 0 [0,1,3,2,7,8,4,6,5])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5741 0 2 1 0 [0,1,3,2,7,8,6,5])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2])))))))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 8248 0 2 1 0 [0,1,3,2,6,7,8,4,5])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5739 0 2 1 0 [0,1,3,2,6,7,8,5])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))))))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 8294 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8186 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5720 2 0 1 0 [7,8,0,3,1,2,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (SB (SW 55 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8179 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5720 2 0 1 0 [6,7,0,3,1,2,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (SB (SW 1943 0 1 0 0 [0,6,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 8297 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8187 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8194 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (SB (SW 1505 0 1 0 0 [0,7,3,2,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8180 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8190 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (SB (SW 1944 0 1 0 0 [0,6,1,3,2,7,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 8299 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 4413 2 0 1 0 [5,8,6,7,1,4,3])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 1092 2 0 0 0 [5,8,6,0,1])) (DG 4 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 51 2 0 0 0 [4,6])) (DR 3))) (BS 2 (DL 3) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DR 3))))))) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 172 0 0 0 0 [0,5,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,5,1])) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 8188 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 8193 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)))))))) (DF 3) (SB (SW 1946 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 8178 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 8189 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1)))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1945 0 1 0 0 [0,6,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 8301 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 5718 1 0 2 0 [4,5,6,0,2,1,3,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5719 1 2 0 0 [4,6,5,8,0,2,3,1])) (DG 3 1))) (DG 2 1)))))) (DF 3) (SB (SW 53 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1845 0 2 0 0 [0,4,1,2,3,6,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 287 2 1 0 0 [6,7,4]))) (BP 2 (DG 3 1) (DN (SW 743 2 1 0 0 [6,8,7,4])))) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1510 0 1 0 0 [0,1,3,2,4,5])) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 8) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1405 1 0 0 0 [7,4,6,5,0,2]))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 8) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [7,0,0,3]))) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 8304 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [7,0,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 8 0)))) (DG 2 0))))) (DF 8) (DF 8) (DF 8) (DF 6) (DF 8) (DF 6) (TR (D (BS 0 (DL 0) (BP 0 (DR 7) (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,6]))) (DG 2 0)))))) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 8 0)) (DG 6 0))) (DG 2 0))))) (DF 6) (DF 6) (TR (D (BS 0 (DL 0) (BP 0 (DR 7) (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,6]))) (DG 2 0)))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))) (DG 6 0))) (DG 2 0))))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 0) (BP 0 (DR 7) (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,6]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2])))
]
private theorem sl107_ok : checkNarSlice certNarTbl 8308 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 7 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8) (DF 6)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))) (DG 2 0))))) (DF 8) (DF 7) (DF 7) (DF 8) (DF 7) (DF 8) (DF 7) (DF 8)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))) (DL 6))) (DG 2 0))))) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 1405 1 0 0 0 [7,3,5,4,0,2]))) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 8 0)))) (DG 2 0))))) (DF 8) (DF 8) (DF 8) (DF 6) (DF 8) (DF 6) (SB (SW 1405 1 0 0 0 [7,3,5,4,0,2])) (DF 8)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 8312 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 8 0)) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (SB (SW 1405 1 0 0 0 [7,3,5,4,0,2])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 8235 1 2 0 0 [2,4,5,3,6,8,7,0,1])))))) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 8147 1 2 0 0 [2,4,5,3,6,8,7,0,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DL 6) (BP 2 (DN (SW 8235 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 5737 2 0 1 0 [6,8,7,0,1,2,5,4])))))) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DL 6) (BP 2 (DN (SW 8147 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 1092 2 0 0 0 [6,8,7,0,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 8) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl109_ok : checkNarSlice certNarTbl 8316 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DL 5) (BP 2 (DN (SW 8235 2 1 0 0 [5,8,7,6,2,4,3,0,1])) (DN (SW 5750 2 1 0 0 [5,7,6,2,4,3,0,1])))))) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DL 5) (BP 2 (DN (SW 8147 2 1 0 0 [5,8,7,6,2,4,3,0,1])) (DN (SW 1092 2 0 0 0 [5,8,6,0,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [6,0,0,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [6,0,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 0 0 0 [3,5,4,0,1]))) (DG 2 0)) (DR 3)))))) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 201 1 0 0 0 [3,3,7,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 199 0 0 0 0 [3,0,0,1])) (DF 3))
]
private theorem sl110_ok : checkNarSlice certNarTbl 8319 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 199 0 0 0 0 [3,0,0,1])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 201 1 0 0 0 [3,3,7,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))) (DG 2 0)) (DR 3)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 2) (DF 8) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 201 1 0 0 0 [3,3,6,5]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [4,3,5])) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 2 0 0 0 [5,8,6,0,2]))) (DG 2 0)) (DG 3 0)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [4,3,6])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [5,0,0,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 1090 1 0 0 0 [3,5,4,0,1])) (DG 8 0)) (DG 2 0)) (DR 3)))))) (DF 2) (DF 2) (SB (SW 201 1 0 0 0 [3,3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 199 0 0 0 0 [3,0,0,1])) (DF 3))
]
private theorem sl111_ok : checkNarSlice certNarTbl 8323 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 199 0 0 0 0 [3,0,0,1])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (SB (SW 201 1 0 0 0 [3,3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DL 7) (BP 2 (DG 2 1) (DN (SW 8232 1 0 2 0 [3,5,4,6,0,1,2,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 8386 1 2 0 0 [3,5,6,4,7,8,0,1,2]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 2) (BP 1 (DR 0) (BS 2 (DL 6) (BP 2 (DR 1) (DN (SW 1506 1 2 0 0 [0,4,3,5,1,7])))))))) (DF 0)) (DF 7) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DL 7) (BP 2 (DN (SW 8232 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8228 2 1 0 0 [7,8,3,6,5,4,0,2,1])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 8386 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 8227 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DN (SW 1846 1 0 0 0 [7,5,6,4,0,1,2])))) (DG 2 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 2) (BP 1 (DR 0) (BS 2 (DL 6) (BP 2 (DN (SW 1506 1 2 0 0 [0,4,3,5,1,7])) (DN (SW 1849 2 1 0 0 [1,7,0,0,5,4,3]))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl112_ok : checkNarSlice certNarTbl 8327 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 8232 1 2 0 0 [2,4,5,3,6,8,7,0,1])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 8228 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 1846 1 2 0 0 [0,3,2,4,5,7,6])))))))) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 8 0)) (BP 2 (DG 5 1) (DN (SW 8234 1 0 2 0 [2,4,3,5,0,1,7,6,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 8229 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (BP 2 (DG 4 1) (DN (SW 1507 1 2 0 0 [0,3,2,4,7,5])))))))) (DF 0)) (DF 8) (DF 8) (DF 6) (DF 6) (DF 8) (DF 8) (DF 8) (DF 6)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8234 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8148 1 0 2 0 [2,4,3,5,0,1,7,6,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 6 1) (BP 2 (DN (SW 8229 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8155 1 0 2 0 [2,4,3,5,0,1,7,6,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1507 1 2 0 0 [0,3,2,4,7,5])) (DG 5 0))))))) (DF 0)) (DF 6) (DF 8) (DF 6) (DF 5) (DF 8) (DF 5) (DF 8) (DF 6)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1))
]
private theorem sl113_ok : checkNarSlice certNarTbl 8330 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 8212 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 5736 2 0 1 0 [5,8,6,7,0,2,3,4])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5736 2 1 0 0 [5,8,7,6,3,4,0,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5742 2 0 1 0 [5,8,6,7,0,2,3,4])) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1822 0 1 0 0 [0,5,2,1,3,6,4])) (DN (SW 51 1 0 0 0 [3,4])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2])))))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 55 2 0 0 0 [4,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 2 0 0 0 [4,5])) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 8333 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 8213 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 8219 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4412 2 1 0 0 [5,8,7,6,3,0,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4414 2 0 1 0 [5,8,6,7,0,2,3])) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1495 0 1 0 0 [0,5,2,6,3,4])) (DN (SW 179 1 0 0 0 [6,3,4])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2])))))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 2 0 0 0 [4,5])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3404 0 2 1 0 [2,1,7,8,3,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3455 2 0 1 0 [7,8,2,1,5,3])) (DG 2 1)))))))) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [5,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl115_ok : checkNarSlice certNarTbl 8334 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8163 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (BP 2 (DG 2 1) (DN (SW 3366 0 1 2 0 [1,2,4,5,6,7])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1334 0 1 0 0 [0,6,2,1,7,4])) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 287 2 1 0 0 [5,7,3]))) (BP 2 (DG 2 1) (DN (SW 743 2 1 0 0 [5,8,7,3])))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1022 0 1 0 0 [5,0,1,6,3])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 8163 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DN (SW 2666 0 1 2 0 [0,1,2,5,6,7]))) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1561 0 1 0 0 [6,2,1,7,4,5])) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 8336 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [6,8,4])) (DN (SW 2666 0 1 2 0 [0,1,2,5,7,8]))) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,3,5,7,8])) (DN (SW 2592 0 1 2 0 [1,2,5,7,8])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1022 0 1 0 0 [6,0,1,7,4])) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [5,7,3])) (DN (SW 2593 0 1 2 0 [1,2,4,6,7]))) (BP 2 (DN (SW 743 2 1 0 0 [5,8,7,3])) (DG 8 0))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1022 0 1 0 0 [5,0,1,6,3])) (DF 2) (DF 5) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [5,7,3])) (DN (SW 2666 0 1 2 0 [0,1,2,4,6,7]))) (BP 2 (DN (SW 743 2 1 0 0 [5,8,7,3])) (DG 8 0))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1022 0 1 0 0 [5,0,1,6,3])) (DF 2) (DF 5) (DF 2))
]
private theorem sl117_ok : checkNarSlice certNarTbl 8339 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3368 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3368 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8219 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4414 1 0 2 0 [3,5,4,6,0,1,8])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 51 1 0 0 0 [3,6])) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DN (SW 51 0 0 0 0 [0,2])) (DG 1 1))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 179 2 0 0 0 [4,6,5])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 51 0 0 0 0 [0,1])) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [2,3])) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 8342 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DN (SW 8216 1 0 2 0 [3,5,4,6,0,1,2,7,8])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5740 1 2 0 0 [3,5,6,4,7,8,0,1])))) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 54 2 0 0 0 [5,6])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 54 2 0 0 0 [5,6])))))))) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [2,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8191 2 1 0 0 [7,8,3,6,5,4,0,2,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5720 2 1 0 0 [7,8,3,6,5,4,0,1])) (DG 2 1))) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1824 0 2 0 0 [0,3,1,2,5,4,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 51 0 0 0 0 [0,1])) (DG 2 1))))))) (DF 1)) (DF 2) (SB (SW 55 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [2,3])) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 8345 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 8214 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8220 1 0 2 0 [2,4,3,5,0,1,7,6,8])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4412 1 2 0 0 [2,4,5,3,8,0,1])) (DN (SW 4414 1 0 2 0 [2,4,3,5,0,1,8])))) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 1495 0 2 0 0 [0,2,1,3,6,5])) (DN (SW 179 2 0 0 0 [3,6,5])))) (BS 2 (DL 3) (BP 2 (DN (SW 51 0 0 0 0 [0,1])) (DN (SW 51 0 0 0 0 [0,1])))))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 8220 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4414 1 0 2 0 [2,4,3,5,0,1,8])) (DG 5 1))) (DG 1 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 51 1 0 0 0 [2,5])) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DN (SW 51 1 0 0 0 [2,5])) (DG 1 1))))))) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 179 2 0 0 0 [3,6,5])) (DR 3))) (BS 2 (DL 3) (BP 2 (DN (SW 51 0 0 0 0 [0,1])) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 8347 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 8217 1 0 2 0 [2,4,3,5,0,1,6,8,7])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5740 1 2 0 0 [2,4,5,3,6,8,0,1])))) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 54 2 0 0 0 [4,6])))) (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 54 2 0 0 0 [4,6])))))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 8182 2 0 1 0 [6,7,8,0,1,2,5,3,4])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5720 2 1 0 0 [6,8,2,5,4,3,0,1])) (DG 5 1))) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 1489 2 0 0 0 [4,3,6,5,2,1])) (DR 3))) (BS 2 (DL 3) (BP 2 (DN (SW 51 0 0 0 0 [0,1])) (DR 3))))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0)) (DF 5) (SB (SW 55 1 0 0 0 [2,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 0 0 0 [3,5,4,0,1]))) (DG 2 0))) (DG 1 0))))) (DF 8) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 199 0 0 0 0 [3,0,0,1])))
]
private theorem sl121_ok : checkNarSlice certNarTbl 8349 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1090 1 0 0 0 [3,5,4,0,1])) (DG 8 0)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 199 0 0 0 0 [3,0,0,1]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (BP 2 (DN (SW 287 1 2 0 0 [2,5,8])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2593 2 0 1 0 [6,7,1,5,3])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (BP 2 (DN (SW 743 1 2 0 0 [2,4,5,8])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 42 2 0 0 0 [3,6])) (DR 3))) (DG 1 0))))) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3449 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4092 2 0 1 0 [6,7,8,1,5,3,4])) (DG 5 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl122_ok : checkNarSlice certNarTbl 8352 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 8232 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 8234 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 8235 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8234 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8148 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 8356 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8149 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8381 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DN (SW 8150 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 8) (DF 8) (DF 8) (DF 3) (DF 8) (DF 3) (DF 8) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8149 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8150 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 8249 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 6) (DF 8) (DF 6) (DF 3) (DF 8) (DF 3) (DF 8) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8234 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8148 1 0 2 0 [2,4,3,5,0,1,7,6,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 8214 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8220 1 0 2 0 [2,4,3,5,0,1,7,6,8]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (DF 8) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (DF 4) (DF 2))
]
private theorem sl124_ok : checkNarSlice certNarTbl 8361 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4161 2 0 1 0 [5,8,6,7,2,1,4]))) (DG 2 0)) (DG 3 0)))))) (DF 1) (SB (SW 126 2 0 0 0 [3,4,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8174 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1347 1 2 0 0 [0,2,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8175 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1929 1 2 0 0 [0,2,3,4,5,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 8183 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 8190 0 2 1 0 [0,2,1,5,6,8,7,4,3])) (DG 2 1))))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1489 0 1 0 0 [0,5,2,1,6,4])) (DN (SW 179 1 0 0 0 [6,3,4])))) (DR 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 55 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 8365 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8190 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 51 1 0 0 0 [3,6])) (DG 1 1))) (DR 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 179 2 0 0 0 [4,6,5])) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (SB (SW 55 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DN (SW 8189 0 2 1 0 [0,2,1,7,8,3,4,6,5])))) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 54 2 0 0 0 [5,6])))) (DR 0))))) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 55 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 8192 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8194 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 1477 0 2 0 0 [2,0,3,4,6,5])) (DN (SW 179 2 0 0 0 [3,6,5])))) (DR 0))))) (DF 1)) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5))
]
private theorem sl126_ok : checkNarSlice certNarTbl 8369 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 8194 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 1 1))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 51 1 0 0 0 [2,5])) (DG 1 1))) (DR 0))))) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 179 2 0 0 0 [3,6,5])) (DR 3))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1)) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 8193 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 54 2 0 0 0 [4,6])))) (DR 0))))) (DF 1)) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 5 0) (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DN (SW 5754 1 2 0 0 [3,5,6,4,7,8,0,1])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 206 1 0 0 0 [2,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5753 1 2 0 0 [2,4,5,3,6,8,7,1])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (SB (SW 206 1 0 0 0 [1,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1))
]
private theorem sl127_ok : checkNarSlice certNarTbl 8372 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5742 1 2 0 0 [2,4,5,3,6,8,0,1])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 51 1 0 0 0 [1,2])) (DG 4 1))) (DR 0))))) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 51 1 0 0 0 [2,5])) (DG 1 1))) (DR 6)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 51 2 0 0 0 [4,6])) (DR 3))) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8505 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8504 2 0 1 0 [7,8,0,3,1,2,4,6,5])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5871 1 0 2 0 [4,5,6,0,2,1,3,8])) (DN (SW 5872 1 0 2 0 [4,5,6,0,2,1,3,8])))))) (DG 1 0)))) (DF 3) (SB (SW 1846 0 1 0 0 [7,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3)) (DF 2) (SB (SW 1506 0 2 0 0 [4,1,2,3,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1853 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 8376 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8506 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5871 1 0 2 0 [4,5,6,0,2,1,3,7])) (DG 8 0))))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3)) (DF 2) (SB (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1520 1 2 0 0 [2,0,3,1,6,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8507 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8517 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0))))) (DG 1 0)))) (DF 2) (SB (SW 1507 0 2 0 0 [4,1,2,3,7,6])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 207 0 0 0 0 [0,6,1,3])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1520 1 2 0 0 [2,0,3,1,6,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8508 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1854 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1519 2 0 0 0 [5,4,6,0,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1850 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 8378 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 8509 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1545 1 2 0 0 [0,3,2,4,1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8514 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1854 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1521 0 2 0 0 [0,1,2,3,5,4])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1851 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8500 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 2 0 0 0 [4,5])) (DF 2)) (DF 3) (SB (SW 1519 1 0 0 0 [4,6,5,0,1,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1852 1 2 0 0 [2,0,3,4,1,5,6])) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 8381 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8510 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5877 0 2 1 0 [0,1,3,2,8,4,5,6])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1849 2 0 0 0 [5,7,0,4,3,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [5,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8511 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5877 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1526 0 2 0 0 [0,1,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8512 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 8519 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))))) (DG 1 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2)) (DF 3) (SB (SW 207 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 8384 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8513 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 7 1) (BP 2 (DN (SW 8520 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1))))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 3) (SB (SW 207 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8515 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [5,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 8516 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,5])) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 8387 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8503 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 207 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5873 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)) (DF 3) (SB (SW 207 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,6,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6578 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0))) (DG 1 0)))) (DF 5) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 1519 2 0 0 0 [4,3,6,0,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1519 1 2 0 0 [1,0,2,4,6,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8518 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 53 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 8390 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5875 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 207 0 0 0 0 [0,6,1,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 1114 1 2 0 0 [4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 53 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1521 0 2 0 0 [0,1,2,3,5,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1855 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 3 1)) (BP 2 (DN (SW 5876 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1114 1 2 0 0 [3,4,5,6,8])) (DG 5 1))) (DG 2 1))) (DG 1 0)))) (DF 5) (SB (SW 53 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 1106 0 2 0 0 [0,1,2,4,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 8394 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1114 2 1 0 0 [5,8,7,3,4])) (DR 5))) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 53 2 0 0 0 [3,5])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0)) (DF 5) (SB (SW 1851 0 1 0 0 [0,5,1,2,3,6,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1114 1 2 0 0 [2,4,5,6,8])) (DG 5 1))) (DR 2))) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,1])) (DF 0)) (DF 5) (SB (SW 53 1 0 0 0 [2,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 1852 0 2 0 0 [0,2,1,4,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 8495 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 8497 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8498 2 1 0 0 [5,8,7,6,3,4,0,2,1])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5869 2 0 1 0 [5,8,6,7,0,2,1,4])) (DG 2 1)))))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 53 2 0 0 0 [4,6])) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0)) (DF 2) (SB (SW 1853 0 1 0 0 [0,5,2,1,3,6,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl135_ok : checkNarSlice certNarTbl 8398 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3404 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3455 2 0 1 0 [7,8,2,1,5,4])) (DG 2 1)))))))) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 53 2 0 0 0 [5,7])) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [5,6])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3404 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3455 2 0 1 0 [6,7,2,1,5,4])) (DG 2 1)))))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0)) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl136_ok : checkNarSlice certNarTbl 8401 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1))) (DG 4 0)))))) (DF 2) (SB (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,4,1,7,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,6,7])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3404 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1))) (DG 4 0)))))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0)) (DF 2) (SB (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 8496 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DG 2 1))) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8499 2 1 0 0 [5,8,7,6,4,3,0,2,1])) (DG 2 1))) (DG 3 0)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 53 2 0 0 0 [4,6])) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0)) (DF 2) (SB (SW 1520 0 1 0 0 [0,5,2,6,3,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl137_ok : checkNarSlice certNarTbl 8403 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 5862 1 0 2 0 [3,5,4,6,0,1,2,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5868 1 2 0 0 [3,5,6,4,8,0,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 53 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0)) (DF 1) (SB (SW 179 2 0 0 0 [4,6,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3403 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3450 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 2) (SB (SW 53 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 53 2 0 0 0 [5,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3403 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3450 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0)) (DF 2) (SB (SW 1553 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl138_ok : checkNarSlice certNarTbl 8406 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3403 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3450 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1))) (DG 1 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0)) (DF 2) (SB (SW 179 1 0 0 0 [7,4,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 5861 1 0 2 0 [2,4,3,5,0,1,6,8])) (DG 8 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5865 1 2 0 0 [2,4,5,3,8,6,0,1])) (DG 8 0))) (DG 1 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (SB (SW 53 1 0 0 0 [2,5])) (DF 5)) (DF 1) (SB (SW 1520 0 2 0 0 [0,2,1,3,6,5])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (BP 2 (DN (SW 5864 1 0 2 0 [2,4,3,5,0,1,6,8])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5867 1 2 0 0 [2,4,5,3,8,6,0,1])) (DG 5 1))) (DG 1 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0)) (DF 5) (SB (SW 53 1 0 0 0 [2,5])) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 1) (SB (SW 179 2 0 0 0 [3,6,5])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl139_ok : checkNarSlice certNarTbl 8409 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 5211 2 1 0 0 [6,8,7,3,5,4,2,1])) (DR 6)) (BP 2 (DN (SW 5870 0 2 1 0 [0,1,6,7,8,3,4,5])) (DR 6))) (DR 3))) (DR 0)))) (DF 6) (SB (SW 1933 1 0 0 0 [3,7,5,4,6,0,2,1])) (DF 6) (DF 6) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1859 0 1 0 0 [0,6,1,2,7,4,5])) (DR 3))) (DR 0))))) (DF 6) (DF 6) (DF 6)) (DF 2) (SB (SW 71 0 0 0 0 [3,0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 71 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1114 0 2 0 0 [0,1,3,6,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 807 2 1 0 0 [1,1,5,2,3])) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5861 0 1 2 0 [0,1,2,3,4,5,7,8])) (DR 6))) (DR 4))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3)) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 8412 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1114 0 2 0 0 [0,1,3,6,8])) (DG 3 1))) (DG 5 0))) (DR 0)))) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 1529 2 1 0 0 [4,1,5,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 1114 0 2 0 0 [0,1,3,6,8])) (DG 3 1))))) (DR 0)))) (DF 0) (TR (D (BS 1 (DL 2) (BP 1 (DR 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 1848 1 2 0 0 [0,2,3,4,1,5,6])) (DR 1))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8502 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 1114 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1855 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 8415 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3361 1 2 0 0 [5,3,7,6,1,2])) (DG 8 0))) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 1545 1 2 0 0 [0,3,2,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 53 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3403 1 0 2 0 [3,5,1,2,8,7])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 53 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3403 1 0 2 0 [3,5,1,2,7,6])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 53 0 0 0 0 [0,1])) (DF 1))
]
private theorem sl142_ok : checkNarSlice certNarTbl 8419 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 3450 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1127 0 2 0 0 [3,1,2,4,7])) (DG 2 1))) (DR 0))))) (DF 1)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3432 1 0 2 0 [4,5,1,2,8,7])) (DG 2 1))))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 53 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3447 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 53 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl143_ok : checkNarSlice certNarTbl 8422 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3447 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 53 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3449 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 53 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3449 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 53 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl144_ok : checkNarSlice certNarTbl 8425 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 563 0 1 0 0 [0,1,2,5])) (DN (SW 245 2 0 0 0 [7,8,1])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 245 1 0 0 0 [4,5,1])) (DN (SW 245 1 0 0 0 [4,5,1])))))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 178 0 0 0 0 [0,7,3])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 178 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 563 0 1 0 0 [0,1,2,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 245 1 0 0 0 [4,5,1])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 149 0 0 0 0 [7,7,1])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 178 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 8428 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 764 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8637 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 5934 1 0 2 0 [3,5,4,6,0,1,2,8])))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 206 1 0 0 0 [2,0,3,4])) (DN (SW 206 1 0 0 0 [2,0,3,4])))) (DG 4 0))))) (DF 0)) (DF 2) (SB (SW 176 1 0 0 0 [7,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1124 1 0 0 0 [7,6,5,4,2])) (DF 2)) (DF 1) (SB (SW 1516 2 0 0 0 [4,6,0,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 764 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4456 1 2 0 0 [3,5,6,4,8,0,2])) (DG 8 0))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 176 1 0 0 0 [7,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1537 1 2 0 0 [0,4,5,1,6,7])) (DF 0)) (DF 1) (SB (SW 176 2 0 0 0 [4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl146_ok : checkNarSlice certNarTbl 8430 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4437 2 1 0 0 [5,8,7,6,3,4,0])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4443 2 0 1 0 [5,8,6,7,0,2,1])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 355 2 0 0 0 [3,5,1])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 2 0 0 0 [1,1,4,7])) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 764 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 8374 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 206 1 0 0 0 [2,0,3,4])) (DR 1))) (DG 4 0))))) (DF 0)) (DF 2) (SB (SW 1124 1 0 0 0 [7,6,5,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl147_ok : checkNarSlice certNarTbl 8432 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 764 1 0 0 0 [2,4,3,1])) (DG 7 0))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8636 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 5934 1 2 0 0 [2,4,5,3,6,8,7,1])))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 206 1 0 0 0 [1,0,2,3])) (DN (SW 206 1 0 0 0 [1,0,2,3])))) (DG 3 0))))) (DF 0)) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 5) (DF 7) (DF 5) (SB (SW 1544 0 1 0 0 [6,1,7,3,5,4])) (DF 5)) (DF 1) (SB (SW 1841 2 0 0 0 [3,4,6,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 764 1 0 0 0 [2,4,3,1])) (DG 6 0))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5817 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 206 1 0 0 0 [1,0,2,3])) (DG 7 0))) (DG 3 0))))) (DF 0)) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 1) (SB (SW 176 2 0 0 0 [3,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1))
]
private theorem sl148_ok : checkNarSlice certNarTbl 8434 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DG 7 0))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 5818 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 6 0)) (BP 2 (DG 4 1) (DN (SW 206 1 0 0 0 [1,0,2,3])))) (DG 3 0))))) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DG 6 0))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 4461 1 2 0 0 [2,4,5,3,8,6,0])))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 5 0)) (BP 2 (DG 4 1) (DN (SW 206 1 0 0 0 [1,0,2,3])))) (DG 3 0))))) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 764 1 0 0 0 [2,4,3,1])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8375 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (BP 2 (DN (SW 206 1 0 0 0 [1,0,2,3])) (DG 4 1))) (DG 3 0))))) (DF 0)) (DF 5) (SB (SW 1544 0 1 0 0 [6,1,7,3,5,4])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1))
]
private theorem sl149_ok : checkNarSlice certNarTbl 8436 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5790 1 2 0 0 [3,5,6,4,7,8,0,1])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 355 1 0 0 0 [7,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 1 0 0 0 [0,0,2,4])) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4437 1 2 0 0 [2,4,5,3,6,8,0])) (DN (SW 4443 1 2 0 0 [2,4,5,3,6,8,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 1 0 0 0 [0,0,1,3])) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 706 0 1 0 0 [6,1,7,4])) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5789 1 2 0 0 [2,4,5,3,6,8,7,1])) (DG 5 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 1 0 0 0 [0,0,1,3])) (DF 0)) (DF 5) (SB (SW 706 0 1 0 0 [6,1,7,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl150_ok : checkNarSlice certNarTbl 8439 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7172 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7647 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 169 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2852 0 1 2 0 [0,1,2,3,5,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0))))) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 91 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 91 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)) (SB (SW 1263 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7172 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7647 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 777 1 2 0 0 [0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 8442 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 1576 2 1 0 0 [3,6,4,5,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4463 1 2 0 0 [4,6,5,8,2,3,1])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8525 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5790 0 2 1 0 [0,1,3,2,7,8,4,5])) (DG 3 1)))))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1492 1 2 0 0 [0,2,3,4,1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 1534 1 0 0 0 [4,6,5,7,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1564 0 2 0 0 [4,2,1,3,5,7])) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [6,8,7,1,2,5])) (DG 5 1)) (DG 5 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4393 0 1 2 0 [0,1,2,4,5,6,8])) (DG 5 1)) (DG 5 0))))))) (SB (SW 42 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (SB (SW 159 2 0 0 0 [3,4,6])) (DF 2) (DF 1))
]
private theorem sl152_ok : checkNarSlice certNarTbl 8445 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 3202 2 0 1 0 [5,8,6,1,2,4]))) (DG 4 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 5) (DN (SW 4395 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 4 0))))))) (SB (SW 42 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 2) (DF 1)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [5,8,6,1,2,4])) (DG 4 1)) (DG 4 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4395 0 1 2 0 [0,1,2,4,5,7,8])) (DG 4 1)) (DG 4 0))))))) (SB (SW 42 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 2) (DF 1)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 3268 2 0 1 0 [5,8,6,7,1,4]))) (DG 4 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 5) (DN (SW 4396 0 1 2 0 [0,1,3,4,5,7,8]))) (DG 4 0))))))) (SB (SW 168 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 3) (DF 1))
]
private theorem sl153_ok : checkNarSlice certNarTbl 8448 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 3268 2 0 1 0 [5,8,6,7,1,4])) (DG 4 1)) (DG 4 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,3,4,5,7,8])) (DG 4 1)) (DG 4 0))))))) (SB (SW 168 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 8354 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 8354 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 3463 0 1 2 0 [1,2,3,5,6,7]))))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl154_ok : checkNarSlice certNarTbl 8451 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [6,8,7,1,2,5])) (DG 5 1)) (DG 5 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4393 0 1 2 0 [0,1,2,4,5,6,8])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 3206 0 1 2 0 [0,1,2,4,5,8])) (DG 5 1)) (DG 5 0))))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (SB (SW 159 2 0 0 0 [3,4,6])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 3202 2 0 1 0 [5,8,6,1,2,4]))) (DG 4 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4395 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 4 0)) (BS 2 (BP 2 (DR 5) (DN (SW 3207 0 1 2 0 [0,1,2,5,7,8]))) (DG 4 0))))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [5,8,6,1,2,4])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4395 0 1 2 0 [0,1,2,4,5,7,8])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 3207 0 1 2 0 [0,1,2,5,7,8])) (DG 4 1)) (DG 4 0))))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl155_ok : checkNarSlice certNarTbl 8455 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 3268 2 0 1 0 [5,8,6,7,1,4]))) (DG 4 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4396 0 1 2 0 [0,1,3,4,5,7,8]))) (DG 4 0)) (BS 2 (BP 2 (DR 5) (DN (SW 3208 0 1 2 0 [0,1,3,5,7,8]))) (DG 4 0))))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [3,4,7])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3268 2 0 1 0 [5,8,6,7,1,4])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,3,4,5,7,8])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 3208 0 1 2 0 [0,1,3,5,7,8])) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 159 2 0 0 0 [3,4,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 7) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 8354 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl156_ok : checkNarSlice certNarTbl 8458 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 0 2 1 0 [2,3,5])) (DG 2 1)) (BP 2 (DN (SW 2240 0 2 1 0 [2,7,3,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7366 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 4454 2 1 0 0 [6,8,7,5,4,3,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2240 2 0 1 0 [7,2,5,3])) (DG 2 1)) (BP 2 (DN (SW 2073 0 2 1 0 [2,1,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4454 0 1 2 0 [0,1,2,3,4,5,8])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,3,5,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1605 1 0 0 0 [7,7,5,3,6,1,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1605 1 2 0 0 [0,0,2,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 33 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 1) (DF 1))
]
private theorem sl157_ok : checkNarSlice certNarTbl 8461 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2354 2 1 0 0 [6,8,4,3,1])) (DG 2 1)) (BP 2 (DN (SW 2512 2 1 0 0 [6,8,7,4,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 651 0 1 0 0 [0,1,3,4])) (DG 2 1)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,3,4])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2512 0 1 2 0 [0,1,2,4,5])) (DG 2 1)) (BP 2 (DN (SW 4400 0 2 1 0 [0,2,1,8,3,5,4])) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 651 2 1 0 0 [6,8,5,4])) (DG 2 1)) (BP 2 (DN (SW 2519 0 1 2 0 [0,1,2,4,8])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (SB (SW 1550 1 0 0 0 [7,5,4,3,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 661 1 0 0 0 [7,4,3,1])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 132 1 0 0 0 [0,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 773 0 2 0 0 [3,1,2,4])) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 4) (DF 1))
]
private theorem sl158_ok : checkNarSlice certNarTbl 8462 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5219 0 2 1 0 [0,2,1,7,8,3,5,4])) (DG 2 1)) (BP 2 (DN (SW 2512 2 1 0 0 [6,8,7,4,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 651 0 1 0 0 [0,1,3,4])) (DG 2 1)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,3,4])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2512 0 1 2 0 [0,1,2,4,5])) (DG 2 1)) (BP 2 (DN (SW 3410 1 0 2 0 [3,5,1,2,8,7])) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 651 2 1 0 0 [6,8,5,4])) (DG 2 1)) (BP 2 (DN (SW 2519 0 1 2 0 [0,1,2,4,8])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (SB (SW 1553 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1583 1 0 0 0 [7,5,3,6,1,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1583 1 2 0 0 [0,2,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 773 0 2 0 0 [3,1,2,4])) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 4) (DF 1))
]
private theorem sl159_ok : checkNarSlice certNarTbl 8463 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5219 0 2 1 0 [0,2,1,7,8,3,5,4])) (DG 2 1)) (BP 2 (DN (SW 2512 2 1 0 0 [6,8,7,4,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 651 0 1 0 0 [0,1,3,4])) (DG 2 1)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,3,4])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2512 0 1 2 0 [0,1,2,4,5])) (DG 2 1)) (BP 2 (DN (SW 4400 0 2 1 0 [0,2,1,8,3,5,4])) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 651 2 1 0 0 [6,8,5,4])) (DG 2 1)) (BP 2 (DN (SW 2519 0 1 2 0 [0,1,2,4,8])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (SB (SW 1553 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1583 1 0 0 0 [7,5,3,6,1,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1553 1 2 0 0 [0,2,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1583 1 2 0 0 [0,2,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 773 0 2 0 0 [3,1,2,4])) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 4) (DF 1))
]
private theorem sl160_ok : checkNarSlice certNarTbl 8464 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,8])) (DG 2 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DG 2 1)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,8])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DG 8 0)) (BP 2 (DN (SW 5917 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 8 0))) (DG 5 0))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 50 2 0 0 0 [4,6])) (DR 4))) (DR 0))))) (DF 1) (DF 5) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 175 1 0 0 0 [7,3,5])) (DF 2) (DF 8) (DF 2)) (DF 0) (SB (SW 1547 1 2 0 0 [0,3,4,5,1,6])) (DF 0) (DF 0) (SB (SW 1537 1 2 0 0 [0,4,5,1,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 8465 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 7 0)) (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 7 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,3,4])) (DG 8 0))) (DG 4 0))) (DG 1 0)))) (DF 5) (SB (SW 175 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (SB (SW 175 0 0 0 0 [6,0,1])) (DF 5) (DF 8) (DF 5)) (DF 2) (SB (SW 175 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (SB (SW 175 2 0 0 0 [3,4,6])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 175 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,1,2])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 401 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 1117 1 0 0 0 [4,5,0,2,1])) (DG 3 1))))) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 66 0 0 0 0 [1,2])) (DG 3 1))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1548 0 1 0 0 [7,3,1,2,8,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 8466 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 401 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4459 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 1125 0 1 0 0 [7,3,1,2,4])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 3 1) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 744 1 0 0 0 [2,4,3,1])) (DG 7 0))) (DG 3 0)))) (BP 0 (DG 1 0) (BS 1 (DG 3 1) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8272 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DG 8 0))) (DG 4 0)))))) (TR (D (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 1847 1 2 0 0 [0,2,1,3,4,6,5])) (DG 5 0))) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 401 2 0 0 0 [5,8,6])) (DG 6 0))) (DG 2 1)))) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1117 0 2 0 0 [0,1,5,6,8])) (DG 8 0))) (BS 2 (DG 4 0) (BP 2 (DN (SW 1117 0 2 0 0 [0,1,5,6,8])) (DG 8 0)))))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DN (SW 66 2 0 0 0 [6,4])) (DG 4 0))) (DR 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1548 2 0 0 0 [4,7,8,6,3,1])) (DF 2)) (DF 4) (SB (SW 202 0 0 0 0 [5,5,0,1])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 8) (DF 4))
]
private theorem sl163_ok : checkNarSlice certNarTbl 8468 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 401 2 0 0 0 [5,8,6])) (DG 6 0))) (DG 2 1)))) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1117 0 2 0 0 [0,1,5,6,8])) (DG 8 0))) (DG 2 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DN (SW 66 2 0 0 0 [6,4])) (DG 4 0))) (DR 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (SB (SW 1548 2 0 0 0 [4,7,8,6,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 8) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 3 1) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 401 1 0 0 0 [2,4,3])) (DG 7 0))) (DG 3 0)))) (BP 0 (DG 1 0) (BS 1 (DG 3 1) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 1118 1 2 0 0 [2,4,5,6,8])) (DG 8 0))) (DG 4 0)))))) (TR (D (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 66 1 0 0 0 [2,1])) (DG 5 0))) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 5) (SB (SW 202 0 0 0 0 [6,6,0,1])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 8) (DF 5)) (DF 3) (SB (SW 175 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2))
]
private theorem sl164_ok : checkNarSlice certNarTbl 8471 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DN (SW 662 0 1 0 0 [0,1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2372 0 2 1 0 [0,1,3,5,6])) (DG 3 1)) (BP 2 (DN (SW 5468 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,8])) (DN (SW 764 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 8632 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8636 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8637 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5934 0 1 2 0 [0,1,2,3,4,5,6,8])))))) (DG 1 0)))) (DF 1) (SB (SW 1840 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1091 1 2 0 0 [0,3,4,1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (SB (SW 1858 1 0 0 0 [4,6,5,7,2,3,1])) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (SB (SW 1547 0 2 0 0 [4,2,1,3,5,7])) (DF 2))
]
private theorem sl165_ok : checkNarSlice certNarTbl 8473 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 5926 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4456 0 2 1 0 [0,1,3,2,8,4,6])) (DG 8 0))))) (DG 1 0)))) (DF 1) (SB (SW 176 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 2 0 0 0 [1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (SB (SW 1547 0 2 0 0 [4,2,1,3,5,6])) (DF 2))
]
private theorem sl166_ok : checkNarSlice certNarTbl 8474 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 7 0)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 8 0)) (BP 2 (DN (SW 5927 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 5817 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 8 0))))) (DG 1 0)))) (DF 1) (SB (SW 176 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 2 0 0 0 [1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (SB (SW 1866 0 2 0 0 [4,2,1,3,5,6,7])) (DF 2)) (DF 3) (SB (SW 176 0 0 0 0 [6,3,1])) (DF 3) (DF 3) (SB (SW 175 0 0 0 0 [6,0,1])) (DF 3) (DF 8) (DF 3))
]
private theorem sl167_ok : checkNarSlice certNarTbl 8475 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,8])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1533 0 1 0 0 [0,3,1,2,6,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 0 0 0 0 [1,3])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 175 2 0 0 0 [4,5,6])) (DF 2) (DF 2) (SB (SW 175 2 0 0 0 [4,5,6])) (DF 2) (DF 5) (DF 2)) (DF 1) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 8476 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 6 1)) (BP 2 (DN (SW 3257 0 2 1 0 [0,1,3,2,7,8])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DN (SW 764 0 2 0 0 [0,1,3,7]))) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DN (SW 1118 0 1 0 0 [0,1,2,4,5])))) (DG 5 0))) (DG 1 0)))) (DF 2) (SB (SW 1102 2 0 0 0 [4,6,5,2,1])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 66 0 0 0 0 [1,2])) (DR 4))) (DG 1 0))))) (DF 2) (DF 5) (DF 2)) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (SB (SW 1865 0 1 0 0 [7,3,1,2,8,6,5])) (DF 3)) (DF 1) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 8477 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 3255 0 1 2 0 [0,1,2,3,5,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)))) (DF 1) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl170_ok : checkNarSlice certNarTbl 8478 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 3 1)) (BP 2 (DG 6 1) (DG 3 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 764 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1832 0 1 0 0 [7,0,1,2,8,4,5])) (DF 3)) (DF 2) (SB (SW 771 2 0 0 0 [4,5,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 1) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 401 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 5819 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4460 0 2 1 0 [0,1,3,2,8,4,6])))))) (DG 1 0)))) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,7])) (DF 2)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 8479 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 401 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 5928 0 1 2 0 [0,1,2,3,4,5,6,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4460 0 2 1 0 [0,1,3,2,7,4,6])))))) (DG 1 0)))) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,6])) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DG 8 0))) (BS 2 (DG 8 1) (BP 2 (DG 3 1) (DG 8 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 401 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 5819 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 8 1) (BP 2 (DG 3 1) (DN (SW 5818 1 0 2 0 [4,5,0,2,1,3,6,7])))))) (DG 1 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,6])) (DF 2)) (SB (SW 175 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 8481 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 401 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 5929 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DN (SW 4461 0 2 1 0 [0,1,3,2,8,7,4])))))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (SB (SW 1125 0 2 0 0 [4,2,1,3,5])) (DF 2)) (SB (SW 175 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 401 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 4401 0 1 2 0 [0,1,2,3,5,7,8])))) (DG 5 0))) (DG 1 0)))) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl173_ok : checkNarSlice certNarTbl 8483 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 401 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 3214 0 1 2 0 [0,1,2,3,5,8])))) (DG 5 0))) (DG 1 0)))) (SB (SW 175 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 8485 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DN (SW 662 0 1 0 0 [0,1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 661 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 5467 0 2 1 0 [0,1,3,2,8,4,5,6])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 3 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 763 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 8635 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8374 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 1858 1 0 0 0 [4,6,5,7,2,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 132 0 0 0 0 [0,7,1])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 8) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1492 1 2 0 0 [0,2,3,4,1,6])) (DR 1))) (DR 0)))) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,3])) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (SB (SW 1549 0 2 0 0 [4,2,1,3,5,7])) (DF 2))
]
private theorem sl175_ok : checkNarSlice certNarTbl 8486 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 3 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 3 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 763 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 5930 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 1866 0 1 0 0 [7,3,1,2,4,6,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 132 0 0 0 0 [0,7,1])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 8) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0)))) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,3])) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl176_ok : checkNarSlice certNarTbl 8487 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 7 0)) (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 7 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,3,4])) (DG 8 0))) (DG 4 0))) (DG 1 0)))) (DF 5) (SB (SW 175 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (SB (SW 175 0 0 0 0 [6,0,1])) (DF 5) (DF 8) (DF 5)) (DF 2) (SB (SW 175 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (SB (SW 175 2 0 0 0 [3,4,6])) (DF 2) (DF 4) (DF 2)) (DF 1) (SB (SW 175 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,1,2])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 5820 0 1 2 0 [0,1,2,3,4,5,7,8])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 8488 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 401 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 5821 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 1125 0 1 0 0 [7,3,1,2,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 401 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4459 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 1125 0 1 0 0 [7,3,1,2,4])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 7 0) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 8304 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (BP 2 (DN (SW 53 2 0 0 0 [5,6])) (DG 4 1))) (DG 3 0))))) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (DL 6) (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1845 1 0 0 0 [2,7,4,5,3,0,6])) (DG 4 0))) (DR 6)))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0))) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl178_ok : checkNarSlice certNarTbl 8490 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DG 7 0))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 8290 1 0 2 0 [2,4,3,5,0,1,6,8,7])))) (DG 4 0)))))) (DF 7) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 8376 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4462 1 2 0 0 [4,6,5,8,2,3,1])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8524 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4437 0 1 2 0 [0,1,2,3,4,5,7])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4437 0 2 1 0 [0,1,3,2,7,8,4])) (DN (SW 4443 0 1 2 0 [0,1,2,3,4,5,6]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 762 1 0 0 0 [4,6,5,1])) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 160 0 0 0 0 [7,7,1])) (DG 6 0))))))) (DF 3)) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1091 1 2 0 0 [0,3,4,1,6])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,3])) (DR 0))))) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1555 2 0 0 0 [5,7,4,3,2,1])) (DF 2))
]
private theorem sl179_ok : checkNarSlice certNarTbl 8493 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 288 0 2 0 0 [0,3,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5880 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5886 0 2 1 0 [0,1,3,2,7,8,4,6])) (DG 8 0)))))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 2 0 0 0 [1,6])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1555 2 0 0 0 [5,6,4,3,2,1])) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4463 1 2 0 0 [4,6,5,8,2,3,1])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8525 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5891 0 2 1 0 [0,1,3,2,7,8,4,5])) (DG 3 1)))))))) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 762 1 0 0 0 [4,6,5,1])) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 160 0 0 0 0 [7,7,1])) (DG 6 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1492 1 2 0 0 [0,2,3,4,1,6])) (DR 1))) (DR 0)))) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,3])) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1564 0 2 0 0 [4,2,1,3,5,7])) (DF 2))
]
private theorem sl180_ok : checkNarSlice certNarTbl 8496 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4464 2 1 0 0 [6,8,7,5,3,2,1])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5885 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5891 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)))))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,6,5])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 356 0 2 0 0 [4,3,7])) (DF 2)) (DF 3) (SB (SW 1555 1 0 0 0 [7,5,6,2,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 288 0 1 0 0 [0,2,5])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5885 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 3 1))) (DG 5 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (SB (SW 1555 1 0 0 0 [7,4,6,2,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2))
]
private theorem sl181_ok : checkNarSlice certNarTbl 8498 sl181 = true := rfl

theorem nar_part16_ok : ∀ i, 8000 ≤ i → i < 8500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 8271
  · 
    by_cases h1 : i < 8136
    · 
      by_cases h2 : i < 8071
      · 
        by_cases h3 : i < 8038
        · 
          by_cases h4 : i < 8016
          · 
            by_cases h5 : i < 8006
            · 
              by_cases h6 : i < 8003
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 8003; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 8006; omega)
            · 
              by_cases h7 : i < 8008
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 8008; omega)
              · 
                by_cases h8 : i < 8011
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 8011; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 8016; omega)
          · 
            by_cases h9 : i < 8028
            · 
              by_cases h10 : i < 8020
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 8020; omega)
              · 
                by_cases h11 : i < 8023
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 8023; omega)
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 8028; omega)
            · 
              by_cases h12 : i < 8032
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 8032; omega)
              · 
                by_cases h13 : i < 8035
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 8035; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 8038; omega)
        · 
          by_cases h14 : i < 8057
          · 
            by_cases h15 : i < 8047
            · 
              by_cases h16 : i < 8043
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 8043; omega)
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 8047; omega)
            · 
              by_cases h17 : i < 8051
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 8051; omega)
              · 
                by_cases h18 : i < 8054
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 8054; omega)
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 8057; omega)
          · 
            by_cases h19 : i < 8065
            · 
              by_cases h20 : i < 8060
              · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 8060; omega)
              · 
                by_cases h21 : i < 8063
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 8063; omega)
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 8065; omega)
            · 
              by_cases h22 : i < 8067
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 8067; omega)
              · 
                by_cases h23 : i < 8069
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 8069; omega)
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 8071; omega)
      · 
        by_cases h24 : i < 8102
        · 
          by_cases h25 : i < 8083
          · 
            by_cases h26 : i < 8075
            · 
              by_cases h27 : i < 8073
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 8073; omega)
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 8075; omega)
            · 
              by_cases h28 : i < 8077
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 8077; omega)
              · 
                by_cases h29 : i < 8079
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 8079; omega)
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 8083; omega)
          · 
            by_cases h30 : i < 8091
            · 
              by_cases h31 : i < 8085
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 8085; omega)
              · 
                by_cases h32 : i < 8087
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 8087; omega)
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 8091; omega)
            · 
              by_cases h33 : i < 8095
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 8095; omega)
              · 
                by_cases h34 : i < 8099
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 8099; omega)
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 8102; omega)
        · 
          by_cases h35 : i < 8122
          · 
            by_cases h36 : i < 8114
            · 
              by_cases h37 : i < 8107
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 8107; omega)
              · 
                by_cases h38 : i < 8112
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 8112; omega)
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 8114; omega)
            · 
              by_cases h39 : i < 8118
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 8118; omega)
              · 
                by_cases h40 : i < 8120
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 8120; omega)
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 8122; omega)
          · 
            by_cases h41 : i < 8128
            · 
              by_cases h42 : i < 8124
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 8124; omega)
              · 
                by_cases h43 : i < 8126
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 8126; omega)
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 8128; omega)
            · 
              by_cases h44 : i < 8130
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 8130; omega)
              · 
                by_cases h45 : i < 8132
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 8132; omega)
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 8136; omega)
    · 
      by_cases h46 : i < 8213
      · 
        by_cases h47 : i < 8165
        · 
          by_cases h48 : i < 8153
          · 
            by_cases h49 : i < 8144
            · 
              by_cases h50 : i < 8141
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 8141; omega)
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 8144; omega)
            · 
              by_cases h51 : i < 8147
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 8147; omega)
              · 
                by_cases h52 : i < 8150
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 8150; omega)
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 8153; omega)
          · 
            by_cases h53 : i < 8160
            · 
              by_cases h54 : i < 8156
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 8156; omega)
              · 
                by_cases h55 : i < 8158
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 8158; omega)
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 8160; omega)
            · 
              by_cases h56 : i < 8162
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 8162; omega)
              · 
                by_cases h57 : i < 8164
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 8164; omega)
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 8165; omega)
        · 
          by_cases h58 : i < 8187
          · 
            by_cases h59 : i < 8175
            · 
              by_cases h60 : i < 8167
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 8167; omega)
              · 
                by_cases h61 : i < 8170
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 8170; omega)
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 8175; omega)
            · 
              by_cases h62 : i < 8179
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 8179; omega)
              · 
                by_cases h63 : i < 8183
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 8183; omega)
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 8187; omega)
          · 
            by_cases h64 : i < 8200
            · 
              by_cases h65 : i < 8191
              · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 8191; omega)
              · 
                by_cases h66 : i < 8195
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 8195; omega)
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 8200; omega)
            · 
              by_cases h67 : i < 8204
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 8204; omega)
              · 
                by_cases h68 : i < 8209
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 8209; omega)
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 8213; omega)
      · 
        by_cases h69 : i < 8245
        · 
          by_cases h70 : i < 8229
          · 
            by_cases h71 : i < 8219
            · 
              by_cases h72 : i < 8216
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 8216; omega)
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 8219; omega)
            · 
              by_cases h73 : i < 8222
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 8222; omega)
              · 
                by_cases h74 : i < 8226
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 8226; omega)
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 8229; omega)
          · 
            by_cases h75 : i < 8237
            · 
              by_cases h76 : i < 8232
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 8232; omega)
              · 
                by_cases h77 : i < 8234
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 8234; omega)
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 8237; omega)
            · 
              by_cases h78 : i < 8239
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 8239; omega)
              · 
                by_cases h79 : i < 8242
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 8242; omega)
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 8245; omega)
        · 
          by_cases h80 : i < 8263
          · 
            by_cases h81 : i < 8256
            · 
              by_cases h82 : i < 8248
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 8248; omega)
              · 
                by_cases h83 : i < 8252
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 8252; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 8256; omega)
            · 
              by_cases h84 : i < 8259
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 8259; omega)
              · 
                by_cases h85 : i < 8261
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 8261; omega)
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 8263; omega)
          · 
            by_cases h86 : i < 8268
            · 
              by_cases h87 : i < 8264
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 8264; omega)
              · 
                by_cases h88 : i < 8266
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 8266; omega)
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 8268; omega)
            · 
              by_cases h89 : i < 8269
              · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 8269; omega)
              · 
                by_cases h90 : i < 8270
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 8270; omega)
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 8271; omega)
  · 
    by_cases h91 : i < 8401
    · 
      by_cases h92 : i < 8330
      · 
        by_cases h93 : i < 8294
        · 
          by_cases h94 : i < 8282
          · 
            by_cases h95 : i < 8275
            · 
              by_cases h96 : i < 8273
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 8273; omega)
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 8275; omega)
            · 
              by_cases h97 : i < 8277
              · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 8277; omega)
              · 
                by_cases h98 : i < 8280
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 8280; omega)
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 8282; omega)
          · 
            by_cases h99 : i < 8288
            · 
              by_cases h100 : i < 8284
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 8284; omega)
              · 
                by_cases h101 : i < 8286
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 8286; omega)
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 8288; omega)
            · 
              by_cases h102 : i < 8290
              · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 8290; omega)
              · 
                by_cases h103 : i < 8292
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 8292; omega)
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 8294; omega)
        · 
          by_cases h104 : i < 8308
          · 
            by_cases h105 : i < 8299
            · 
              by_cases h106 : i < 8297
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 8297; omega)
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 8299; omega)
            · 
              by_cases h107 : i < 8301
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 8301; omega)
              · 
                by_cases h108 : i < 8304
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 8304; omega)
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 8308; omega)
          · 
            by_cases h109 : i < 8319
            · 
              by_cases h110 : i < 8312
              · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 8312; omega)
              · 
                by_cases h111 : i < 8316
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 8316; omega)
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 8319; omega)
            · 
              by_cases h112 : i < 8323
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 8323; omega)
              · 
                by_cases h113 : i < 8327
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 8327; omega)
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 8330; omega)
      · 
        by_cases h114 : i < 8361
        · 
          by_cases h115 : i < 8342
          · 
            by_cases h116 : i < 8334
            · 
              by_cases h117 : i < 8333
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 8333; omega)
              · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 8334; omega)
            · 
              by_cases h118 : i < 8336
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 8336; omega)
              · 
                by_cases h119 : i < 8339
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 8339; omega)
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 8342; omega)
          · 
            by_cases h120 : i < 8349
            · 
              by_cases h121 : i < 8345
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 8345; omega)
              · 
                by_cases h122 : i < 8347
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 8347; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 8349; omega)
            · 
              by_cases h123 : i < 8352
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 8352; omega)
              · 
                by_cases h124 : i < 8356
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 8356; omega)
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 8361; omega)
        · 
          by_cases h125 : i < 8381
          · 
            by_cases h126 : i < 8372
            · 
              by_cases h127 : i < 8365
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 8365; omega)
              · 
                by_cases h128 : i < 8369
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 8369; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 8372; omega)
            · 
              by_cases h129 : i < 8376
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 8376; omega)
              · 
                by_cases h130 : i < 8378
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 8378; omega)
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 8381; omega)
          · 
            by_cases h131 : i < 8390
            · 
              by_cases h132 : i < 8384
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 8384; omega)
              · 
                by_cases h133 : i < 8387
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 8387; omega)
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 8390; omega)
            · 
              by_cases h134 : i < 8394
              · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 8394; omega)
              · 
                by_cases h135 : i < 8398
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 8398; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 8401; omega)
    · 
      by_cases h136 : i < 8463
      · 
        by_cases h137 : i < 8432
        · 
          by_cases h138 : i < 8415
          · 
            by_cases h139 : i < 8406
            · 
              by_cases h140 : i < 8403
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 8403; omega)
              · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 8406; omega)
            · 
              by_cases h141 : i < 8409
              · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 8409; omega)
              · 
                by_cases h142 : i < 8412
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 8412; omega)
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 8415; omega)
          · 
            by_cases h143 : i < 8425
            · 
              by_cases h144 : i < 8419
              · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 8419; omega)
              · 
                by_cases h145 : i < 8422
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 8422; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 8425; omega)
            · 
              by_cases h146 : i < 8428
              · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 8428; omega)
              · 
                by_cases h147 : i < 8430
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 8430; omega)
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 8432; omega)
        · 
          by_cases h148 : i < 8448
          · 
            by_cases h149 : i < 8439
            · 
              by_cases h150 : i < 8434
              · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 8434; omega)
              · 
                by_cases h151 : i < 8436
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 8436; omega)
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 8439; omega)
            · 
              by_cases h152 : i < 8442
              · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 8442; omega)
              · 
                by_cases h153 : i < 8445
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 8445; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 8448; omega)
          · 
            by_cases h154 : i < 8458
            · 
              by_cases h155 : i < 8451
              · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 8451; omega)
              · 
                by_cases h156 : i < 8455
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 8455; omega)
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 8458; omega)
            · 
              by_cases h157 : i < 8461
              · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 8461; omega)
              · 
                by_cases h158 : i < 8462
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 8462; omega)
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 8463; omega)
      · 
        by_cases h159 : i < 8478
        · 
          by_cases h160 : i < 8471
          · 
            by_cases h161 : i < 8465
            · 
              by_cases h162 : i < 8464
              · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 8464; omega)
              · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 8465; omega)
            · 
              by_cases h163 : i < 8466
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 8466; omega)
              · 
                by_cases h164 : i < 8468
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 8468; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 8471; omega)
          · 
            by_cases h165 : i < 8475
            · 
              by_cases h166 : i < 8473
              · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 8473; omega)
              · 
                by_cases h167 : i < 8474
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 8474; omega)
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 8475; omega)
            · 
              by_cases h168 : i < 8476
              · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 8476; omega)
              · 
                by_cases h169 : i < 8477
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 8477; omega)
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 8478; omega)
        · 
          by_cases h170 : i < 8487
          · 
            by_cases h171 : i < 8483
            · 
              by_cases h172 : i < 8479
              · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 8479; omega)
              · 
                by_cases h173 : i < 8481
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 8481; omega)
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 8483; omega)
            · 
              by_cases h174 : i < 8485
              · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 8485; omega)
              · 
                by_cases h175 : i < 8486
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 8486; omega)
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 8487; omega)
          · 
            by_cases h176 : i < 8493
            · 
              by_cases h177 : i < 8488
              · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 8488; omega)
              · 
                by_cases h178 : i < 8490
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 8490; omega)
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 8493; omega)
            · 
              by_cases h179 : i < 8496
              · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 8496; omega)
              · 
                by_cases h180 : i < 8498
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 8498; omega)
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 8500; omega)

end NarP16

end XYXAvoid
