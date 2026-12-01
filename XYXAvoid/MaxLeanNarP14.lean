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
# Shared Narayana Library Verification Part 14 (states 7000..7499)
-/

@[expose] public section

namespace XYXAvoid

section NarP14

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1310 0 1 0 0 [0,6,1,2,3,5]))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1310 2 0 0 0 [4,3,6,5,0,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1310 1 2 0 0 [1,0,2,3,4,5]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7674 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DR 5)) (DL 5))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 936 0 2 0 0 [0,1,2,3,5]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 934 1 2 0 0 [1,0,2,3,4]))) (DF 5) (DF 5) (SB (SW 1309 0 1 0 0 [0,5,1,2,3,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7674 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DR 6)) (DG 5 0)) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1052 1 2 0 0 [0,1,3,4,5]))) (DF 5) (DF 5) (SB (SW 934 0 1 0 0 [0,6,1,2,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (SB (SW 933 0 2 0 0 [0,2,1,4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl0_ok : checkNarSlice certNarTbl 7000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0))) (DR 3)))) (DL 0))) (DF 6) (DF 8) (DF 6) (DF 2) (DF 8) (DF 2) (SB (SW 209 1 0 0 0 [3,3,7,5,6])) (DF 6)) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,4])) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4792 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1)) (BP 2 (DN (SW 3370 2 0 1 0 [7,8,2,1,5,4])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 0 2 0 [4,5,1,2,8,7])) (DR 6)) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,8,7])) (DR 6))) (DR 3)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 2) (DF 6) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (SB (SW 181 1 0 0 0 [2,2,0,3])) (DF 0) (SB (SW 797 1 2 0 0 [2,0,3,4,1])) (DF 0) (DF 0) (SB (SW 1551 1 2 0 0 [0,3,4,1,7,6])))
]
private theorem sl1_ok : checkNarSlice certNarTbl 7003 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 5 1)) (BP 2 (DN (SW 3370 2 0 1 0 [6,7,2,1,5,4])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0))) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (SB (SW 38 2 0 0 0 [1,7])) (DF 0) (SB (SW 4 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 1551 1 2 0 0 [0,3,4,1,6,5]))) (DF 5) (DF 8) (DF 5) (DF 2) (DF 8) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6637 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1)) (DG 5 0)) (DR 3)) (DL 3))) (DL 0))) (DF 0) (DF 0) (SB (SW 1355 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 99 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 22 1 0 0 0 [0,2])) (DG 4 1)) (DG 4 0)) (DR 2)) (DL 2))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl2_ok : checkNarSlice certNarTbl 7005 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])))) (DR 3)))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (DF 8) (DF 2) (DF 6)) (DF 0) (DF 0) (SB (SW 24 2 0 0 0 [1,7])) (DF 0) (SB (SW 7 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 3370 2 0 1 0 [6,7,2,1,5,4])))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 3357 2 0 1 0 [6,7,2,1,5,4])))) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (SB (SW 24 2 0 0 0 [1,7])) (DF 0) (SB (SW 7 2 0 0 0 [1,7])) (DF 0) (DF 0) (SB (SW 1906 1 2 0 0 [0,0,3,4,1,1,6,5]))) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 2) (DF 2) (SB (SW 209 1 0 0 0 [3,3,7,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3))
]
private theorem sl3_ok : checkNarSlice certNarTbl 7007 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 0 2 1 0 [0,2,1,7,8,4,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 0 2 1 0 [0,2,1,6,7,4,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,3,4,1,6,5]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 4))
]
private theorem sl4_ok : checkNarSlice certNarTbl 7010 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0)) (DG 3 0)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DR 3)))) (DL 0))) (SB (SW 1321 0 1 0 0 [0,2,3,7,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 209 1 0 0 0 [3,3,7,5,6]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3563 0 2 1 0 [0,2,1,7,8,4,5]))) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [4,5,1,2,8,7]))) (DG 2 0)) (DR 3)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6])))
]
private theorem sl5_ok : checkNarSlice certNarTbl 7013 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3563 0 2 1 0 [0,2,1,6,7,4,5]))) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0)) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,3,4,1,6,5]))) (SB (SW 1290 0 1 0 0 [6,0,2,1,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4))
]
private theorem sl6_ok : checkNarSlice certNarTbl 7016 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6647 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 17 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 17 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3416 2 0 1 0 [7,8,2,1,5,4]))) (DL 6)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl7_ok : checkNarSlice certNarTbl 7019 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6390 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 4 1)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1119 1 2 0 0 [2,0,1,7,5]))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6390 2 0 1 0 [5,8,6,7,0,2,1,3,4])) (DG 4 1)) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6614 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1894 0 2 0 0 [3,3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2))
]
private theorem sl8_ok : checkNarSlice certNarTbl 7023 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3379 1 2 0 0 [5,4,8,7,1,2]))) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 589 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 589 2 0 0 0 [4,7,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1074 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 19 1 0 0 0 [2,0]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6389 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DR 7)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl9_ok : checkNarSlice certNarTbl 7027 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,7,8])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6389 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl10_ok : checkNarSlice certNarTbl 7030 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (SB (SW 1045 1 0 0 0 [3,7,6,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (SB (SW 1044 1 0 0 0 [3,7,5,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])))
]
private theorem sl11_ok : checkNarSlice certNarTbl 7033 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6391 1 0 2 0 [2,4,3,5,0,1,6,8,7])) (DR 6))) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 6391 1 0 2 0 [2,4,3,5,0,1,6,8,7])))) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6389 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DR 6)) (DG 5 0)) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl12_ok : checkNarSlice certNarTbl 7036 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7673 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 8 0)) (DG 5 0)) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 7673 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0)) (DR 2)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [2,7,5]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 6573 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 3546 1 0 2 0 [3,5,4,6,0,1,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 92 1 0 0 0 [2,0,4])) (DN (SW 92 1 0 0 0 [2,0,4]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 1)) (SB (SW 72 1 0 0 0 [7,6,5])) (DF 2) (DF 2) (DF 7) (SB (SW 883 1 0 0 0 [7,6,4,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1608 0 2 0 0 [3,0,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl13_ok : checkNarSlice certNarTbl 7040 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 6574 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DN (SW 92 1 0 0 0 [3,7,5]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 92 1 0 0 0 [2,0,4])) (DR 1)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 1)) (SB (SW 1609 0 2 0 0 [3,0,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DN (SW 849 1 2 0 0 [3,4,5,6,8]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 171 2 0 0 0 [3,4,6])) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 206 2 0 0 0 [5,1,6,7])) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (DF 8) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DN (SW 849 1 2 0 0 [3,4,5,6,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 160 2 0 0 0 [3,4,6])) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 151 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 8) (DF 2))
]
private theorem sl14_ok : checkNarSlice certNarTbl 7043 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 6572 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 3546 1 0 2 0 [2,4,3,5,0,1,8]))) (DL 6))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 92 1 0 0 0 [1,0,3])) (DN (SW 92 1 0 0 0 [1,0,3]))) (DL 5))) (DL 0)))) (DF 0) (DF 0) (DF 1)) (SB (SW 72 1 0 0 0 [7,5,4])) (DF 6) (DF 7) (DF 6) (SB (SW 897 1 0 0 0 [7,4,3,0,1])) (DF 6) (DF 6) (DF 7)) (SB (SW 1610 0 2 0 0 [2,0,1,3,4,5,6])) (DF 1) (DF 1) (DF 2) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 6318 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6293 2 0 1 0 [6,7,8,0,2,1,3,5,4]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3380 0 1 2 0 [1,2,4,5,7,8]))))))) (DL 0))) (SB (SW 720 0 1 0 0 [6,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (DG 1 0)) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1090 0 1 0 0 [6,2,1,7,4]))))) (DL 0)))) (DF 2) (DF 2)) (SB (SW 251 0 2 0 0 [3,2,7])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (SB (SW 447 0 2 0 0 [3,2,7]))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1910 1 2 0 0 [0,0,3,4,1,1,7,6])))
]
private theorem sl15_ok : checkNarSlice certNarTbl 7046 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 451 1 0 0 0 [5,4,1]))) (DL 6)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 621 1 0 0 0 [3,5,4,2]))) (DL 6)) (DG 2 1)) (DL 3))) (DL 0))) (SB (SW 582 0 1 0 0 [6,2,3,7])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 82 1 0 0 0 [0,1,3])) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6571 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3545 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 3545 0 2 1 0 [0,1,3,2,7,8,5])) (DN (SW 3549 0 1 2 0 [0,1,2,3,4,5,8]))) (DL 7))) (DL 4))) (DL 0))) (SB (SW 72 0 0 0 0 [7,3,1])) (DF 7) (SB (SW 44 0 0 0 0 [7,1])) (DF 7) (SB (SW 1276 0 1 0 0 [7,1,2,4,5,6])) (DF 7) (DF 7) (SB (SW 44 0 0 0 0 [7,1]))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (SB (SW 44 0 0 0 0 [4,1])) (DF 4) (SB (SW 1260 0 2 0 0 [4,2,1,3,5,7])) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 1622 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1606 1 2 0 0 [0,2,3,4,1,5,6])))
]
private theorem sl16_ok : checkNarSlice certNarTbl 7048 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 545 0 2 0 0 [0,1,3,8]))) (DG 7 1)) (BS 2 (BP 2 (DG 8 0) (DN (SW 545 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (SB (SW 44 0 0 0 0 [4,1])) (DF 4) (SB (SW 1277 0 2 0 0 [4,1,3,5,6,7])) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 0 0 0 0 [6,3,1])) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 44 0 0 0 0 [6,1]))) (SB (SW 72 2 0 0 0 [1,4,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 44 2 0 0 0 [1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 545 0 1 0 0 [0,1,2,5]))) (DL 7))) (DL 4))) (DL 0))) (SB (SW 144 0 0 0 0 [0,3,1])) (DF 7) (DF 8) (DF 7) (DF 8) (DF 7) (DF 7) (SB (SW 108 0 0 0 0 [0,1,3]))) (SB (SW 85 2 0 0 0 [4,5,6])) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 44 2 0 0 0 [4,6]))) (SB (SW 85 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 8) (DF 3)) (SB (SW 160 2 0 0 0 [1,4,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl17_ok : checkNarSlice certNarTbl 7050 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 8) (DF 3)) (DF 5) (DF 5) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 6)) (SB (SW 58 1 0 0 0 [2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 849 0 2 0 0 [0,1,3,7,8])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 8) (DF 3)) (SB (SW 160 2 0 0 0 [5,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 3547 0 1 2 0 [0,1,2,3,4,7,8])) (DG 4 1))) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 151 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 8) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 849 0 2 0 0 [0,1,3,6,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 849 0 2 0 0 [0,1,3,6,8])) (DG 3 1)))))) (DL 0))) (DF 4) (SB (SW 160 2 0 0 0 [4,4,7])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 151 2 0 0 0 [4,5,6])) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 8) (DF 3)) (SB (SW 160 2 0 0 0 [1,4,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl18_ok : checkNarSlice certNarTbl 7053 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DG 8 0) (DN (SW 5047 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 206 2 0 0 0 [4,3,6,7])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 59 2 0 0 0 [4,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 8) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 5047 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 4 1))) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 151 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6636 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DL 5)) (DG 2 1)) (DL 3)) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,3])) (DR 3)) (DL 4)) (DG 1 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [1,0])) (DG 2 1)) (DL 3)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 5) (DF 4) (DF 4) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [3,6])) (DG 2 1)) (DL 3)) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1))) (DF 4) (DF 4) (DF 4))
]
private theorem sl19_ok : checkNarSlice certNarTbl 7057 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 6639 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3805 1 2 0 0 [3,5,4,8,7,1,2]))) (DG 5 0))) (DL 3))) (DL 0))) (SB (SW 1259 0 1 0 0 [6,2,1,3,7,5])) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 1406 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (DG 2 0)) (DL 0))))) (SB (SW 1259 0 2 0 0 [3,1,2,4,4,7])) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 1406 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)))) (SB (SW 69 1 0 0 0 [0,2,3])) (DF 0) (SB (SW 1348 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (SB (SW 1389 1 2 0 0 [2,0,3,4,1,7])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 380 1 2 0 0 [0,4,1]))) (DG 4 0))) (DL 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 17 0 0 0 0 [0,6])) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 17 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 17 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1))
]
private theorem sl20_ok : checkNarSlice certNarTbl 7060 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3416 2 0 1 0 [7,8,2,1,5,4]))) (DL 6)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6641 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1439 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1894 1 0 0 0 [7,7,5,4,6,6,1,2]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1275 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 6643 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DR 3) (DN (SW 1543 1 0 0 0 [7,5,4,6,1,2]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 4) (DN (SW 1543 2 0 0 0 [4,7,6,3,2,1]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (SB (SW 1389 1 2 0 0 [2,0,3,4,1,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 2) (DG 3 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))))
]
private theorem sl21_ok : checkNarSlice certNarTbl 7062 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,7,8])) (DN (SW 6608 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6615 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1570 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (SB (SW 1570 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (SB (SW 1577 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])))
]
private theorem sl22_ok : checkNarSlice certNarTbl 7065 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 6608 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1571 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))))) (SB (SW 1578 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1570 0 1 0 0 [6,2,1,7,4,5]))) (SB (SW 1578 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1570 2 1 0 0 [1,6,7,0,4,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6613 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6646 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [0,6,2])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [5,1,6])) (DR 1)) (DL 1)) (DG 3 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl23_ok : checkNarSlice certNarTbl 7066 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7499 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7497 2 0 1 0 [8,0,3,1,2,4,7,5,6]))) (DG 3 0)) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6]))) (BP 2 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6]))))))))) (DF 8) (SB (SW 111 0 0 0 0 [0,1,3])) (SB (SW 1733 0 1 0 0 [0,1,3,2,4,6,7])) (DF 8) (SB (SW 1731 0 1 0 0 [0,1,3,2,4,6,7])) (DF 8) (SB (SW 112 0 0 0 0 [0,1,3])) (SB (SW 1907 0 1 0 0 [0,1,3,2,4,5,6,7]))) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 6) (DF 4) (DF 6) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 6)) (DF 0) (SB (SW 7 1 0 0 0 [0,4])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 1))
]
private theorem sl24_ok : checkNarSlice certNarTbl 7069 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 7500 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7502 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6]))))))))) (DF 8) (SB (SW 1731 0 1 0 0 [0,1,3,2,4,6,7])) (DF 3) (DF 3) (DF 8) (DF 8) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1761 0 1 0 0 [0,3,1,2,4,7,6])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 6) (DF 4) (DF 6) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 6)) (DF 0) (SB (SW 7 1 0 0 0 [0,4])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 1))
]
private theorem sl25_ok : checkNarSlice certNarTbl 7070 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7501 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DL 5) (BP 2 (DN (SW 7498 1 0 2 0 [4,0,2,1,3,5,7,6,8])) (DG 8 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 8 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 8 0)))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 8 0)))))))) (DF 5) (DF 8) (DF 3) (DF 3) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1680 0 1 0 0 [5,0,3,1,2,6,4])) (DN (SW 1239 0 1 0 0 [5,0,3,1,2,6]))) (DG 2 0)) (DG 1 0)) (DL 5)))) (DF 3)) (DF 4) (SB (SW 59 2 0 0 0 [7,6])) (SB (SW 1734 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4) (SB (SW 1732 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4) (SB (SW 112 0 0 0 0 [0,1,2])) (SB (SW 1735 0 2 0 0 [0,1,2,3,4,7,6]))) (DF 0) (SB (SW 42 2 0 0 0 [1,6])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 2 0 0 0 [1,6])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7503 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 6 1)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 8 0)) (BP 2 (DG 6 0) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 8) (SB (SW 7 0 0 0 0 [6,1])) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 24 0 0 0 0 [6,1])) (DF 8)) (DF 3) (SB (SW 7 0 0 0 0 [3,1])) (DF 5) (DF 3) (DF 5) (DF 3) (SB (SW 24 0 0 0 0 [3,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 1))
]
private theorem sl26_ok : checkNarSlice certNarTbl 7071 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7504 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DG 8 0)))))))) (DF 8) (DF 8) (DF 6) (DF 6) (DF 8) (DF 8) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1682 0 1 0 0 [6,0,1,2,7,3,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 6)))) (DF 6)) (DF 3) (SB (SW 7 0 0 0 0 [3,1])) (DF 5) (DF 3) (DF 5) (DF 3) (SB (SW 24 0 0 0 0 [3,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 6 1)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 1))))))) (DF 8) (DF 6) (SB (SW 24 0 0 0 0 [6,1])) (DF 6) (DF 8) (DF 6) (DF 6) (SB (SW 1905 0 1 0 0 [0,6,1,2,3,7,4,5]))) (DF 3) (DF 7) (DF 5) (DF 3) (DF 5) (DF 3) (DF 7) (DF 5)) (DF 0) (DF 6) (DF 1) (DF 0) (DF 1) (DF 0) (DF 6) (DF 1))
]
private theorem sl27_ok : checkNarSlice certNarTbl 7073 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 7505 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7506 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 6 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 6 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 6 0)))))) (DF 7) (SB (SW 1732 0 1 0 0 [0,1,3,2,4,6,7])) (DF 3) (DF 3) (DF 8) (DF 7) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1662 1 0 0 0 [4,7,6,0,2,3,1])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3)) (DF 4) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 6) (BP 2 (DN (SW 1195 2 0 0 0 [5,5,4,0,2,1])) (DN (SW 1240 0 2 0 0 [4,0,2,1,3,5])))) (DG 1 0)) (DL 4))) (DF 5) (DF 5) (DF 3) (DF 3) (DF 6) (DF 5) (DF 5) (DF 3))) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7507 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 6 1)) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1681 0 2 0 0 [3,0,2,1,4,5,6])) (DG 6 0)) (DG 4 1)) (DG 1 0)) (DL 3)))) (DF 2)) (DF 8) (SB (SW 7 0 0 0 0 [6,1])) (DF 8) (DF 7) (DF 8) (DF 7) (SB (SW 24 0 0 0 0 [6,1])) (DF 8)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 1))
]
private theorem sl28_ok : checkNarSlice certNarTbl 7075 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7508 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 7) (DF 8) (DF 6) (DF 6) (DF 8) (DF 7) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1757 0 1 0 0 [0,6,1,2,3,7,5])) (DG 5 0))) (DG 1 0)) (DL 6)))) (DF 6)) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 1242 0 2 0 0 [3,0,1,4,5,6])) (DG 5 0))) (DG 1 0)) (DL 3))) (DF 5) (DF 6) (DF 4) (DF 4) (DF 6) (DF 5) (DF 5) (DF 4))) (DF 2)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 1))
]
private theorem sl29_ok : checkNarSlice certNarTbl 7077 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7526 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7529 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7529 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 7513 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7549 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6638 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6638 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 3959 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 3376 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7]))))))))) (DF 5) (SB (SW 1267 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 5) (SB (SW 1762 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 3) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 1762 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (SB (SW 1118 1 2 0 0 [0,3,4,1,6])) (SB (SW 1149 1 2 0 0 [2,0,3,4,1,6])) (DF 0) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3])) (SB (SW 1090 1 2 0 0 [0,3,4,1,7])))
]
private theorem sl30_ok : checkNarSlice certNarTbl 7078 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7524 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7525 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7547 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 7530 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3988 0 1 2 0 [0,1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3988 1 0 2 0 [3,4,5,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1265 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,4,6,6,1])) (SB (SW 1919 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 782 2 0 0 0 [7,6,2,1])) (SB (SW 886 0 2 0 0 [3,1,2,4,7])) (DF 1) (DF 1) (SB (SW 1724 0 2 0 0 [0,3,1,2,4,6,7])) (DF 5) (SB (SW 950 0 2 0 0 [0,3,1,2,4])) (DF 1)) (DF 0) (DF 2) (SB (SW 1167 1 2 0 0 [0,3,4,1,1,7])) (DF 0) (DF 2) (DF 0) (SB (SW 1910 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 2))
]
private theorem sl31_ok : checkNarSlice certNarTbl 7079 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 8 0) (DN (SW 667 0 1 0 0 [0,1,2,5]))) (BP 2 (DG 8 0) (DG 8 0)))) (BP 1 (DR 4) (DG 5 0)))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 114 0 0 0 0 [0,3,1])) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 40 0 0 0 0 [0,7]))) (SB (SW 114 0 0 0 0 [0,2,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 44 2 0 0 0 [4,6]))) (SB (SW 72 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 40 1 0 0 0 [2,0]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4645 2 1 0 0 [6,8,7,3,5,0,2,1]))))))) (BP 0 (DR 0) (DG 1 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (SB (SW 42 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1 1 0 0 0 [1,0]))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 5) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3419 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1561 0 1 0 0 [6,2,1,7,4,5]))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7475 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2))
]
private theorem sl32_ok : checkNarSlice certNarTbl 7080 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7479 0 2 1 0 [0,1,3,2,5,6,8,7,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 133 0 0 0 0 [0,5,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 5)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 133 2 0 0 0 [3,1,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7485 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 133 0 0 0 0 [0,5,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 5)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5271 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1))) (DR 3)) (DG 2 0)) (DR 0)))) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1001 0 1 0 0 [0,6,2,3,5])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 6)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 7084 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7476 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 133 0 0 0 0 [0,5,3]))) (DG 2 0)) (DR 0)) (DL 5)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 133 2 0 0 0 [3,1,4])) (DR 1)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 688 0 2 0 0 [0,2,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 7478 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 133 0 0 0 0 [0,5,3]))) (DG 2 0)) (DR 0)) (DL 5)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 7087 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 5269 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1755 0 1 0 0 [0,3,1,2,4,5,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 6) (BP 2 (DN (SW 133 0 0 0 0 [0,4,2])) (DG 3 1))) (DR 0)) (DL 4))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 133 0 0 0 0 [0,4,2])) (DR 0)) (DL 4)))) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 133 1 0 0 0 [2,0,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 133 1 0 0 0 [1,0,2])) (DR 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DG 3 1) (DN (SW 7480 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 133 0 0 0 0 [0,4,2])))) (DR 0)) (DL 4)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DR 1) (DN (SW 133 1 0 0 0 [2,0,3])))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl35_ok : checkNarSlice certNarTbl 7089 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 5268 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1003 0 1 0 0 [0,3,2,4,7])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 6) (BP 2 (DN (SW 133 0 0 0 0 [0,4,2])) (DG 3 1))) (DR 0)) (DL 4))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 133 1 0 0 0 [2,0,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7482 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1086 0 1 0 0 [6,1,3,2,7])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7483 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1086 0 1 0 0 [5,1,3,2,6])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 7091 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6313 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 669 0 1 0 0 [0,3,2,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 807 2 1 0 0 [1,1,5,2,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 0)) (BP 2 (DN (SW 5270 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 6 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 4 0)) (BP 2 (DG 5 0) (DG 4 0))) (DR 0)) (DL 3)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 6 0) (DG 4 0)) (BP 2 (DG 4 0) (DG 4 0))))) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 1737 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7484 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 133 1 0 0 0 [3,6,4])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 5)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 7094 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 7490 0 2 1 0 [0,1,3,2,5,6,8,7,4])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1756 0 2 0 0 [0,2,1,3,4,5,7])) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 133 0 0 0 0 [0,5,3])) (DG 2 1))) (DR 0)) (DL 5))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 133 0 0 0 0 [0,4,3])) (DR 0)) (DL 4)))) (DF 2))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5273 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 731 0 2 0 0 [3,4,6,7])) (DR 4))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 5) (SB (SW 959 0 1 0 0 [0,6,2,3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 7486 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 133 0 0 0 0 [0,5,3])))) (DR 0)) (DL 5)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 7097 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7487 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 302 0 1 0 0 [0,3,2])))) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 2) (BP 1 (DR 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 1848 1 2 0 0 [0,2,3,4,1,5,6])) (DR 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 7489 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 6) (BP 2 (DN (SW 133 0 0 0 0 [0,4,2])) (DG 3 1))) (DR 0)) (DL 4)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 53 1 0 0 0 [4,7])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 0)) (BP 2 (DN (SW 7491 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 4 0)) (BP 2 (DG 5 0) (DG 4 0))) (DR 0)) (DL 3)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 6) (SB (SW 1738 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 7100 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7492 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 5) (SB (SW 53 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 53 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7493 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1003 0 1 0 0 [0,3,2,4,7])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1086 0 2 0 0 [4,1,2,3,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1086 1 2 0 0 [0,4,3,5,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7494 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 669 0 2 0 0 [0,2,3,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1086 0 1 0 0 [6,1,3,2,7])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1086 2 1 0 0 [1,6,4,5,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 7103 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5274 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 6 0)) (DG 6 1)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 133 0 0 0 0 [0,3,2])) (DG 4 0)) (DG 4 1)) (DR 0)) (DL 3)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 133 1 0 0 0 [1,0,2])) (DG 4 0)) (DG 5 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1737 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7495 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 133 0 0 0 0 [0,3,2])) (DG 4 0)) (DG 4 1)) (DR 0)) (DL 3)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1738 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7539 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1770 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 959 0 2 0 0 [0,3,2,5,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 959 1 2 0 0 [2,0,4,5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 7106 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7496 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1782 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 1114 1 2 0 0 [3,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 133 0 0 0 0 [0,3,1])) (DG 2 1))) (DR 0)) (DL 3)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 53 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 563 2 1 0 0 [5,8,7,4])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 245 1 2 0 0 [3,4,8])) (DG 4 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 6 0) (DG 4 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 7) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 178 2 0 0 0 [4,3,6])) (DF 2)) (DF 0) (DF 6) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)) (DF 4) (DF 8) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4))
]
private theorem sl42_ok : checkNarSlice certNarTbl 7109 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7524 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7525 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7547 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 7530 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3988 0 1 2 0 [0,1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3988 1 0 2 0 [3,4,5,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1265 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,4,6,6,1])) (SB (SW 1919 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 782 2 0 0 0 [7,6,2,1])) (SB (SW 886 0 2 0 0 [3,1,2,4,7])) (DF 1) (DF 1) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,6,7])) (DF 5) (SB (SW 999 0 2 0 0 [3,3,1,2,4])) (DF 1)) (DF 0) (DF 2) (SB (SW 1167 1 2 0 0 [0,3,4,1,1,7])) (DF 0) (DF 2) (DF 0) (SB (SW 1910 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 2))
]
private theorem sl43_ok : checkNarSlice certNarTbl 7112 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7525 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7530 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3988 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3988 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3358 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,4,6,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (BP 1 (DN (SW 1917 0 1 0 0 [6,6,2,1,3,7,4,5])) (DG 5 0))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 8) (SB (SW 887 0 2 0 0 [3,1,2,4,7])) (DF 1) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,6,7])) (DF 5) (SB (SW 1000 0 2 0 0 [3,3,1,2,4])) (DF 1)) (DF 0) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 1911 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 2))
]
private theorem sl44_ok : checkNarSlice certNarTbl 7113 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7547 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3988 0 1 2 0 [0,1,2,4,5,7,8])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3988 1 0 2 0 [3,4,5,1,2,8,7])))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (SB (SW 1054 0 1 0 0 [6,2,1,7,5])) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1730 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (SB (SW 1730 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1))
]
private theorem sl45_ok : checkNarSlice certNarTbl 7114 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3988 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3988 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3375 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1596 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (SB (SW 1596 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7540 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7541 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 5308 0 1 2 0 [0,1,2,4,5,6,7,8])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 607 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 1367 0 1 0 0 [6,6,2,7,4,5])) (DF 2)) (DF 1) (SB (SW 999 0 2 0 0 [3,3,1,2,4])) (DF 1) (DF 1) (SB (SW 1753 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1))
]
private theorem sl46_ok : checkNarSlice certNarTbl 7115 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7541 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5308 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1002 1 0 0 0 [7,7,4,6,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 1000 0 2 0 0 [3,3,1,2,4])) (DF 1) (DF 1) (SB (SW 471 0 2 0 0 [1,2,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7549 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6638 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6638 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 3997 0 1 2 0 [0,1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1724 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 1753 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 5) (SB (SW 1753 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (DF 1) (SB (SW 1090 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 1) (DF 0) (SB (SW 1561 1 2 0 0 [0,3,4,1,7,6])) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 7117 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6638 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3997 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 5) (SB (SW 471 0 2 0 0 [1,2,7])) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (SB (SW 1557 2 1 0 0 [1,6,7,0,4,3])) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7530 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 3988 0 2 1 0 [0,2,1,7,8,4,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)) (DG 1 0))))) (DF 5) (DF 1)) (DF 5) (DF 2) (SB (SW 999 0 1 0 0 [6,6,2,1,7])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1730 0 1 0 0 [6,6,2,1,7,4,5]))) (DF 0) (DF 1) (SB (SW 447 2 1 0 0 [1,7,3])) (DF 0) (DF 1) (DF 0) (SB (SW 1562 1 2 0 0 [0,3,4,1,7,6])) (DF 1))
]
private theorem sl48_ok : checkNarSlice certNarTbl 7119 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 7530 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 3988 0 2 1 0 [0,2,1,7,8,4,5]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3358 2 0 1 0 [7,8,2,1,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1917 0 2 0 0 [3,3,1,2,4,4,6,7])) (DG 7 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 5) (DF 2) (SB (SW 1000 0 1 0 0 [6,6,2,1,7])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1596 0 1 0 0 [6,6,2,1,7,4,5]))) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1559 1 2 0 0 [0,3,4,1,7,6])) (DF 1))
]
private theorem sl49_ok : checkNarSlice certNarTbl 7121 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7520 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7523 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7540 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7541 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5308 1 0 2 0 [3,4,5,1,2,6,8,7]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (SB (SW 883 1 0 0 0 [7,5,4,6,2])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 1171 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (SB (SW 1390 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1358 1 2 0 0 [0,3,4,1,1,7])) (DF 1) (DF 0) (SB (SW 1762 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7521 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5309 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (SB (SW 1764 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 7122 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7537 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 1782 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7542 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7545 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7545 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 5315 0 1 2 0 [0,1,2,3,4,5,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 2601 1 0 2 0 [4,5,1,2,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (SB (SW 1390 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 3) (SB (SW 1390 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1759 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (SB (SW 756 1 2 0 0 [0,3,4,1])) (DF 1) (DF 0) (SB (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1))
]
private theorem sl51_ok : checkNarSlice certNarTbl 7124 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7543 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5313 0 2 1 0 [0,2,1,7,8,3,4,5])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (SB (SW 1552 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7544 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5314 0 2 1 0 [0,2,1,7,8,3,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 178 2 0 0 0 [5,4,7])) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (SB (SW 178 2 0 0 0 [5,1,6])) (DF 0) (DF 1) (DF 1))
]
private theorem sl52_ok : checkNarSlice certNarTbl 7126 sl52 = true := rfl

private def st_7128 : NState := [(NF [0] [] [] [] 3 6),(NF [0,1,0] [[],[0]] [] [] 3 7),(NF [0,2,0] [[],[0]] [] [] 7 7),(NF [1] [] [] [] 7 6),(NF [1,0,1] [[0],[]] [] [] 7 7),(NF [1,2,1] [[],[]] [] [] 7 7),(NF [2] [] [] [] 7 6),(NF [2,0,2] [[0],[]] [] [] 7 7),(NF [2,1,2] [[],[]] [] [] 7 7)]
private def t2 : NarTree := (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 303 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2964 1 2 0 0 [3,5,4,6,7,1])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7128 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7648 2 1 0 0 [6,8,7,3,5,4,0,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7648 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6319 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7650 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7649 2 1 0 0 [6,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 7649 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6300 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (BP 2 (DN (SW 6318 2 1 0 0 [6,8,7,3,5,4,0,2,1])) (DN (SW 6293 0 2 1 0 [0,2,1,6,7,8,3,4,5]))))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6318 1 2 0 0 [3,5,4,6,8,7,0,1,2]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 6293 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (BP 2 (DG 5 1) (DN (SW 3374 1 2 0 0 [5,4,8,7,1,2]))))))))) (SB (SW 1122 1 2 0 0 [0,3,4,7,6])) (SB (SW 1264 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1774 1 2 0 0 [0,0,3,4,1,1,7])) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (DG 4 0)) (BS 2 (DL 1) (BP 2 (DG 4 1) (DN (SW 1090 1 2 0 0 [0,3,4,1,7])))))))) (DF 0) (DF 1))
private theorem t2_ok : checkNarTree certNarTbl st_7128 6 t2 = true := rfl
private def t1 : NarTree := FR 2 t2 (SB (SW 1205 1 0 0 0 [7,5,4,6,1,2])) (SB (SW 1328 1 0 0 0 [7,5,4,6,1,2])) (DF 6) (DF 2) (SB (SW 1267 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 6) (SB (SW 1167 1 0 0 0 [7,5,4,0,6,1]))
private theorem t1_ok : checkNarTree certNarTbl st_7128 2 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 1 t1 (SB (SW 1205 2 0 0 0 [4,7,6,3,2,1])) (SB (SW 1328 2 0 0 0 [4,7,6,3,2,1])) (DF 3) (DF 1) (SB (SW 1267 2 0 0 0 [4,7,6,3,2,1])) (DF 1) (DF 3) (SB (SW 1167 2 0 0 0 [4,7,6,0,3,2]))
private theorem t0_ok : checkNarTree certNarTbl st_7128 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_7128_ok : ∃ st tr, certNarTbl.get 7128 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7128) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def st_7129 : NState := [(NF [0] [] [] [] 3 6),(NF [0,1,0] [[],[0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 3 7),(NF [1] [] [] [] 7 6),(NF [1,0,1] [[0],[]] [] [] 7 7),(NF [1,2,1] [[0],[]] [] [] 7 7),(NF [2] [] [] [] 7 6),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[],[0]] [] [] 7 7)]
private def t5 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 303 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DN (SW 303 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2641 2 0 1 0 [6,7,2,3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 2 0 0 [0,2,7])) (DN (SW 2641 0 2 1 0 [0,2,7,3,4,5]))) (BP 2 (DN (SW 7129 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7651 2 1 0 0 [6,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7657 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 6321 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7651 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7653 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6321 2 1 0 0 [6,8,7,3,5,4,0,2,1])) (DN (SW 6301 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3376 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3419 0 1 2 0 [1,2,4,5,7,8]))))))))) (DF 2) (SB (SW 1267 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1 0 0 0 0 [0,6])) (DG 5 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 6) (DF 2))
private theorem t5_ok : checkNarTree certNarTbl st_7129 3 t5 = true := rfl
private def t4 : NarTree := FR 0 t5 (DF 2) (SB (SW 1267 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1 2 0 0 0 [5,1])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))) (DF 2) (DF 0) (DF 1)
private theorem t4_ok : checkNarTree certNarTbl st_7129 2 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private def t3 : NarTree := FR 1 t4 (SB (SW 1502 0 2 0 0 [3,1,2,4,6,7])) (SB (SW 1118 0 2 0 0 [3,1,2,4,7])) (DF 3) (DF 1) (SB (SW 1513 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 3) (SB (SW 1090 0 2 0 0 [3,1,2,4,6]))
private theorem t3_ok : checkNarTree certNarTbl st_7129 0 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private theorem st_7129_ok : ∃ st tr, certNarTbl.get 7129 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7129) (tr := t3) rfl (checkNarRoot_of rfl t3_ok)

private def st_7130 : NState := [(NF [0] [] [] [] 3 6),(NF [0,1,0] [[0],[0]] [] [] 3 7),(NF [0,2,0] [[0],[0]] [] [] 7 7),(NF [1] [] [] [] 7 6),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2] [] [] [] 7 6),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t8 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DN (SW 233 2 0 0 0 [6,7,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 0 0 0 [3,4,1])) (DG 2 1)) (BP 2 (DN (SW 233 1 0 0 0 [3,4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3373 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1)) (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3373 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 233 0 2 0 0 [0,2,7])) (DN (SW 3373 0 1 2 0 [1,2,4,5,7,8]))) (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3362 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3362 0 2 1 0 [2,1,7,8,4,5])) (DN (SW 3420 0 1 2 0 [1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3362 1 2 0 0 [5,4,8,7,1,2])) (DN (SW 3420 1 0 2 0 [4,5,1,2,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3420 2 0 1 0 [7,8,2,1,5,4])) (DN (SW 3463 0 1 2 0 [1,2,4,5,7,8]))))))))) (DF 2) (SB (SW 1513 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (DF 2) (DF 6) (DF 2))
private theorem t8_ok : checkNarTree certNarTbl st_7130 3 t8 = true := rfl
private def t7 : NarTree := FR 1 t8 (DF 1) (SB (SW 1513 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (SB (SW 1862 0 2 0 0 [3,3,1,2,4,4,6])) (DF 1) (DF 3) (DF 1)
private theorem t7_ok : checkNarTree certNarTbl st_7130 1 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private def t6 : NarTree := FR 0 t7 (DF 1) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,7])) (DF 1) (DF 0) (DF 1)
private theorem t6_ok : checkNarTree certNarTbl st_7130 0 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private theorem st_7130_ok : ∃ st tr, certNarTbl.get 7130 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7130) (tr := t6) rfl (checkNarRoot_of rfl t6_ok)

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3376 0 2 1 0 [2,1,7,8,4,5])) (DN (SW 3419 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1561 0 1 0 0 [6,2,1,7,4,5]))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 7131 sl53 = true := rfl

private def st_7132 : NState := [(NF [0] [] [] [] 3 7),(NF [0,1,0] [[],[]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [1] [] [] [] 3 7),(NF [1,0,1] [[],[]] [] [] 7 7),(NF [1,2,1] [[0],[]] [] [] 7 7),(NF [2] [] [0] [] 3 7),(NF [2,0,2] [[],[0]] [] [] 7 7),(NF [2,1,2] [[],[0]] [] [] 7 7)]
private def t11 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7516 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7519 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7524 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7525 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7524 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7525 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7547 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 7530 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 3988 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7530 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3988 1 0 2 0 [3,4,5,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8]))))))))) (DF 6) (SB (SW 1264 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1090 0 1 0 0 [6,2,1,7,4])))))))) (SB (SW 1920 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2))
private theorem t11_ok : checkNarTree certNarTbl st_7132 3 t11 = true := rfl
private def t10 : NarTree := FR 1 t11 (SB (SW 1205 0 2 0 0 [3,1,2,4,6,7])) (SB (SW 1328 0 2 0 0 [3,1,2,4,6,7])) (SB (SW 1373 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (SB (SW 1358 0 2 0 0 [3,1,2,4,4,6])) (SB (SW 1167 0 2 0 0 [3,1,2,4,4,6]))
private theorem t10_ok : checkNarTree certNarTbl st_7132 1 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private def t9 : NarTree := FR 0 t10 (SB (SW 1205 1 2 0 0 [0,3,4,1,7,6])) (SB (SW 1328 1 2 0 0 [0,3,4,1,7,6])) (SB (SW 1373 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 1267 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (SB (SW 1358 1 2 0 0 [0,3,4,1,1,7])) (SB (SW 1167 1 2 0 0 [0,3,4,1,1,7]))
private theorem t9_ok : checkNarTree certNarTbl st_7132 0 t9 = true := checkNarTree_freeze_fast_of rfl t10_ok rfl
private theorem st_7132_ok : ∃ st tr, certNarTbl.get 7132 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7132) (tr := t9) rfl (checkNarRoot_of rfl t9_ok)

private def st_7133 : NState := [(NF [0] [] [] [] 3 7),(NF [0,1,0] [[],[]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 7 7),(NF [1] [] [] [] 3 7),(NF [1,0,1] [[],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2] [] [0] [] 3 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7)]
private def t14 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7519 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7525 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7525 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7548 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7530 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3988 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7530 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 5 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3988 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3358 0 1 2 0 [1,2,4,5,7,8]))))))))) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1090 0 1 0 0 [6,2,1,7,4])))))))) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1920 0 1 0 0 [0,6,2,1,3,7,4,5])) (DN (SW 1918 1 0 0 0 [3,7,5,4,0,6,1,2]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [0,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (BP 1 (DN (SW 1917 0 1 0 0 [0,6,2,1,3,7,4,5])) (DG 5 0)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1917 1 0 0 0 [3,7,5,4,0,6,1,2]))) (DG 1 0)) (DG 2 0))))) (DF 2))
private theorem t14_ok : checkNarTree certNarTbl st_7133 3 t14 = true := rfl
private def t13 : NarTree := FR 1 t14 (DF 8) (SB (SW 1329 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (DF 3) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 5) (SB (SW 988 0 2 0 0 [3,1,2,4,6])) (DF 5)
private theorem t13_ok : checkNarTree certNarTbl st_7133 1 t13 = true := checkNarTree_freeze_fast_of rfl t14_ok rfl
private def t12 : NarTree := FR 0 t13 (DF 7) (SB (SW 1329 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (DF 0) (SB (SW 1700 1 2 0 0 [0,3,4,1,1,7,6])) (DF 2) (SB (SW 988 1 2 0 0 [0,3,4,1,7])) (DF 2)
private theorem t12_ok : checkNarTree certNarTbl st_7133 0 t12 = true := checkNarTree_freeze_fast_of rfl t13_ok rfl
private theorem st_7133_ok : ∃ st tr, certNarTbl.get 7133 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7133) (tr := t12) rfl (checkNarRoot_of rfl t12_ok)

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7517 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5301 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5301 1 0 2 0 [3,4,5,0,1,2,8,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3992 0 1 2 0 [0,1,2,4,5,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 766 0 1 0 0 [6,2,7,4])) (DN (SW 426 0 1 0 0 [6,1,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 426 1 0 0 0 [7,4,2])) (DN (SW 392 0 1 0 0 [6,1,5]))) (DL 7))) (DL 6)))) (DF 2) (DF 2)) (DF 8) (DF 5) (SB (SW 1374 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (DF 8) (DF 5) (DF 5) (SB (SW 1168 0 2 0 0 [3,1,2,4,4,6]))) (DF 7) (DF 2) (SB (SW 1374 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 7) (DF 2) (DF 2) (SB (SW 1168 1 2 0 0 [0,3,4,1,1,7])))
]
private theorem sl54_ok : checkNarSlice certNarTbl 7134 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7518 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5302 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5302 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3993 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (SB (SW 1920 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 1206 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (DF 5) (DF 3) (DF 8) (DF 5) (DF 5) (DF 5)) (SB (SW 1206 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (DF 2) (DF 0) (DF 7) (DF 2) (DF 2) (DF 2))
]
private theorem sl55_ok : checkNarSlice certNarTbl 7135 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7509 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 5299 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5284 1 0 2 0 [3,4,5,0,1,2,8,7])) (DN (SW 5287 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4776 1 0 2 0 [3,4,5,0,1,2,8,7]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (SB (SW 1266 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 1921 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2)) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5)) (SB (SW 460 2 1 0 0 [6,7,3])) (DF 1) (SB (SW 1362 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (SB (SW 1336 1 2 0 0 [0,0,3,4,1,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7510 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5285 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5)) (DF 7) (DF 1) (SB (SW 1363 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 7) (DF 1) (DF 1) (SB (SW 1337 1 2 0 0 [0,0,3,4,1,7])))
]
private theorem sl56_ok : checkNarSlice certNarTbl 7136 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7520 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7523 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7540 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7541 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 5308 0 1 2 0 [0,1,2,4,5,6,7,8])))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 6) (SB (SW 883 0 1 0 0 [6,2,1,7,5])) (DF 2) (DF 2) (DF 6) (DF 5) (SB (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2])) (DF 2)) (DF 1) (SB (SW 1358 0 2 0 0 [3,1,2,4,4,6])) (DF 1) (DF 1) (SB (SW 1762 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (SB (SW 1171 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0) (SB (SW 1390 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 7138 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7523 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7541 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5308 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1921 0 1 0 0 [0,6,2,1,3,7,4,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1002 1 0 0 0 [7,7,4,6,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 988 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (SB (SW 1763 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 1) (DF 1) (DF 0) (SB (SW 924 1 2 0 0 [0,3,4,1,7])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7521 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5309 1 0 2 0 [3,4,5,0,1,2,8,7])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1764 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 1) (DF 1) (DF 0) (DF 7) (DF 1) (DF 1) (DF 1))
]
private theorem sl58_ok : checkNarSlice certNarTbl 7139 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7522 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5294 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (SB (SW 1172 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0) (DF 7) (DF 1) (DF 1) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 7141 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7526 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7529 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7529 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 7535 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7549 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6638 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6638 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 3983 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 3376 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7]))))))))) (DF 5) (SB (SW 1267 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 5) (SB (SW 1762 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 3) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 5) (SB (SW 1762 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (SB (SW 1502 1 2 0 0 [0,3,4,1,7,6])) (SB (SW 1118 1 2 0 0 [0,3,4,1,6])) (SB (SW 1413 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (SB (SW 756 1 2 0 0 [0,3,4,1])) (SB (SW 1090 1 2 0 0 [0,3,4,1,7])))
]
private theorem sl60_ok : checkNarSlice certNarTbl 7142 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7529 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7535 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6638 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3983 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3376 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1)))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1762 0 1 0 0 [0,6,2,1,7,4,5])) (DN (SW 1765 0 1 0 0 [0,6,2,1,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1759 0 1 0 0 [0,6,2,1,7,4,5])) (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5]))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DN (SW 1199 0 1 0 0 [6,6,2,1,7,5])))) (DG 2 0))))) (DF 2)) (DF 3) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 5) (SB (SW 1763 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 7) (SB (SW 1117 2 1 0 0 [1,6,0,4,3])) (DF 2) (DF 0) (SB (SW 1515 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (SB (SW 757 1 2 0 0 [0,1,7,6])) (DF 2))
]
private theorem sl61_ok : checkNarSlice certNarTbl 7143 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7527 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7533 0 2 1 0 [0,2,1,6,7,8,3,4,5])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4795 2 0 1 0 [6,7,8,0,2,1,5,4])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4796 2 0 1 0 [6,7,8,0,2,1,5,4]))))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 1) (DF 1) (DF 3) (DF 5) (SB (SW 1764 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 7) (DF 2) (SB (SW 1538 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 7) (DF 1) (DF 2) (SB (SW 740 1 2 0 0 [0,1,7,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7528 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5305 0 2 1 0 [0,2,1,7,8,3,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5316 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5317 0 2 1 0 [0,2,1,7,8,3,4,5])) (DG 2 1)))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (SB (SW 1762 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 1) (DF 1) (DF 3) (DF 5) (SB (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (SB (SW 1493 2 1 0 0 [1,6,7,0,4,3])) (DF 2) (DF 2) (DF 0) (DF 7) (DF 1) (DF 2) (DF 2))
]
private theorem sl62_ok : checkNarSlice certNarTbl 7144 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7530 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 3988 0 2 1 0 [0,2,1,7,8,4,5]))) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))))))) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)))))) (DF 5) (DF 1)) (DF 5) (DF 2) (SB (SW 1358 0 1 0 0 [6,2,1,7,7,4])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1910 0 1 0 0 [0,6,2,1,3,7,4,5]))) (SB (SW 251 2 1 0 0 [1,7,3])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 1) (DF 2) (SB (SW 447 2 1 0 0 [1,7,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 5303 0 1 2 0 [0,1,2,4,5,6,7,8])) (DN (SW 3985 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 1167 0 1 0 0 [6,2,1,7,7,4])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1270 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 5) (DF 5) (DF 1)) (DF 2) (SB (SW 218 1 2 0 0 [3,7])) (DF 2) (DF 0) (SB (SW 1421 2 1 0 0 [1,6,7,0,4,3])) (DF 1) (DF 2) (DF 2))
]
private theorem sl63_ok : checkNarSlice certNarTbl 7146 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 5019 2 0 1 0 [6,7,8,0,2,1,5,4])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 574 0 2 0 0 [3,1,2,7])) (DF 1) (DF 1) (DF 3) (DF 5) (DF 5) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 0) (SB (SW 746 1 2 0 0 [0,3,4,6])) (DF 1) (DF 2) (DF 2))
]
private theorem sl64_ok : checkNarSlice certNarTbl 7148 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7535 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3983 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 3376 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3421 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1765 0 1 0 0 [0,6,2,1,7,4,5])) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1199 0 1 0 0 [6,6,2,1,7,5])) (DG 5 0))) (DG 2 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1765 0 2 0 0 [0,3,1,2,4,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1)))) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1199 0 2 0 0 [3,3,1,2,4,7])) (DR 4))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 4) (SB (SW 1104 1 2 0 0 [0,3,4,1,6])) (DF 1) (DF 0) (SB (SW 1120 1 2 0 0 [0,3,4,1,6])) (DF 1) (SB (SW 772 1 2 0 0 [0,3,4,1])) (DF 1))
]
private theorem sl65_ok : checkNarSlice certNarTbl 7149 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7533 0 2 1 0 [0,2,1,6,7,8,3,4,5])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4796 2 0 1 0 [6,7,8,0,2,1,5,4])))) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 1763 0 2 0 0 [0,3,1,2,4,6,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1459 2 0 0 0 [4,7,6,3,2,1]))))) (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 2) (DF 1) (DF 0) (DF 7) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 7530 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 3988 0 2 1 0 [0,2,1,7,8,4,5]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3358 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))))))) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)))))) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1917 0 2 0 0 [0,3,1,2,4,4,6,7])) (DG 7 0)) (DG 2 0))) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 2) (SB (SW 988 0 1 0 0 [6,2,1,7,4])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1911 0 1 0 0 [0,6,2,1,3,7,4,5]))) (DF 4) (DF 2) (DF 1) (DF 0) (DF 2) (DF 1) (DF 2) (DF 1))
]
private theorem sl66_ok : checkNarSlice certNarTbl 7150 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7531 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3982 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 4) (DF 1) (SB (SW 1112 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 4) (DF 1) (DF 1) (SB (SW 773 1 2 0 0 [0,3,4,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7532 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3995 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1764 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 4) (DF 1) (DF 2) (DF 0) (DF 4) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5304 0 1 2 0 [0,1,2,4,5,6,7,8])) (DN (SW 3987 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 719 2 0 0 0 [4,6,3,1])) (DN (SW 765 0 2 0 0 [3,1,2,6]))) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 3)))) (DF 1) (DF 1)) (SB (SW 1168 0 1 0 0 [6,2,1,3,7,4])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 4) (DF 1) (DF 1) (DF 2))
]
private theorem sl67_ok : checkNarSlice certNarTbl 7152 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5017 2 0 1 0 [6,7,8,0,2,1,5,4])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 4) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7534 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3996 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1765 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 1092 1 2 0 0 [0,3,4,1,6])) (DF 1) (DF 1) (DF 0) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7511 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3961 0 1 2 0 [0,1,2,4,5,7,8]))))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 1465 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl68_ok : checkNarSlice certNarTbl 7155 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7512 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 7) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7514 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3965 0 1 2 0 [0,1,2,4,5,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3965 0 2 1 0 [0,2,1,7,8,4,5])) (DN (SW 3978 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3392 1 0 2 0 [4,5,1,2,8,7]))))))))) (DF 2) (SB (SW 1769 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1766 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1766 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7515 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3977 0 2 1 0 [0,2,1,7,8,4,5])) (DG 2 1)))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (SB (SW 1766 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 2 0 0 [1,2,6,7])) (DF 1)) (DF 7) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 7158 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7536 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7539 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (SB (SW 688 0 1 0 0 [6,2,1,5])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1759 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1759 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7539 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1770 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1459 2 0 0 0 [4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1459 2 1 0 0 [1,6,7,0,4,3])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7537 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1782 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl70_ok : checkNarSlice certNarTbl 7161 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7538 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7542 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7545 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7545 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 5315 0 1 2 0 [0,1,2,3,4,5,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 2601 1 0 2 0 [4,5,1,2,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (SB (SW 1390 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 3) (SB (SW 1390 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1759 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (SB (SW 756 1 2 0 0 [0,3,4,1])) (DF 1) (DF 0) (SB (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 7164 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7545 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5315 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 2601 1 0 2 0 [4,5,1,2,7])) (DG 5 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1766 0 1 0 0 [0,6,2,1,7,4,5])) (DN (SW 792 0 1 0 0 [2,1,4,5])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 3) (SB (SW 924 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1459 2 0 0 0 [4,7,6,3,2,1])) (DF 1)) (DF 1) (SB (SW 757 1 2 0 0 [0,1,7,6])) (DF 1) (DF 0) (SB (SW 1429 2 1 0 0 [1,6,7,0,4,3])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 7543 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5313 0 2 1 0 [0,2,1,7,8,3,4,5])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 0) (SB (SW 1552 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl72_ok : checkNarSlice certNarTbl 7166 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7544 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5314 0 2 1 0 [0,2,1,7,8,3,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 0) (SB (SW 1553 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7546 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1565 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4949 2 0 1 0 [5,8,6,7,1,2,4,3])) (DG 4 1)) (DG 4 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 2 0 0 0 [5,8,6,1])) (DG 4 1)) (DG 4 0)) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 38 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl73_ok : checkNarSlice certNarTbl 7168 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2565 1 0 2 0 [4,3,5,1,8]))))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 7) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6479 1 0 2 0 [4,5,6,0,2,1,3,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6910 0 2 1 0 [0,1,3,2,7,8,4,5,6]))))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 1815 1 2 0 0 [2,0,3,4,1,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6956 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2607 1 2 0 0 [6,5,8,2,3]))))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 203 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 6957 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5755 2 0 1 0 [7,8,3,1,2,4,6,5])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 169 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 7171 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 6958 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 2596 2 1 0 0 [8,7,5,3,2])) (DG 3 1)))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 169 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6480 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))))) (DL 0))) (SB (SW 121 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 121 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6481 1 0 2 0 [4,5,0,2,1,3,6,8,7]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 121 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 121 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4944 0 2 1 0 [0,1,3,2,8,7,4,5]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 121 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1397 1 2 0 0 [0,2,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 7175 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4945 0 2 1 0 [0,1,3,2,8,4,5,6]))) (DG 3 0))))) (DL 0))) (SB (SW 121 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 1394 1 2 0 0 [2,0,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4945 0 2 1 0 [0,1,3,2,8,4,5,6]))) (DG 3 0))))) (DL 0))) (SB (SW 126 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 1484 1 2 0 0 [2,0,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6959 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6960 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 7179 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6961 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,6,3])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6962 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,6,3])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6963 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6964 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 7183 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6965 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6966 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 6967 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2590 1 2 0 0 [6,5,8,2,3])) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 169 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6968 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 105 0 0 0 0 [0,7,3])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 7187 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6969 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 105 0 0 0 0 [0,7,3])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6970 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 105 0 0 0 0 [0,6,3])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6971 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 105 0 0 0 0 [0,6,3])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 6972 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 7191 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 6973 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 6974 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 6975 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 918 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 22 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 636 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 22 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 7195 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2767 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 22 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 22 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1075 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 921 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 977 0 1 0 0 [0,3,2,4,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 197 2 0 0 0 [5,4,4,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 197 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2770 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 121 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 121 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1870 1 2 0 0 [0,3,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 921 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 1344 0 1 0 0 [0,6,1,2,3,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 197 2 0 0 0 [4,3,3,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 197 1 0 0 0 [1,0,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 7199 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 921 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 1746 0 1 0 0 [0,6,1,2,3,4,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 1746 2 0 0 0 [4,3,6,5,0,1,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1746 1 2 0 0 [1,0,2,3,4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6976 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 105 0 0 0 0 [0,4,2]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6977 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 105 0 0 0 0 [0,4,2]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 7203 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6977 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 1346 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 105 0 0 0 0 [0,4,2]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6978 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 105 0 0 0 0 [0,4,2]))) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,6,3]))) (DG 2 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6979 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 936 0 1 0 0 [0,1,3,4,6]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1316 0 2 0 0 [0,1,2,5,4,6]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 7206 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6980 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 105 0 0 0 0 [0,4,2]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6981 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6982 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1346 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 7209 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6983 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6984 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6985 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1311 2 0 0 0 [5,4,6,0,3,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6986 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1314 0 2 0 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 7212 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6987 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6988 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6990 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6989 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 1347 0 2 0 0 [0,4,2,3,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 7216 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 6992 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 934 0 1 0 0 [0,6,1,3,5]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 1316 0 2 0 0 [0,1,2,4,3,6]))) (DL 3)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6993 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1310 2 0 0 0 [4,3,6,5,0,2])) (DR 3)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 6994 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 5))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 936 0 2 0 0 [0,1,2,3,5]))) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 933 0 1 0 0 [0,5,1,3,6]))) (DG 2 0)) (DR 5)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 7220 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6995 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6996 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6996 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1347 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6997 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6998 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 7223 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6999 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7000 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 7001 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1309 0 1 0 0 [0,5,1,2,3,6])) (DG 2 1)) (DG 2 0)) (DR 5)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 7002 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 934 0 1 0 0 [0,6,1,2,5]))) (DL 2)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 933 0 2 0 0 [0,2,1,4,3]))) (DL 3)) (DR 2)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 7228 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6582 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6281 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 80 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7042 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7043 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0)) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 7) (DF 2) (DF 2) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 7) (DF 7) (DF 2)) (SB (SW 130 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 1679 2 0 0 0 [4,5,6,0,3,2,1])) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4979 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 8 0)) (DG 6 0)) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 8) (DF 8) (DF 2) (DF 2) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 8) (DF 8) (DF 2)) (SB (SW 130 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 868 0 2 0 0 [3,0,4,5,6])) (DF 3) (DF 3) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 7232 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7046 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7043 2 1 0 0 [6,8,7,2,5,4,3,0,1]))) (DG 5 0)) (DG 4 0)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (SB (SW 130 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1626 1 0 0 0 [7,2,5,4,3,0,6])) (DF 6) (DF 6) (DF 7) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 2) (DF 1) (DF 1) (SB (SW 1677 2 0 0 0 [3,4,6,5,0,2,1])) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4981 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (SB (SW 130 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 8) (DF 6) (DF 6) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 8) (DF 8) (DF 6)) (DF 4) (DF 2) (DF 1) (DF 1) (SB (SW 868 0 2 0 0 [2,0,3,5,6])) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4925 2 1 0 0 [6,8,7,2,5,4,3,1])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 897 1 0 0 0 [7,4,3,0,1])) (DG 4 0)) (DL 2)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (SB (SW 130 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 1) (DF 1) (SB (SW 597 2 0 0 0 [3,6,5,2])) (DF 2) (DF 2) (DF 1))
]
private theorem sl91_ok : checkNarSlice certNarTbl 7235 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7043 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 6 0)) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 1748 0 2 0 0 [0,3,1,2,5,4,6])) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6819 2 1 0 0 [7,8,3,6,5,4,0,2,1]))) (DG 6 0)) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 131 2 0 0 0 [5,4,6])) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4980 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 6 0)) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 589 2 0 0 0 [4,5,3,2])) (DF 3) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4864 2 0 1 0 [6,8,0,2,1,3,5,4]))) (DG 5 0)) (DG 4 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 1) (DF 1) (SB (SW 196 2 0 0 0 [3,4,3,6])) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1368 0 1 0 0 [0,6,1,3,5,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2))
]
private theorem sl92_ok : checkNarSlice certNarTbl 7238 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3621 2 1 0 0 [5,8,7,6,3,0,2]))) (DG 4 0)) (DG 3 0)) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 3) (DF 3) (DF 1) (DF 1) (SB (SW 131 2 0 0 0 [4,3,6])) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 868 0 1 0 0 [5,0,6,4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6720 2 1 0 0 [5,8,7,6,3,4,0,2,1]))) (DG 4 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 6742 2 0 1 0 [5,8,6,7,0,2,1,3,4]))) (DL 5))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (SB (SW 131 2 0 0 0 [4,3,6])) (DF 3) (DF 3) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1679 1 0 0 0 [6,3,4,0,5,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6881 2 1 0 0 [7,8,3,6,5,4,0,2,1])) (DG 2 1)) (DG 6 0)) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 883 1 0 0 0 [7,6,4,0,2])) (DG 5 0)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 28 2 0 0 0 [6,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 607 2 0 0 0 [4,6,3,2])) (DF 3) (DF 3) (DF 1))
]
private theorem sl93_ok : checkNarSlice certNarTbl 7242 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7044 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 1) (DF 1) (SB (SW 175 2 0 0 0 [3,4,6])) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1368 0 1 0 0 [0,6,1,3,5,4])) (DF 2) (DF 2) (DF 2) (DF 6) (DF 8) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7045 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 4) (DF 3) (DF 1) (DF 1) (SB (SW 202 2 0 0 0 [3,3,4,6])) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6813 2 1 0 0 [6,8,7,2,5,4,3,0,1]))) (DG 5 0)) (DG 4 0)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 1) (DF 1) (SB (SW 131 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4982 0 1 2 0 [0,1,2,4,5,6,7,8]))) (DG 5 0)) (DG 4 0)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 1) (DF 1) (SB (SW 870 0 2 0 0 [2,0,3,5,6])) (DF 2) (DF 2) (DF 1))
]
private theorem sl94_ok : checkNarSlice certNarTbl 7245 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6742 2 0 1 0 [5,8,6,7,0,2,1,3,4]))) (DL 5)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1748 0 1 0 0 [0,5,2,1,3,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 885 1 2 0 0 [3,4,5,6,8]))) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 196 2 0 0 0 [3,4,3,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 646 1 0 0 0 [3,5,0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3624 1 2 0 0 [3,5,6,4,8,0,1]))) (DG 6 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 131 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 589 2 0 0 0 [4,5,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 885 1 2 0 0 [3,4,5,6,8]))) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 196 2 0 0 0 [3,4,3,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 646 1 0 0 0 [3,5,0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2))
]
private theorem sl95_ok : checkNarSlice certNarTbl 7249 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6732 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DG 2 1)) (DG 6 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 992 0 1 0 0 [0,2,3,7,4])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 607 2 0 0 0 [4,6,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 886 1 2 0 0 [3,4,5,6,8])) (DG 8 0)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 175 2 0 0 0 [3,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 646 1 0 0 0 [3,5,0,6])) (DF 2) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6719 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 6742 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 1 0 0 0 [2,5])) (DF 5) (DF 6) (DF 5) (SB (SW 131 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 6)) (SB (SW 1677 2 0 0 0 [3,4,6,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3621 1 2 0 0 [2,4,5,3,8,0,1])) (DG 8 0)) (DG 5 0))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 6) (DF 5) (SB (SW 131 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 6)) (SB (SW 868 0 2 0 0 [2,0,3,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1))
]
private theorem sl96_ok : checkNarSlice certNarTbl 7253 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3624 1 2 0 0 [2,4,5,3,8,0,1]))) (DG 5 0))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 131 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 870 0 2 0 0 [2,0,3,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4843 1 2 0 0 [2,4,5,3,6,8,7,1])) (DG 5 1)) (DG 5 0))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 948 0 1 0 0 [0,1,7,3,4]))) (DL 2)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 597 2 0 0 0 [3,6,5,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7023 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DN (SW 105 0 0 0 0 [0,5,2])))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6853 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1479 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1134 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 28 2 0 0 0 [5,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 7257 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3439 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 1490 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 121 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6919 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 1484 1 2 0 0 [2,0,4,1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 126 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7024 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7025 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 105 0 0 0 0 [0,5,2])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 7261 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1118 2 1 0 0 [6,8,7,3,5])) (DG 8 0))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 175 1 0 0 0 [6,3,5])) (DF 2) (DF 2) (DF 2) (DF 6) (DF 8) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1369 0 2 0 0 [0,3,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7061 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 7021 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6933 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 6936 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 7265 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7022 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 7026 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7026 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6941 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1894 0 1 0 0 [6,6,2,1,3,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1894 1 0 0 0 [7,7,5,4,0,6,1,2])) (DN (SW 1902 0 1 0 0 [0,6,2,1,3,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2785 0 2 1 0 [0,2,1,6,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 633 0 1 0 0 [0,6,7,4])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6825 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl100_ok : checkNarSlice certNarTbl 7267 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6826 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 131 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6939 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6826 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl101_ok : checkNarSlice certNarTbl 7270 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7027 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5015 1 2 0 0 [3,5,4,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 589 1 0 0 0 [7,5,6,1])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1295 1 0 0 0 [7,7,5,4,1,2])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [4,7,3,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1295 2 0 0 0 [4,4,7,6,2,1])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [0,4,3])) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [0,1,4])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 7273 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4929 1 0 2 0 [3,4,5,1,2,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6885 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 589 1 0 0 0 [3,5,6,1])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1295 1 0 0 0 [3,7,5,4,1,2])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [4,7,3,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1295 2 0 0 0 [4,4,7,6,2,1])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1704 1 2 0 0 [0,2,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (SB (SW 1461 1 2 0 0 [0,3,2,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (SB (SW 1072 1 2 0 0 [0,3,1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 22 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl103_ok : checkNarSlice certNarTbl 7274 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7704 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 126 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 126 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 126 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2815 0 1 2 0 [0,1,2,3,5,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 724 1 0 0 0 [7,5,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 724 2 0 0 0 [4,7,6,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7028 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 159 1 0 0 0 [3,7,6]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 159 2 0 0 0 [5,4,6]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 7277 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7029 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1357 0 1 0 0 [0,2,1,3,7,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 159 1 0 0 0 [3,7,6]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 105 0 0 0 0 [0,3,1]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7031 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 105 0 0 0 0 [0,3,1]))) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1346 0 1 0 0 [0,6,2,1,3,5])) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 159 1 0 0 0 [3,7,5]))) (DG 1 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7032 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 7280 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7033 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1082 1 0 0 0 [3,7,6,4,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7035 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1081 1 0 0 0 [3,7,5,4,6])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7036 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1347 0 2 0 0 [0,3,1,2,5,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7037 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 105 0 0 0 0 [0,2,1])))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl106_ok : checkNarSlice certNarTbl 7283 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7038 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 105 0 0 0 0 [0,2,1])) (DR 3))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7039 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 159 1 0 0 0 [2,7,5]))) (DG 1 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 159 2 0 0 0 [4,3,6]))) (DL 3)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7040 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1081 1 0 0 0 [2,7,5,3,6])) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 159 1 0 0 0 [2,7,5]))) (DG 1 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 105 0 0 0 0 [0,2,1]))) (DL 3)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 7287 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7040 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 8) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 159 1 0 0 0 [2,7,5]))) (DG 1 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 105 0 0 0 0 [0,2,1]))) (DL 3)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7041 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,2,1])) (DR 3)) (DL 3)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6987 1 2 0 0 [2,4,5,3,7,8,6,0,1]))) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1059 1 0 0 0 [2,7,5,3,6])) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [2,7,5])) (DG 1 1)) (DG 1 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl108_ok : checkNarSlice certNarTbl 7290 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2686 0 1 2 0 [0,1,2,3,5,8])) (DN (SW 2556 0 1 2 0 [1,2,3,5,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2556 0 2 1 0 [1,3,2,8,5])) (DN (SW 2287 0 1 2 0 [0,2,3,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1572 1 2 0 0 [0,2,3,4,5,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 575 0 2 0 0 [0,1,3,7])) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 56 1 0 0 0 [7,5])) (DF 3) (DF 7) (DF 3)) (DF 8) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 90 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2565 1 0 2 0 [4,3,5,1,8]))))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 56 0 0 0 0 [6,1])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (SB (SW 24 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 42 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 7293 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2565 1 0 2 0 [4,3,5,1,8]))))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 56 0 0 0 0 [6,1])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (SB (SW 24 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 42 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2319 0 1 2 0 [0,1,2,3,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 8) (DF 6) (DF 3) (SB (SW 69 0 0 0 0 [7,0,3])) (DF 3) (DF 8) (DF 6)) (DF 6) (DF 5) (DF 5) (DF 2) (SB (SW 69 0 0 0 0 [4,0,2])) (DF 2) (DF 5) (DF 5)) (SB (SW 154 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2567 1 0 2 0 [4,3,5,1,8])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5)) (DF 5) (DF 4) (DF 4) (DF 2) (DF 5) (DF 2) (DF 4) (DF 4)) (SB (SW 42 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2567 1 0 2 0 [4,3,5,1,8])) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 5) (DF 4) (DF 4) (DF 2) (DF 5) (DF 2) (DF 4) (DF 4)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 7296 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 6967 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 180 1 0 0 0 [2,0,2,3])) (DF 0) (DF 0) (SB (SW 169 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6716 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6719 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6720 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 6742 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1676 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1606 1 2 0 0 [0,2,3,4,1,5,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 0 0 0 0 [0,3])) (DF 3) (DF 7) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 7)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4))
]
private theorem sl111_ok : checkNarSlice certNarTbl 7300 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5331 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3621 0 2 1 0 [0,1,3,2,8,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 868 1 2 0 0 [0,2,1,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 44 2 0 0 0 [1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 884 0 2 0 0 [0,1,3,6,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 884 0 2 0 0 [0,1,3,6,8])) (DG 8 0)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (DF 8) (DF 3) (DF 6) (DF 3) (SB (SW 866 1 0 0 0 [6,4,5,0,3])) (DF 3) (DF 3) (DF 6)) (SB (SW 98 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (SB (SW 98 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 7302 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4827 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3621 0 2 1 0 [0,1,3,2,8,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 868 1 2 0 0 [0,2,1,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 44 2 0 0 0 [1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 8)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 4) (DF 2) (SB (SW 902 2 0 0 0 [4,6,5,0,2])) (DF 2) (DF 2) (DF 4)) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2681 0 1 2 0 [0,1,2,3,5,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 1262 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 44 1 0 0 0 [0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 3) (DF 8) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5))
]
private theorem sl113_ok : checkNarSlice certNarTbl 7304 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7552 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3624 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (SB (SW 870 1 2 0 0 [0,2,1,5,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 2 0 0 [0,1,3,6,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 2 0 0 [0,1,3,6,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (SB (SW 866 1 0 0 0 [6,4,5,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 196 2 0 0 0 [1,4,1,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4829 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3624 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 870 1 2 0 0 [0,2,1,4,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 7307 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 884 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 4) (DF 2) (SB (SW 669 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 4)) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 2 0 0 [0,1,3,6,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 902 1 0 0 0 [6,5,4,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)) (SB (SW 196 2 0 0 0 [1,4,1,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 7310 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6717 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6732 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1326 1 0 0 0 [4,6,5,7,2,1])) (DN (SW 607 1 0 0 0 [4,6,7,2]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 869 1 2 0 0 [0,2,1,5,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1607 1 2 0 0 [0,2,3,4,5,1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 81 1 0 0 0 [0,1,3])) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4))
]
private theorem sl116_ok : checkNarSlice certNarTbl 7312 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6718 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4843 0 2 1 0 [0,1,3,2,6,7,8,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1286 1 0 0 0 [7,5,6,2,3,1])) (DN (SW 948 1 0 0 0 [4,5,6,2,1]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 869 1 2 0 0 [0,2,1,4,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1611 1 2 0 0 [0,2,3,4,1,6,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 80 1 0 0 0 [0,3,2])) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4830 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1047 0 1 0 0 [7,1,2,6,5])) (DG 5 0)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 882 1 2 0 0 [0,2,3,1,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 44 1 0 0 0 [0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [0,2])) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5))
]
private theorem sl117_ok : checkNarSlice certNarTbl 7313 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5332 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 882 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 44 1 0 0 0 [0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1064 1 0 0 0 [7,5,4,6,1])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,4,5])) (DN (SW 884 0 1 0 0 [0,1,2,4,5])))) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 978 1 0 0 0 [8,5,7,2,1])) (DF 3)) (DF 5) (DF 2) (DF 4) (DF 2) (SB (SW 648 0 2 0 0 [0,2,4,6])) (DF 2) (DF 2) (DF 4)) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 7315 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6721 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 4864 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 8 0)) (DL 6))) (DG 2 0))) (DL 0))) (SB (SW 1237 1 2 0 0 [0,1,3,4,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 108 2 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 6) (DF 7) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 6) (DF 6) (DF 6)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 3) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,3,4])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 8) (DF 6) (DF 6) (DF 7) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 2) (DF 3) (DF 2) (SB (SW 98 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (DF 3)) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 884 0 1 0 0 [0,1,2,3,4]))) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 3) (DF 2) (SB (SW 196 2 0 0 0 [3,4,3,6])) (DF 2) (DF 2) (DF 3)) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 7317 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,3,4])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 978 1 0 0 0 [7,4,6,2,1])) (DF 5) (DF 5) (DF 5)) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 3) (DF 2) (SB (SW 923 2 0 0 0 [3,6,5,0,2])) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,3,4])) (DG 5 1))) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1666 0 1 0 0 [6,0,1,2,7,3,4])) (DF 5)) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 3) (DF 2) (SB (SW 649 0 2 0 0 [0,2,3,5])) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,3,4])) (DG 5 1))) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (SB (SW 1666 0 1 0 0 [6,0,1,2,7,3,4])) (DF 5)) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 3) (DF 2) (SB (SW 649 0 2 0 0 [0,2,3,5])) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 884 0 1 0 0 [0,1,2,3,4])))) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 3) (DF 2) (DF 8) (DF 2) (DF 2) (DF 3))
]
private theorem sl120_ok : checkNarSlice certNarTbl 7320 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,3,4])) (DG 8 0)) (DL 5)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 3) (DF 2) (SB (SW 985 0 2 0 0 [0,2,3,5,6])) (DF 2) (DF 2) (DF 3)) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 6) (SB (SW 98 1 0 0 0 [6,3,4])) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 4834 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 3 0)) (DG 2 0))) (DL 0))) (SB (SW 1212 2 1 0 0 [3,4,6,5,0,1])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DN (SW 44 1 0 0 0 [0,1])) (DG 4 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 176 2 0 0 0 [3,6,7])) (DF 2) (DF 2) (DF 3)) (DF 5) (SB (SW 196 0 0 0 0 [5,0,5,1])) (DF 4) (DF 4) (DF 6) (DF 5) (DF 8) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 4834 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 3 0)) (DG 2 0))) (DL 0))) (SB (SW 1284 1 2 0 0 [0,1,2,3,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DN (SW 44 1 0 0 0 [0,1])) (DG 4 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 176 2 0 0 0 [3,6,7])) (DF 2) (DF 2) (DF 3)) (DF 6) (SB (SW 196 0 0 0 0 [5,0,5,1])) (DF 4) (DF 4) (DF 6) (DF 5) (DF 8) (DF 4))
]
private theorem sl121_ok : checkNarSlice certNarTbl 7324 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 4 1) (DN (SW 6723 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 3 0)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 7) (DF 2) (DF 2) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4848 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4835 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 4839 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4839 0 2 1 0 [0,1,3,2,7,8,4,5])) (DN (SW 6745 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6725 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6733 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 907 1 0 0 0 [4,5,6,2,1])) (DN (SW 1247 0 1 0 0 [0,6,1,2,4,5]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 7327 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6724 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 6734 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 907 1 0 0 0 [4,5,7,2,1])) (DN (SW 1247 0 1 0 0 [0,7,1,2,4,5]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [5,8,6,0,1])) (DN (SW 583 1 2 0 0 [3,4,5,8]))) (DG 4 0)) (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [5,8,6,0,1])) (DN (SW 926 2 1 0 0 [5,8,7,3,4]))) (DG 4 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 106 0 0 0 0 [7,0,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 669 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 106 1 0 0 0 [0,2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 7331 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 669 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2686 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1076 1 2 0 0 [0,2,3,4,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6724 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 907 1 0 0 0 [4,5,7,2,1]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 131 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 7334 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6725 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 907 1 0 0 0 [4,5,6,2,1]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 131 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1473 1 0 0 0 [8,6,5,7,2,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 670 0 2 0 0 [0,2,3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4837 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1048 0 1 0 0 [7,1,2,6,5]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 722 1 2 0 0 [0,2,4,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 7337 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4836 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1473 0 1 0 0 [6,3,1,7,4,5])) (DF 3) (DF 3) (DF 3)) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 930 2 1 0 0 [1,5,0,2,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DN (SW 885 0 1 0 0 [0,1,2,4,5]))))) (DG 2 0))) (DL 0))) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1473 1 0 0 0 [8,6,5,7,2,1])) (DF 3)) (SB (SW 648 0 2 0 0 [0,2,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 2 0 0 [0,1,3,6,8])) (DG 8 0)))) (DG 2 0))) (DL 0))) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (SB (SW 669 0 1 0 0 [0,3,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (SB (SW 175 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 887 0 2 0 0 [0,1,3,6,8]))))) (DG 2 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 131 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 7340 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (SB (SW 1473 1 0 0 0 [8,6,5,7,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4840 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0)))) (DG 2 0))) (DL 0))) (DF 5) (SB (SW 131 1 0 0 0 [3,6,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (SB (SW 131 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 885 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 196 2 0 0 0 [3,4,3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 196 1 0 0 0 [0,1,0,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [6,8,7,0,1])) (DN (SW 2556 1 0 2 0 [4,3,5,1,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 30 2 0 0 0 [5,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 1062 2 1 0 0 [4,5,0,1,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 7344 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 2561 1 0 2 0 [4,3,5,1,8])) (DG 8 0)))) (DG 2 0))) (DL 0))) (DF 5) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (SB (SW 1464 1 2 0 0 [0,1,2,3,4,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6730 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 589 1 0 0 0 [4,6,7,2])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1438 0 2 0 0 [4,2,1,3,5,7])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1703 1 2 0 0 [2,0,3,4,1,1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [0,1,3])) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 2 (BP 2 (DN (SW 163 2 0 0 0 [0,1,3])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 7348 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 2 0 0 [0,1,3,6,8])) (DG 8 0))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1475 0 2 0 0 [4,1,3,5,7,8])) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 670 0 1 0 0 [0,3,2,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (SB (SW 175 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (SB (SW 175 2 0 0 0 [1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 6740 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 2 1)) (DG 2 0))) (DL 0))) (SB (SW 1299 1 2 0 0 [0,1,2,3,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DN (SW 66 2 0 0 0 [6,4])) (DG 4 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1083 0 2 0 0 [3,4,5,6,7])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6741 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (SB (SW 1298 1 2 0 0 [0,1,2,3,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 108 2 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 7) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1064 2 0 0 0 [4,7,6,3,1])) (DF 2) (DF 2) (DF 2))
]
private theorem sl129_ok : checkNarSlice certNarTbl 7350 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 1 0 0 [0,1,2,4,5])) (DN (SW 886 0 1 0 0 [0,1,2,4,5])))) (DG 5 0)))) (DL 0))) (DF 3) (SB (SW 176 1 0 0 0 [8,6,5])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1475 0 1 0 0 [7,1,2,8,6,5])) (DF 3)) (DF 2) (SB (SW 648 0 2 0 0 [0,2,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 887 0 2 0 0 [0,1,3,6,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 887 0 2 0 0 [0,1,3,6,8]))))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 729 0 2 0 0 [4,3,5,8])) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 202 2 0 0 0 [1,1,4,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 3) (SB (SW 1475 0 1 0 0 [7,1,2,8,6,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 7) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 7353 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6746 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 4861 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 8 0)) (DL 6))))) (DL 0))) (SB (SW 993 2 1 0 0 [4,5,6,0,2])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 108 2 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 6) (DF 5) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 6) (DF 6)) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1064 2 0 0 0 [4,7,6,3,1])) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 4 1) (DN (SW 4853 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 3 0)))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 4859 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DN (SW 206 2 0 0 0 [4,3,6,7])) (DG 7 0)))) (DL 0)))) (DF 2)) (SB (SW 771 1 2 0 0 [0,2,4,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 196 0 0 0 0 [5,0,5,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4))
]
private theorem sl131_ok : checkNarSlice certNarTbl 7356 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4860 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 202 2 0 0 0 [3,3,4,7])) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4856 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 8 0)) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4857 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 8 0)) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 3633 0 1 2 0 [0,1,2,3,5,6,8])) (DG 8 0))) (DG 2 1)))) (DL 0))) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DN (SW 66 2 0 0 0 [6,4])) (DG 4 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 2) (SB (SW 1083 0 2 0 0 [3,4,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl132_ok : checkNarSlice certNarTbl 7359 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4858 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 108 2 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 1064 2 0 0 0 [4,7,6,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6756 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DL 2))) (DL 0))) (SB (SW 1751 1 2 0 0 [0,1,2,3,4,5,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 108 1 0 0 0 [0,2,1])) (DG 5 0)) (DG 3 0)) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 6) (DF 7) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 3) (SB (SW 98 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 1 0 0 0 [2,4,3,0,1])) (DN (SW 583 1 2 0 0 [2,5,6,8]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [6,8,7,0,1])) (DN (SW 927 1 2 0 0 [2,4,5,6,8]))) (DG 5 0))) (DL 2))) (DL 0))) (SB (SW 1061 1 2 0 0 [0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl133_ok : checkNarSlice certNarTbl 7363 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4906 0 2 1 0 [0,2,1,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (SB (SW 1605 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1605 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3439 2 0 1 0 [7,8,2,1,5,3]))) (DG 2 0))))) (DL 0))) (SB (SW 1490 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1605 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 348 0 2 0 0 [3,2,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4907 0 2 1 0 [0,2,1,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (SB (SW 1605 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1605 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 348 0 2 0 0 [3,2,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4910 0 2 1 0 [0,2,1,7,8,3,5,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 1228 1 0 0 0 [7,7,5,3,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1228 1 2 0 0 [0,0,2,4,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1353 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl134_ok : checkNarSlice certNarTbl 7366 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4911 0 2 1 0 [0,2,1,7,8,3,5,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 1228 1 0 0 0 [7,7,5,3,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1228 1 2 0 0 [0,0,2,4,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1353 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (SB (SW 348 0 2 0 0 [3,2,7])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6809 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6813 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 7) (DF 2) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 7)) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4892 0 2 1 0 [0,2,8,7,3,4,6,5])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 8) (DF 2) (DF 8) (DF 2) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 8)) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3))
]
private theorem sl135_ok : checkNarSlice certNarTbl 7370 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6811 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5339 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6812 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 895 1 0 0 0 [7,5,4,1,2])) (DG 5 0)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3))
]
private theorem sl136_ok : checkNarSlice certNarTbl 7373 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4886 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 8 0))) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 131 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3)) (SB (SW 176 2 0 0 0 [1,6,7])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6817 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6819 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1627 1 0 0 0 [7,2,5,4,3,6,0])) (DF 6) (DF 6) (DF 7) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 1) (DF 2) (DF 1) (SB (SW 131 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3669 0 1 2 0 [0,1,2,4,5,6,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 8) (DF 6) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 6) (DF 6) (DF 8)) (DF 4) (DF 1) (DF 2) (DF 1) (SB (SW 131 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2))
]
private theorem sl137_ok : checkNarSlice certNarTbl 7376 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3670 0 1 2 0 [0,1,2,4,5,6,8]))) (DG 5 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 8)) (DF 4) (DF 1) (DF 2) (DF 1) (SB (SW 131 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6818 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 893 1 0 0 0 [7,4,3,6,1])) (DG 4 0)) (DG 1 0))) (DL 0)))) (DF 5) (DF 5) (DF 5)) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 2) (DF 1) (SB (SW 131 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6822 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 2280 0 1 2 0 [0,1,2,3,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6825 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 3683 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl138_ok : checkNarSlice certNarTbl 7379 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6822 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 2280 0 1 2 0 [0,1,2,3,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6826 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 3683 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 2708 0 1 2 0 [0,1,2,4,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2708 0 2 1 0 [0,2,1,8,5,4])) (DN (SW 2287 0 1 2 0 [0,1,2,4,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1572 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4835 1 0 2 0 [3,5,4,6,0,1,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 583 0 1 0 0 [0,1,3,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 30 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl139_ok : checkNarSlice certNarTbl 7382 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6724 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,1,3,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 907 0 1 0 0 [0,1,7,4,5])) (DN (SW 583 0 1 0 0 [0,1,3,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6725 1 0 2 0 [2,4,3,5,0,1,6,8,7])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 907 0 1 0 0 [0,1,7,3,4])) (DN (SW 583 0 1 0 0 [0,1,2,4]))) (DG 1 0))) (DL 0)))) (DF 5) (DF 5) (DF 5)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2708 0 2 1 0 [0,2,1,8,5,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1073 1 2 0 0 [0,3,1,5,7])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 131 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl140_ok : checkNarSlice certNarTbl 7385 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2280 0 2 1 0 [0,2,1,6,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 131 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2711 0 2 1 0 [0,2,1,6,8,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 907 0 1 0 0 [0,1,7,3,4])) (DN (SW 583 0 1 0 0 [0,1,7,4]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 29 2 0 0 0 [5,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6839 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 160 1 0 0 0 [7,7,4])) (DF 2) (DF 2) (DF 2)) (SB (SW 160 1 0 0 0 [0,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1))
]
private theorem sl141_ok : checkNarSlice certNarTbl 7388 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6845 0 2 1 0 [0,2,1,6,7,8,3,4,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (TR (D (BS 0 (DL 3) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1582 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1582 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6852 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1479 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 1134 2 1 0 0 [1,7,0,4,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 28 2 0 0 0 [5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6854 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1054 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 7391 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6840 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1574 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1574 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1574 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 7394 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6841 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1574 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1574 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1574 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 7395 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6843 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1574 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1574 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1574 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 7396 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6844 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1574 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1574 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1574 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 4921 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 4922 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl146_ok : checkNarSlice certNarTbl 7397 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,8])) (DG 2 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,7])) (DG 2 1)) (BP 2 (DN (SW 3363 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 2) (DF 2) (SB (SW 26 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3491 1 2 0 0 [3,5,6,4,8,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 577 2 0 0 0 [4,5,3,2])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 1 2 0 0 [5,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 278 1 2 0 0 [3,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (SB (SW 577 2 0 0 0 [4,6,3,2])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl147_ok : checkNarSlice certNarTbl 7400 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 2 1 0 0 [8,7,4])) (DR 5)) (BP 2 (DN (SW 3497 2 0 1 0 [5,8,6,7,0,1,3])) (DR 5))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,7])) (DR 5)) (BP 2 (DN (SW 809 2 1 0 0 [5,8,7,2,4])) (DR 5))) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 180 1 0 0 0 [6,2,6,4])) (DF 5) (DF 5) (SB (SW 26 0 0 0 0 [0,5])) (DF 5) (DF 5) (DF 5)) (DF 1) (SB (SW 686 2 0 0 0 [3,5,4,0])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6878 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 4925 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1260 1 2 0 0 [0,3,4,5,1,7])) (DN (SW 897 1 2 0 0 [0,4,5,1,7]))) (DL 1)) (DG 4 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 1182 1 0 0 0 [7,3,6,5,4,0])) (DF 2) (DF 2) (SB (SW 130 1 0 0 0 [3,7,6])) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 869 2 0 0 0 [4,5,3,0,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl148_ok : checkNarSlice certNarTbl 7403 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5352 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1063 1 2 0 0 [0,4,5,1,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 882 2 0 0 0 [4,5,6,3,1])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5351 0 2 1 0 [0,2,1,6,8,7,3,5])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (SB (SW 98 1 0 0 0 [6,3,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1063 2 1 0 0 [1,7,6,0,4])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1298 0 2 0 0 [3,0,1,2,5,6])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5353 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0))) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1064 1 2 0 0 [0,4,5,1,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 930 0 2 0 0 [3,1,4,5,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl149_ok : checkNarSlice certNarTbl 7405 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6879 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 896 1 0 0 0 [7,5,4,0,2])) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1261 1 2 0 0 [0,3,4,5,1,7])) (DR 1)) (DL 1)) (DG 4 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 688 0 2 0 0 [0,1,2,6])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6880 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 6881 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1276 1 2 0 0 [0,3,4,5,7,6])) (DN (SW 883 1 2 0 0 [0,2,4,5,6]))) (DG 4 0)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 1182 1 0 0 0 [7,2,5,4,3,0])) (DF 6) (DF 6) (SB (SW 28 0 0 0 0 [0,6])) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 869 2 0 0 0 [3,4,2,0,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl150_ok : checkNarSlice certNarTbl 7408 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4926 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1277 1 2 0 0 [0,3,4,6,5,7])) (DG 7 0)) (DG 4 0)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 6) (DF 8) (SB (SW 98 1 0 0 0 [7,2,4])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 882 2 0 0 0 [3,5,6,2,1])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4929 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6885 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 589 0 1 0 0 [0,2,7,4])) (DN (SW 1295 0 1 0 0 [0,6,2,1,4,5]))) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [1,6,0,4])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 1295 2 1 0 0 [1,1,6,7,4,3])) (DR 1)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1704 0 2 0 0 [3,0,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl151_ok : checkNarSlice certNarTbl 7410 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6730 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6887 0 2 1 0 [0,2,1,7,8,3,4,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 589 0 1 0 0 [0,2,7,4])) (DN (SW 1297 0 1 0 0 [0,2,1,4,6,5]))) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1438 1 2 0 0 [0,3,4,5,1,7])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 1901 2 1 0 0 [1,1,7,0,0,5,3,4])) (DR 1)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1703 0 2 0 0 [0,3,1,2,4,4,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 91 0 0 0 0 [3,0,2])) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 2 (BP 2 (DN (SW 163 2 0 0 0 [1,0,3])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl152_ok : checkNarSlice certNarTbl 7412 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4929 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6886 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 589 0 1 0 0 [0,2,7,3])) (DN (SW 1295 0 1 0 0 [0,6,2,1,3,5]))) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [1,6,0,4])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 1295 2 1 0 0 [1,1,6,7,4,2])) (DR 1)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1704 0 2 0 0 [3,0,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7062 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6882 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6882 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6889 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1439 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 1893 1 2 0 0 [0,0,3,4,1,1,7,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1893 2 1 0 0 [1,1,6,7,0,0,4,3])) (DN (SW 1902 1 2 0 0 [0,0,3,4,1,1,7,6]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl153_ok : checkNarSlice certNarTbl 7413 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2123 1 2 0 0 [3,5,8,1])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 598 1 2 0 0 [3,5,7,8])) (DG 8 0)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1439 1 2 0 0 [0,3,4,1,6,5])) (DG 7 0)) (DL 1)) (BS 2 (BP 2 (DN (SW 598 1 2 0 0 [0,4,6,7])) (DG 7 0)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6824 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 2711 1 0 2 0 [3,4,5,0,2,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4930 0 2 1 0 [0,2,1,6,8,7,4,5])) (DN (SW 3739 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 907 1 2 0 0 [0,4,1,6,7])) (DN (SW 583 1 2 0 0 [0,4,1,7]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1247 2 1 0 0 [1,1,7,6,0,4])) (DN (SW 926 2 1 0 0 [1,7,6,0,4]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl154_ok : checkNarSlice certNarTbl 7415 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6725 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DN (SW 6733 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 583 2 1 0 0 [7,8,3,5])) (DN (SW 926 1 2 0 0 [3,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 907 2 1 0 0 [1,7,0,5,4])) (DN (SW 1247 1 2 0 0 [0,0,4,5,1,7]))) (DL 1)) (BS 2 (BP 2 (DN (SW 583 2 1 0 0 [1,7,0,4])) (DN (SW 926 1 2 0 0 [0,4,5,1,7]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4928 0 1 2 0 [0,1,2,4,5,6,7,8])) (DN (SW 2711 1 0 2 0 [3,4,6,0,2,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2761 0 2 1 0 [0,2,1,8,7,5])) (DN (SW 2762 0 1 2 0 [0,1,2,5,6,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1048 2 1 0 0 [1,7,6,3,4])) (DN (SW 583 1 2 0 0 [0,5,1,7]))) (DL 1)) (BS 2 (BP 2 (DN (SW 583 2 1 0 0 [1,6,0,4])) (DN (SW 928 2 1 0 0 [1,7,6,3,4]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl155_ok : checkNarSlice certNarTbl 7417 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4928 0 1 2 0 [0,1,2,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2761 0 2 1 0 [0,2,1,8,7,5]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (SB (SW 30 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1360 2 1 0 0 [1,7,6,0,0,4])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3378 2 1 0 0 [7,6,5,4,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 6883 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 907 1 2 0 0 [0,4,1,6,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1247 2 1 0 0 [1,1,7,6,0,4]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 29 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3378 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2761 0 2 1 0 [0,2,1,8,7,4]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1360 2 1 0 0 [1,7,6,0,0,3])) (DF 0) (DF 0) (DF 0)) (SB (SW 29 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl156_ok : checkNarSlice certNarTbl 7419 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4929 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 589 0 1 0 0 [0,2,7,3])) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [1,6,0,4])) (DR 1)) (DL 1)) (DG 3 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6724 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 6734 1 0 2 0 [2,4,3,5,0,1,6,8,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 583 2 1 0 0 [6,8,2,4])) (DN (SW 926 1 2 0 0 [2,4,5,6,8]))) (DG 5 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 907 2 1 0 0 [5,7,0,4,3])) (DN (SW 1247 1 2 0 0 [0,0,3,4,5,7]))) (DG 4 0)) (BS 2 (BP 2 (DN (SW 583 2 1 0 0 [5,7,0,3])) (DN (SW 926 1 2 0 0 [0,3,4,5,7]))) (DG 4 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl157_ok : checkNarSlice certNarTbl 7422 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4837 1 2 0 0 [2,4,5,3,8,6,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 2764 0 1 2 0 [0,1,4,5,6,8]))) (DG 5 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 1048 1 2 0 0 [0,3,4,5,7]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 925 1 2 0 0 [0,3,4,5,7]))) (DG 4 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 30 1 0 0 0 [2,7])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4931 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 4068 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1770 0 1 0 0 [0,6,2,1,7,4,5])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1459 2 0 0 0 [4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1459 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6888 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (BP 2 (DG 2 1) (DN (SW 3812 0 1 2 0 [0,1,2,4,5,7,8])))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (SB (SW 1704 0 1 0 0 [6,0,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 7424 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 6 1)) (BP 2 (DG 2 1) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 401 1 2 0 0 [3,5,6]))) (BP 2 (DG 2 1) (DN (SW 1117 2 1 0 0 [7,8,3,6,5])))) (DG 5 0))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 1 0 0 0 [5,6])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1548 1 2 0 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 202 2 0 0 0 [4,4,5,6])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 5) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DG 7 0))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 288 2 1 0 0 [6,7,5]))) (BP 2 (DG 2 1) (DN (SW 1103 2 1 0 0 [6,8,7,3,5])))) (DG 5 0))) (DR 0)) (DL 0))) (SB (SW 175 1 0 0 0 [6,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1128 2 1 0 0 [1,7,6,3,4])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (DF 5) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 476 2 0 0 0 [8,6,1]))) (BP 2 (DG 3 1) (DN (SW 4613 2 0 1 0 [8,6,7,3,1,2,5])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 7427 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 605 0 2 0 0 [0,1,3,6]))) (BP 2 (DG 3 1) (DN (SW 1329 0 2 0 0 [0,1,3,5,6,8])))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DN (SW 1329 0 2 0 0 [0,1,3,5,6,8]))))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 7) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 98 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 476 2 1 0 0 [8,7,4]))) (BP 2 (DG 3 1) (DN (SW 7052 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [6,4])) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 202 2 0 0 0 [1,1,4,6])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 7055 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 476 2 0 0 0 [8,6,1]))) (BP 2 (DG 4 1) (DN (SW 4996 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 3 0))) (DG 1 0)) (DL 0))) (DF 3) (DF 7) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [5,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl160_ok : checkNarSlice certNarTbl 7430 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 7058 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 202 2 0 0 0 [3,3,4,7])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5083 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7135 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7141 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7141 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1920 0 1 0 0 [6,6,2,1,7,7,4,5])) (DN (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (DL 3))) (DL 0)))) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 3) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 3) (DF 3) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (SB (SW 1700 1 2 0 0 [0,3,4,1,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 7434 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1987 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 328 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DN (SW 2020 1 2 0 0 [5,4,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2020 2 1 0 0 [8,7,4])) (DG 2 1)) (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 1413 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3363 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1))) (DG 1 1)))) (DL 0))) (SB (SW 1413 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (SB (SW 21 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl162_ok : checkNarSlice certNarTbl 7436 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 401 1 2 0 0 [3,4,5]))) (BP 2 (DG 2 1) (DN (SW 1117 2 1 0 0 [6,8,3,5,4])))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1117 2 1 0 0 [6,8,3,5,4])))) (DG 4 0)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 4 0)) (BP 1 (DN (SW 66 1 0 0 0 [4,5])) (DG 4 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (SB (SW 202 2 0 0 0 [3,3,4,6])) (DF 1) (DF 1) (DF 5) (DF 3) (DF 4) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7156 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4047 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 53 1 0 0 0 [3,5])) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 1 0 0 0 [3,5])) (DG 1 1)))) (DL 0)))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 53 2 0 0 0 [5,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 53 2 0 0 0 [5,7])) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 1120 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 7438 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7063 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1479 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1367 0 2 0 0 [0,3,1,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 28 2 0 0 0 [5,1])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7061 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6933 2 0 1 0 [6,7,8,0,2,1,3,5,4]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6933 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 6936 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6933 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6936 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6936 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6943 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 7440 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6914 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1466 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1419 1 0 0 0 [3,7,5,4,0,6]))) (SB (SW 1466 2 0 0 0 [4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1419 2 0 0 0 [5,4,7,6,0,3]))) (SB (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7574 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1419 1 0 0 0 [3,7,5,4,0,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1474 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1585 0 2 0 0 [3,1,2,4,6,7]))) (SB (SW 1419 1 2 0 0 [2,0,3,4,5,1])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7702 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 7442 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3378 2 1 0 0 [8,7,5,4,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 7026 2 0 1 0 [6,7,8,0,2,1,3,5,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1439 1 2 0 0 [0,3,4,1,7,6]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1894 2 1 0 0 [1,1,6,7,0,0,4,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 29 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7049 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7046 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 7042 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DN (SW 7043 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 1624 0 1 0 0 [7,0,3,1,2,4,6])) (DF 7) (DF 7) (SB (SW 130 0 0 0 0 [0,7,3])) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 7) (DF 7) (DF 7)) (SB (SW 1623 0 2 0 0 [4,0,2,1,3,5,6])) (DF 4) (DF 4) (SB (SW 130 0 0 0 0 [0,4,2])) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1676 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 7445 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7598 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4979 1 0 2 0 [4,5,6,0,1,3,7,8])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 8) (DF 8) (DF 8)) (SB (SW 1883 0 2 0 0 [4,0,2,1,3,5,6,7])) (DF 4) (DF 4) (SB (SW 130 0 0 0 0 [0,4,2])) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 868 1 2 0 0 [0,2,1,5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7050 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4981 1 0 2 0 [4,5,0,1,3,7,6,8])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 1625 0 2 0 0 [4,0,2,1,3,6,7])) (DF 4) (DF 4) (SB (SW 130 0 0 0 0 [0,4,2])) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 8) (DF 8) (DF 8)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 868 1 2 0 0 [0,2,1,4,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7051 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 7) (DF 7) (DF 8) (SB (SW 1751 0 1 0 0 [0,3,1,2,4,6,5])) (DF 7) (DF 7) (DF 7)) (DF 5) (DF 4) (DF 4) (DF 5) (SB (SW 98 2 0 0 0 [4,5,6])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 7447 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7599 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 8) (DF 8) (DF 8)) (DF 5) (DF 4) (DF 4) (DF 5) (SB (SW 1283 2 0 0 0 [4,6,5,0,2,1])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4988 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 8) (DF 8) (DF 8)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1262 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7600 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4980 1 0 2 0 [4,5,6,0,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 8) (DF 3) (DF 8)) (SB (SW 1587 0 2 0 0 [4,0,2,1,3,5,6])) (DF 4) (DF 4) (DF 6) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 870 1 2 0 0 [0,2,1,5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 7450 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4992 0 2 1 0 [0,1,3,6,8,7,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4982 1 0 2 0 [4,5,0,1,3,7,6,8]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 450 0 2 0 0 [2,3,6])) (DF 4) (DF 4) (DF 7) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 870 1 2 0 0 [0,2,1,4,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4989 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 904 1 2 0 0 [0,3,1,5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4990 0 1 2 0 [0,1,2,3,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 5) (DF 5) (DF 5)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 3) (DF 8) (DF 3) (DF 8)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 904 1 2 0 0 [0,3,1,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 7453 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 476 2 0 0 0 [8,6,1]))) (BP 2 (DG 3 1) (DN (SW 4613 2 0 1 0 [8,6,7,3,1,2,5])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 476 2 1 0 0 [8,7,4]))) (BP 2 (DG 3 1) (DN (SW 7052 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [6,4])) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 202 2 0 0 0 [1,1,4,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7610 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 6) (DF 6) (DF 8) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 3) (DF 3) (DF 4) (SB (SW 98 2 0 0 0 [3,4,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 7456 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4991 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 8)) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1076 1 2 0 0 [0,2,3,4,1])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 2560 1 0 2 0 [4,3,5,1,8])) (DG 8 0)))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1464 1 2 0 0 [0,1,2,3,4,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 476 2 0 0 0 [8,6,1]))) (BP 2 (DG 4 1) (DN (SW 4996 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 3 0))) (DG 1 0)) (DL 0))) (DF 3) (DF 7) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [5,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl171_ok : checkNarSlice certNarTbl 7459 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 3 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 3 1) (DN (SW 4998 0 2 1 0 [0,1,3,2,6,8,7,5])))) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 202 2 0 0 0 [4,4,5,7])) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 202 2 0 0 0 [1,1,4,6])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 7058 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 202 2 0 0 0 [3,3,4,7])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 401 1 2 0 0 [3,4,5]))) (BP 2 (DG 2 1) (DN (SW 1117 2 1 0 0 [6,8,3,5,4])))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1117 2 1 0 0 [6,8,3,5,4])))) (DG 4 0)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 4 0)) (BP 1 (DN (SW 66 1 0 0 0 [4,5])) (DG 4 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (SB (SW 202 2 0 0 0 [3,3,4,6])) (DF 1) (DF 1) (DF 5) (DF 3) (DF 4) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 7462 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DG 7 0))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 288 2 1 0 0 [5,7,4]))) (BP 2 (DG 2 1) (DN (SW 1103 2 1 0 0 [5,8,7,3,4])))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1103 2 1 0 0 [5,8,7,3,4])))) (DG 4 0)))) (DL 0))) (DF 4) (DF 7) (DF 1) (DF 1) (DF 7) (DF 3) (DF 4) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)) (SB (SW 175 1 0 0 0 [6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6296 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7026 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1439 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1894 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 29 2 0 0 0 [5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl173_ok : checkNarSlice certNarTbl 7465 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7021 1 2 0 0 [3,5,4,6,8,7,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 211 1 0 0 0 [3,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 769 1 0 0 0 [7,4,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (SB (SW 769 1 2 0 0 [0,4,1,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7065 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1583 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1570 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1583 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1570 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1585 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 7468 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7066 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1584 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1571 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1583 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1583 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7066 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1483 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1571 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1583 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1583 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl175_ok : checkNarSlice certNarTbl 7471 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7594 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7595 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5400 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4055 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4055 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3358 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,4,6,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (BP 1 (DN (SW 1917 0 1 0 0 [6,6,2,1,3,7,4,5])) (DG 5 0))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 8) (SB (SW 887 0 2 0 0 [3,1,2,4,7])) (DF 1) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,6,7])) (DF 5) (SB (SW 1000 0 2 0 0 [0,3,1,2,4])) (DF 1)) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1911 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 7473 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7642 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7595 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4055 0 1 2 0 [0,1,2,4,5,7,8])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4055 1 0 2 0 [3,4,5,1,2,8,7])))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (SB (SW 1054 0 1 0 0 [6,2,1,7,5])) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1730 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1730 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 7474 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7595 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4055 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4055 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3375 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1596 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1596 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5319 0 2 1 0 [0,1,3,2,5,8,7,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 0 0 0 0 [0,5,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (SB (SW 133 2 0 0 0 [3,1,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5324 0 1 2 0 [0,1,2,3,4,6,7,8])))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1325 1 2 0 0 [0,2,3,1,5,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl178_ok : checkNarSlice certNarTbl 7475 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5324 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5318 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1755 0 1 0 0 [0,3,1,2,4,5,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 133 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5321 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 3 1)))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1768 0 1 0 0 [0,3,1,2,4,7,6]))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0))))) (DF 3)) (SB (SW 133 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5320 0 1 2 0 [0,1,2,3,4,6,7,8]))))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl179_ok : checkNarSlice certNarTbl 7478 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3998 0 1 2 0 [0,1,2,3,4,5,6]))))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5320 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 7550 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5322 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1756 0 2 0 0 [0,2,1,3,4,5,7])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5328 0 2 1 0 [0,1,3,2,5,8,7,4])))) (DG 2 1)))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 471 0 2 0 0 [2,3,6]))))) (BP 0 (DR 0) (DG 1 0))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl180_ok : checkNarSlice certNarTbl 7482 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5328 0 2 1 0 [0,1,3,2,6,8,7,4])))) (DG 2 1)))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 471 0 2 0 0 [2,3,6]))))) (BP 0 (DR 0) (DG 1 0))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1848 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 7551 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1)))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 188 2 0 0 0 [3,3,6,7]))))) (BP 0 (DR 0) (DG 1 0))))) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5326 0 1 2 0 [0,1,2,3,4,6,7,8]))))))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5327 0 1 2 0 [0,1,2,3,4,6,7,8])) (DG 3 1)))))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (SB (SW 1756 0 1 0 0 [0,3,1,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl181_ok : checkNarSlice certNarTbl 7487 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DR 6) (DN (SW 5329 0 1 2 0 [0,1,2,3,5,6,7,8]))))))) (BP 0 (DR 0) (DG 1 0)))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5330 0 1 2 0 [0,1,2,3,5,6,7,8]))))))) (BP 0 (DR 0) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2919 0 2 1 0 [0,1,3,2,8,6]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 1003 0 1 0 0 [0,3,2,4,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 133 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2919 0 1 2 0 [0,1,2,3,4,8]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 669 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 1076 2 1 0 0 [1,4,6,5,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl182_ok : checkNarSlice certNarTbl 7491 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 2559 2 0 1 0 [8,6,7,1,5]))) (DG 6 1))))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 1377 0 1 0 0 [0,6,1,2,3,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7585 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,1,7,5]))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)))))) (DF 2)) (SB (SW 133 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7572 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 4 0)) (DG 3 0)) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 3 0)) (DG 2 1)) (DR 0)))) (DF 0) (SB (SW 137 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1923 1 2 0 0 [0,1,2,3,4,6,5,7])) (DG 7 0)) (DG 3 0)) (DG 2 0)) (BP 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 6) (DF 5) (DF 5) (SB (SW 1239 1 0 0 0 [6,1,4,3,2,5])) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 2) (DF 1) (DF 1) (SB (SW 1239 2 0 0 0 [2,3,5,6,4,1])) (DF 1) (DF 2) (DF 1))
]
private theorem sl183_ok : checkNarSlice certNarTbl 7495 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [3,4,7,8])) (DG 8 0)) (BP 2 (DN (SW 7573 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 3 0)) (DG 2 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 3 0)) (DG 2 1)) (DR 0)))) (DF 0) (SB (SW 137 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [2,3,6,7])) (DG 7 0)) (BP 2 (DN (SW 1924 1 2 0 0 [0,1,2,3,4,6,5,7])) (DG 5 0))) (DG 2 0)) (BP 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 1239 1 0 0 0 [6,1,4,3,2,5])) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [6,3])) (DG 3 0)) (DG 2 1)) (DR 0)) (DL 5))) (DF 0) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [4,2])) (DG 2 0)) (DL 4)))) (DF 0) (DF 0) (DF 0))) (DF 5) (DF 8) (DF 4)) (DF 3) (DF 2) (DF 1) (DF 1) (SB (SW 176 2 0 0 0 [2,5,6])) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7596 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7601 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (SB (SW 1760 0 1 0 0 [0,3,1,2,4,7,6])) (SB (SW 136 0 0 0 0 [0,3,1])) (DF 8) (DF 8) (SB (SW 1761 0 1 0 0 [0,3,1,2,4,7,6])) (DF 8) (SB (SW 137 0 0 0 0 [0,3,1])) (DF 8)) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 1680 0 2 0 0 [4,0,2,1,3,5,6])) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1680 1 2 0 0 [0,2,3,4,5,1,6])) (DF 0) (DF 1) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 7498 sl184 = true := rfl

theorem nar_part14_ok : ∀ i, 7000 ≤ i → i < 7500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 7232
  · 
    by_cases h1 : i < 7117
    · 
      by_cases h2 : i < 7066
      · 
        by_cases h3 : i < 7033
        · 
          by_cases h4 : i < 7013
          · 
            by_cases h5 : i < 7005
            · 
              by_cases h6 : i < 7003
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 7003; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 7005; omega)
            · 
              by_cases h7 : i < 7007
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 7007; omega)
              · 
                by_cases h8 : i < 7010
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 7010; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 7013; omega)
          · 
            by_cases h9 : i < 7023
            · 
              by_cases h10 : i < 7016
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 7016; omega)
              · 
                by_cases h11 : i < 7019
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 7019; omega)
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 7023; omega)
            · 
              by_cases h12 : i < 7027
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 7027; omega)
              · 
                by_cases h13 : i < 7030
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 7030; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 7033; omega)
        · 
          by_cases h14 : i < 7050
          · 
            by_cases h15 : i < 7043
            · 
              by_cases h16 : i < 7036
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 7036; omega)
              · 
                by_cases h17 : i < 7040
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 7040; omega)
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 7043; omega)
            · 
              by_cases h18 : i < 7046
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 7046; omega)
              · 
                by_cases h19 : i < 7048
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 7048; omega)
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 7050; omega)
          · 
            by_cases h20 : i < 7060
            · 
              by_cases h21 : i < 7053
              · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 7053; omega)
              · 
                by_cases h22 : i < 7057
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 7057; omega)
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 7060; omega)
            · 
              by_cases h23 : i < 7062
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 7062; omega)
              · 
                by_cases h24 : i < 7065
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 7065; omega)
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 7066; omega)
      · 
        by_cases h25 : i < 7089
        · 
          by_cases h26 : i < 7077
          · 
            by_cases h27 : i < 7071
            · 
              by_cases h28 : i < 7069
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 7069; omega)
              · 
                by_cases h29 : i < 7070
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 7070; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 7071; omega)
            · 
              by_cases h30 : i < 7073
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 7073; omega)
              · 
                by_cases h31 : i < 7075
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 7075; omega)
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 7077; omega)
          · 
            by_cases h32 : i < 7080
            · 
              by_cases h33 : i < 7078
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 7078; omega)
              · 
                by_cases h34 : i < 7079
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 7079; omega)
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 7080; omega)
            · 
              by_cases h35 : i < 7084
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 7084; omega)
              · 
                by_cases h36 : i < 7087
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 7087; omega)
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 7089; omega)
        · 
          by_cases h37 : i < 7106
          · 
            by_cases h38 : i < 7097
            · 
              by_cases h39 : i < 7091
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 7091; omega)
              · 
                by_cases h40 : i < 7094
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 7094; omega)
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 7097; omega)
            · 
              by_cases h41 : i < 7100
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 7100; omega)
              · 
                by_cases h42 : i < 7103
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 7103; omega)
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 7106; omega)
          · 
            by_cases h43 : i < 7113
            · 
              by_cases h44 : i < 7109
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 7109; omega)
              · 
                by_cases h45 : i < 7112
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 7112; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 7113; omega)
            · 
              by_cases h46 : i < 7114
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 7114; omega)
              · 
                by_cases h47 : i < 7115
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 7115; omega)
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 7117; omega)
    · 
      by_cases h48 : i < 7150
      · 
        by_cases h49 : i < 7134
        · 
          by_cases h50 : i < 7128
          · 
            by_cases h51 : i < 7122
            · 
              by_cases h52 : i < 7119
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 7119; omega)
              · 
                by_cases h53 : i < 7121
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 7121; omega)
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 7122; omega)
            · 
              by_cases h54 : i < 7124
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 7124; omega)
              · 
                by_cases h55 : i < 7126
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 7126; omega)
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 7128; omega)
          · 
            by_cases h56 : i < 7131
            · 
              by_cases h57 : i < 7129
              · exact (by omega : 7128 = i) ▸ st_7128_ok
              · 
                by_cases h58 : i < 7130
                · exact (by omega : 7129 = i) ▸ st_7129_ok
                · exact (by omega : 7130 = i) ▸ st_7130_ok
            · 
              by_cases h59 : i < 7132
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 7132; omega)
              · 
                by_cases h60 : i < 7133
                · exact (by omega : 7132 = i) ▸ st_7132_ok
                · exact (by omega : 7133 = i) ▸ st_7133_ok
        · 
          by_cases h61 : i < 7142
          · 
            by_cases h62 : i < 7138
            · 
              by_cases h63 : i < 7135
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 7135; omega)
              · 
                by_cases h64 : i < 7136
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 7136; omega)
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 7138; omega)
            · 
              by_cases h65 : i < 7139
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 7139; omega)
              · 
                by_cases h66 : i < 7141
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 7141; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 7142; omega)
          · 
            by_cases h67 : i < 7146
            · 
              by_cases h68 : i < 7143
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 7143; omega)
              · 
                by_cases h69 : i < 7144
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 7144; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 7146; omega)
            · 
              by_cases h70 : i < 7148
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 7148; omega)
              · 
                by_cases h71 : i < 7149
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 7149; omega)
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 7150; omega)
      · 
        by_cases h72 : i < 7187
        · 
          by_cases h73 : i < 7166
          · 
            by_cases h74 : i < 7158
            · 
              by_cases h75 : i < 7152
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 7152; omega)
              · 
                by_cases h76 : i < 7155
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 7155; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 7158; omega)
            · 
              by_cases h77 : i < 7161
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 7161; omega)
              · 
                by_cases h78 : i < 7164
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 7164; omega)
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 7166; omega)
          · 
            by_cases h79 : i < 7175
            · 
              by_cases h80 : i < 7168
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 7168; omega)
              · 
                by_cases h81 : i < 7171
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 7171; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 7175; omega)
            · 
              by_cases h82 : i < 7179
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 7179; omega)
              · 
                by_cases h83 : i < 7183
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 7183; omega)
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 7187; omega)
        · 
          by_cases h84 : i < 7209
          · 
            by_cases h85 : i < 7199
            · 
              by_cases h86 : i < 7191
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 7191; omega)
              · 
                by_cases h87 : i < 7195
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 7195; omega)
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 7199; omega)
            · 
              by_cases h88 : i < 7203
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 7203; omega)
              · 
                by_cases h89 : i < 7206
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 7206; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 7209; omega)
          · 
            by_cases h90 : i < 7220
            · 
              by_cases h91 : i < 7212
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 7212; omega)
              · 
                by_cases h92 : i < 7216
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 7216; omega)
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 7220; omega)
            · 
              by_cases h93 : i < 7223
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 7223; omega)
              · 
                by_cases h94 : i < 7228
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 7228; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 7232; omega)
  · 
    by_cases h95 : i < 7376
    · 
      by_cases h96 : i < 7304
      · 
        by_cases h97 : i < 7270
        · 
          by_cases h98 : i < 7249
          · 
            by_cases h99 : i < 7238
            · 
              by_cases h100 : i < 7235
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 7235; omega)
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 7238; omega)
            · 
              by_cases h101 : i < 7242
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 7242; omega)
              · 
                by_cases h102 : i < 7245
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 7245; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 7249; omega)
          · 
            by_cases h103 : i < 7261
            · 
              by_cases h104 : i < 7253
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 7253; omega)
              · 
                by_cases h105 : i < 7257
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 7257; omega)
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 7261; omega)
            · 
              by_cases h106 : i < 7265
              · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 7265; omega)
              · 
                by_cases h107 : i < 7267
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 7267; omega)
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 7270; omega)
        · 
          by_cases h108 : i < 7287
          · 
            by_cases h109 : i < 7277
            · 
              by_cases h110 : i < 7273
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 7273; omega)
              · 
                by_cases h111 : i < 7274
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 7274; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 7277; omega)
            · 
              by_cases h112 : i < 7280
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 7280; omega)
              · 
                by_cases h113 : i < 7283
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 7283; omega)
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 7287; omega)
          · 
            by_cases h114 : i < 7296
            · 
              by_cases h115 : i < 7290
              · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 7290; omega)
              · 
                by_cases h116 : i < 7293
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 7293; omega)
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 7296; omega)
            · 
              by_cases h117 : i < 7300
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 7300; omega)
              · 
                by_cases h118 : i < 7302
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 7302; omega)
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 7304; omega)
      · 
        by_cases h119 : i < 7337
        · 
          by_cases h120 : i < 7317
          · 
            by_cases h121 : i < 7312
            · 
              by_cases h122 : i < 7307
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 7307; omega)
              · 
                by_cases h123 : i < 7310
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 7310; omega)
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 7312; omega)
            · 
              by_cases h124 : i < 7313
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 7313; omega)
              · 
                by_cases h125 : i < 7315
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 7315; omega)
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 7317; omega)
          · 
            by_cases h126 : i < 7327
            · 
              by_cases h127 : i < 7320
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 7320; omega)
              · 
                by_cases h128 : i < 7324
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 7324; omega)
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 7327; omega)
            · 
              by_cases h129 : i < 7331
              · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 7331; omega)
              · 
                by_cases h130 : i < 7334
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 7334; omega)
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 7337; omega)
        · 
          by_cases h131 : i < 7356
          · 
            by_cases h132 : i < 7348
            · 
              by_cases h133 : i < 7340
              · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 7340; omega)
              · 
                by_cases h134 : i < 7344
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 7344; omega)
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 7348; omega)
            · 
              by_cases h135 : i < 7350
              · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 7350; omega)
              · 
                by_cases h136 : i < 7353
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 7353; omega)
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 7356; omega)
          · 
            by_cases h137 : i < 7366
            · 
              by_cases h138 : i < 7359
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 7359; omega)
              · 
                by_cases h139 : i < 7363
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 7363; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 7366; omega)
            · 
              by_cases h140 : i < 7370
              · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 7370; omega)
              · 
                by_cases h141 : i < 7373
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 7373; omega)
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 7376; omega)
    · 
      by_cases h142 : i < 7434
      · 
        by_cases h143 : i < 7405
        · 
          by_cases h144 : i < 7394
          · 
            by_cases h145 : i < 7385
            · 
              by_cases h146 : i < 7379
              · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 7379; omega)
              · 
                by_cases h147 : i < 7382
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 7382; omega)
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 7385; omega)
            · 
              by_cases h148 : i < 7388
              · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 7388; omega)
              · 
                by_cases h149 : i < 7391
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 7391; omega)
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 7394; omega)
          · 
            by_cases h150 : i < 7397
            · 
              by_cases h151 : i < 7395
              · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 7395; omega)
              · 
                by_cases h152 : i < 7396
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 7396; omega)
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 7397; omega)
            · 
              by_cases h153 : i < 7400
              · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 7400; omega)
              · 
                by_cases h154 : i < 7403
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 7403; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 7405; omega)
        · 
          by_cases h155 : i < 7417
          · 
            by_cases h156 : i < 7412
            · 
              by_cases h157 : i < 7408
              · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 7408; omega)
              · 
                by_cases h158 : i < 7410
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 7410; omega)
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 7412; omega)
            · 
              by_cases h159 : i < 7413
              · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 7413; omega)
              · 
                by_cases h160 : i < 7415
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 7415; omega)
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 7417; omega)
          · 
            by_cases h161 : i < 7424
            · 
              by_cases h162 : i < 7419
              · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 7419; omega)
              · 
                by_cases h163 : i < 7422
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 7422; omega)
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 7424; omega)
            · 
              by_cases h164 : i < 7427
              · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 7427; omega)
              · 
                by_cases h165 : i < 7430
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 7430; omega)
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 7434; omega)
      · 
        by_cases h166 : i < 7465
        · 
          by_cases h167 : i < 7447
          · 
            by_cases h168 : i < 7440
            · 
              by_cases h169 : i < 7436
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 7436; omega)
              · 
                by_cases h170 : i < 7438
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 7438; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 7440; omega)
            · 
              by_cases h171 : i < 7442
              · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 7442; omega)
              · 
                by_cases h172 : i < 7445
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 7445; omega)
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 7447; omega)
          · 
            by_cases h173 : i < 7456
            · 
              by_cases h174 : i < 7450
              · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 7450; omega)
              · 
                by_cases h175 : i < 7453
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 7453; omega)
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 7456; omega)
            · 
              by_cases h176 : i < 7459
              · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 7459; omega)
              · 
                by_cases h177 : i < 7462
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 7462; omega)
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 7465; omega)
        · 
          by_cases h178 : i < 7478
          · 
            by_cases h179 : i < 7473
            · 
              by_cases h180 : i < 7468
              · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 7468; omega)
              · 
                by_cases h181 : i < 7471
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 7471; omega)
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 7473; omega)
            · 
              by_cases h182 : i < 7474
              · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 7474; omega)
              · 
                by_cases h183 : i < 7475
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 7475; omega)
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 7478; omega)
          · 
            by_cases h184 : i < 7491
            · 
              by_cases h185 : i < 7482
              · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 7482; omega)
              · 
                by_cases h186 : i < 7487
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 7487; omega)
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 7491; omega)
            · 
              by_cases h187 : i < 7495
              · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 7495; omega)
              · 
                by_cases h188 : i < 7498
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 7498; omega)
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 7500; omega)

end NarP14

end XYXAvoid
