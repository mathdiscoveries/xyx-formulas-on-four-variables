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
# Shared Narayana Library Verification Part 10 (states 5000..5499)
-/

@[expose] public section

namespace XYXAvoid

section NarP10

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4764 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 160 2 0 0 0 [4,5,6])) (DF 2)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 849 0 1 0 0 [0,1,2,3,4])) (DN (SW 849 0 1 0 0 [0,1,2,3,4]))) (DL 6)) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 160 1 0 0 0 [6,3,4])) (DF 5) (DF 6) (DF 5)) (SB (SW 160 1 0 0 0 [0,1,2])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DN (SW 3551 0 1 2 0 [0,1,2,4,5,6,7])))) (DG 2 1)))) (DL 0))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 3551 0 1 2 0 [0,1,2,4,5,6,7])) (DG 5 1))) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3550 0 1 2 0 [0,1,2,3,5,6,7])) (DG 5 1)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 6))
]
private theorem sl0_ok : checkNarSlice certNarTbl 5000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (DG 4 0) (BP 2 (DN (SW 460 2 0 0 0 [7,5,1])) (DN (SW 463 1 2 0 0 [3,4,6]))))) (DL 2)) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1987 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,5])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 817 1 2 0 0 [0,2,4,5,1])) (DF 0) (DF 1) (DF 0) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1987 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,5])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 534 2 1 0 0 [1,6,2,0])) (DF 0) (DF 1) (DF 0) (SB (SW 918 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 1))
]
private theorem sl1_ok : checkNarSlice certNarTbl 5005 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3414 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1)) (BP 2 (DN (SW 3369 2 0 1 0 [6,7,2,1,5,4])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3369 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1)) (BP 2 (DN (SW 4794 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3576 0 1 2 0 [0,1,2,3,4,5,6])) (DG 5 1))) (DR 3)))) (DL 0))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 728 1 0 0 0 [7,4,6,2])) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DR 3)))) (DL 0)))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1093 0 1 0 0 [6,1,7,4,5])) (DR 3)) (DL 7)) (DG 2 0)) (DL 0)))) (DF 2) (DF 5) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 728 2 0 0 0 [4,5,3,1])) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DR 4)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1093 0 2 0 0 [3,2,4,5,6])) (DR 4)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (SB (SW 1554 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1097 1 2 0 0 [0,4,1,6,5])))
]
private theorem sl2_ok : checkNarSlice certNarTbl 5008 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 3376 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3577 0 1 2 0 [0,1,2,4,5,6,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1199 0 1 0 0 [6,6,2,1,7,5])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1199 0 2 0 0 [3,3,1,2,4,6])) (DR 4))) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 4) (DF 0) (SB (SW 772 1 2 0 0 [0,3,4,1])) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1558 1 2 0 0 [0,3,4,1,6,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2255 2 0 1 0 [6,7,1,3,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2102 0 2 1 0 [0,2,1,6])) (DG 5 1)) (DG 2 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4776 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 845 0 1 0 0 [0,6,1,7,5])) (DG 5 0)) (DG 1 0))) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl3_ok : checkNarSlice certNarTbl 5009 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4777 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 845 0 1 0 0 [0,6,1,7,5])) (DG 5 0)) (DG 1 0))) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4776 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 2 0) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (SB (SW 214 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4777 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 2 0) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4775 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [5,2,1,6,4]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1295 0 2 0 0 [3,3,1,2,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 1295 1 2 0 0 [0,0,2,3,6,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl4_ok : checkNarSlice certNarTbl 5012 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4776 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 845 0 1 0 0 [0,6,1,7,5]))) (DG 1 0))) (DL 0)))) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4777 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 845 0 1 0 0 [0,6,1,7,5]))) (DG 1 0))) (DL 0)))) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4776 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 398 2 0 0 0 [4,6,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 214 2 0 0 0 [4,5]))) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4777 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 398 2 0 0 0 [4,6,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl5_ok : checkNarSlice certNarTbl 5016 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2598 0 1 2 0 [1,2,4,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 4 0))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 4 0)))))) (DF 3) (DF 4) (DF 2) (DF 2) (DF 3) (DF 3) (DF 6) (DF 2)) (DF 6) (DF 5) (SB (SW 24 0 0 0 0 [5,1])) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 42 1 0 0 0 [6,4]))) (DF 0) (DF 5) (DF 1) (DF 0) (DF 1) (DF 0) (DF 5) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 1332 0 2 0 0 [0,3,1,5,4,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 6 1)) (DG 2 1)) (BP 1 (BS 2 (DG 6 1) (DG 6 1)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 7)) (DF 2) (SB (SW 1333 0 2 0 0 [0,3,1,4,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl6_ok : checkNarSlice certNarTbl 5020 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1993 2 0 1 0 [5,6,1])) (DG 7 0)) (BP 2 (DN (SW 1989 2 0 1 0 [5,6,1])) (DN (SW 2081 0 2 1 0 [2,1,4])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (BP 2 (DG 4 1) (DN (SW 2227 0 1 2 0 [1,2,4,5])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DN (SW 2227 1 0 2 0 [3,4,2,6])))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DN (SW 3366 0 1 2 0 [1,2,3,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (SB (SW 1231 2 0 0 0 [4,4,7,6,5,1])) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DG 6 0))) (DG 1 0))))) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1231 2 1 0 0 [1,1,6,4,5,2])) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 0)) (BP 2 (DG 3 1) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 2) (DF 1)) (DF 7) (SB (SW 918 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (DF 7) (DF 2) (SB (SW 380 0 1 0 0 [5,1,6])) (DF 2))
]
private theorem sl7_ok : checkNarSlice certNarTbl 5024 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 2081 0 2 1 0 [2,1,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 2227 0 1 2 0 [1,2,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 4 1)) (BP 2 (DN (SW 2227 1 0 2 0 [3,4,2,6])) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,3,4,5,6])) (DG 7 0))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (SB (SW 1150 0 2 0 0 [3,3,2,4,7,6])) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 7 0) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (DG 1 0))))) (DF 1) (DF 4) (DF 1)) (DF 0) (SB (SW 1150 1 2 0 0 [0,0,3,1,6,4])) (DF 1) (DF 0) (TR (D (BS 2 (BP 2 (DG 6 0) (DR 1)) (BP 2 (DG 4 0) (DR 1))))) (DF 0) (DF 2) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [5,1,4])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 5) (DF 0) (DF 2) (DF 1))) (DF 2))
]
private theorem sl8_ok : checkNarSlice certNarTbl 5025 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5287 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4776 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (BP 1 (DG 1 1) (DN (SW 845 1 0 0 0 [3,7,4,6,2])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (SB (SW 1725 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 2) (DF 0) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3958 2 1 0 0 [6,7,5,4,3,2,1]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)) (DF 1) (SB (SW 1721 0 2 0 0 [0,3,1,2,5,4,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl9_ok : checkNarSlice certNarTbl 5026 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2])) (DN (SW 3420 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2]))) (DG 1 0))))))) (SB (SW 1598 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [3,3,1,2,4,5,6]))) (DF 0) (SB (SW 1567 2 1 0 0 [1,5,6,0,4,3])) (DF 2) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (SB (SW 1570 1 2 0 0 [0,3,4,1,6,5])) (DF 2))
]
private theorem sl10_ok : checkNarSlice certNarTbl 5028 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2240 2 1 0 0 [7,5,2,1])) (DG 2 1)) (BP 2 (DN (SW 2073 1 2 0 0 [5,3,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2268 0 1 2 0 [0,1,2,4,5])) (DG 5 1)) (BP 2 (DN (SW 2600 1 0 2 0 [3,5,1,2,6])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DG 5 0) (DG 4 0))) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 1154 1 2 0 0 [0,0,3,2,4,6])) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 5) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 1 2 0 0 [3,4])) (DG 4 1))) (DG 2 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DG 4 1))) (DG 2 0))) (BS 1 (DG 2 1) (BP 1 (BS 2 (DL 5) (DG 6 1)) (DG 2 0)))) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (BS 1 (DG 2 1) (BP 1 (DG 2 0) (DG 2 0)))))) (DF 0) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 4) (DF 2) (DF 1) (DF 3) (DF 1) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 668 0 1 0 0 [0,1,2,5]))) (DG 3 0))))) (BP 0 (DR 0) (DG 1 0)))) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (DN (SW 668 0 1 0 0 [0,1,2,5]))))) (BP 0 (DR 0) (DG 1 0)))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 4) (DF 2)) (SB (SW 184 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1 1 0 0 0 [2,0])))
]
private theorem sl11_ok : checkNarSlice certNarTbl 5029 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 668 0 1 0 0 [0,1,2,4]))) (BP 2 (DR 6) (DN (SW 668 0 1 0 0 [0,1,2,4]))))))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 42 1 0 0 0 [3,5])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (SB (SW 1 1 0 0 0 [3,6]))) (SB (SW 184 1 0 0 0 [0,1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1 1 0 0 0 [1,0]))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5278 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5286 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0))))) (DF 2) (SB (SW 1921 1 0 0 0 [7,7,5,4,6,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 229 0 2 0 0 [3,1,2])) (DF 1) (DF 5) (DF 1) (DF 7) (DF 1) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3962 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1571 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1466 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1772 0 2 0 0 [3,3,1,2,4,6,7]))) (SB (SW 1466 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1772 1 2 0 0 [0,0,2,3,1,6,5])))
]
private theorem sl12_ok : checkNarSlice certNarTbl 5032 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5265 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3969 0 2 1 0 [0,2,1,6,7,4,5]))))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5266 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 3955 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 1) (SB (SW 1747 2 0 0 0 [4,7,6,3,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 1336 0 1 0 0 [0,5,2,1,6,3])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 1421 2 1 0 0 [1,5,6,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5292 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 5) (SB (SW 1771 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1771 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 375 1 2 0 0 [0,4,5])) (DF 0) (SB (SW 1584 1 2 0 0 [0,3,4,1,6,5])))
]
private theorem sl13_ok : checkNarSlice certNarTbl 5035 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5315 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2601 1 0 2 0 [4,5,1,2,6])) (DG 5 1))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 792 0 1 0 0 [2,1,4,5])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 792 0 2 0 0 [1,2,5,6])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (SB (SW 704 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5313 0 2 1 0 [0,2,1,6,7,3,4,5])))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 373 0 2 0 0 [3,2,6])))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 337 1 2 0 0 [0,3,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5275 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1127 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 5038 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))) (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 3 1)))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 1342 0 2 0 0 [0,1,2,3,4,6])) (DF 2) (DF 2) (DF 4) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 2376 0 1 2 0 [0,1,2,4,5])) (DG 4 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 6) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 2377 0 1 2 0 [0,1,2,3,5])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 178 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))
]
private theorem sl15_ok : checkNarSlice certNarTbl 5041 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))) (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1741 0 2 0 0 [0,1,2,3,4,6,5])) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 5) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DL 5) (DG 6 1)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 564 2 1 0 0 [5,7,6,4])) (DG 4 1))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 220 0 1 0 0 [1,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 1741 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl16_ok : checkNarSlice certNarTbl 5045 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 0 1 0 0 [1,2])) (DG 4 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (SB (SW 178 2 0 0 0 [4,3,5])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5301 1 0 2 0 [3,4,5,0,1,2,7,6])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3992 0 1 2 0 [0,1,2,4,5,6,7]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 426 1 0 0 0 [7,4,2])) (DN (SW 392 0 1 0 0 [6,1,5]))) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2)) (DF 7) (DF 5) (DF 1) (DF 1) (DF 7) (DF 5) (DF 5) (DF 1)) (DF 0) (DF 2) (SB (SW 1168 1 2 0 0 [0,3,4,1,1,6])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2))
]
private theorem sl17_ok : checkNarSlice certNarTbl 5049 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5302 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3993 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1919 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 463 0 2 0 0 [1,2,5])) (DF 5) (DF 1) (DF 1) (DF 7) (DF 5) (DF 5) (DF 1)) (DF 0) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2))
]
private theorem sl18_ok : checkNarSlice certNarTbl 5051 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3349 2 0 1 0 [6,7,2,1,5,4])) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))))))) (DF 0) (SB (SW 1518 1 2 0 0 [0,3,4,1,6,5])) (SB (SW 315 1 2 0 0 [0,4,1])) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DG 4 1) (DN (SW 1090 1 2 0 0 [0,3,4,1,6]))) (DL 1)))))) (DF 0) (SB (SW 1743 1 2 0 0 [0,0,3,4,1,6,5])) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DG 4 0) (DL 1)) (DR 0)))))) (SB (SW 1512 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (SB (SW 987 1 0 0 0 [7,5,4,6,1])) (DF 2) (SB (SW 613 0 1 0 0 [6,6,1,7])) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [6,6,2,1,3,7,4,5]))) (SB (SW 1714 2 0 0 0 [4,6,5,3,3,2,1])) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1727 0 2 0 0 [3,3,1,2,4,5,6])) (DF 5) (DF 1))
]
private theorem sl19_ok : checkNarSlice certNarTbl 5052 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2])) (DN (SW 3420 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2]))))))))) (SB (SW 1591 0 2 0 0 [3,3,1,2,4,5,6])) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1598 0 2 0 0 [3,3,1,2,4,5,6])) (DF 5) (DF 1)) (DF 0) (SB (SW 1742 1 2 0 0 [0,0,3,4,1,6,5])) (DF 2) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (SB (SW 1744 1 2 0 0 [0,0,3,4,1,6,5])) (DF 2))
]
private theorem sl20_ok : checkNarSlice certNarTbl 5053 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [6,7,2,1,5,4]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 613 0 1 0 0 [6,6,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DN (SW 424 0 1 0 0 [6,1,5]))) (DL 7)) (DG 2 0)) (DL 6))))) (SB (SW 369 2 0 0 0 [4,2,1])) (DF 5) (DF 1) (DF 1) (DF 5) (DF 5) (DF 5) (DF 1)) (DF 0) (DF 2) (SB (SW 502 2 1 0 0 [5,6,3])) (DF 0) (DF 6) (DF 0) (DF 2) (SB (SW 285 2 1 0 0 [1,6,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3400 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DN (SW 344 0 1 0 0 [6,1,7]))) (DL 7)) (BS 1 (DG 1 0) (DL 7))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 465 0 2 0 0 [1,2,6])) (DF 5) (DF 1) (DF 1) (DF 5) (DF 5) (DF 5) (DF 1)) (DF 0) (DF 2) (DF 2) (DF 0) (DF 6) (DF 0) (DF 2) (DF 2))
]
private theorem sl21_ok : checkNarSlice certNarTbl 5054 sl21 = true := rfl

private def st_5056 : NState := [(NF [0] [] [] [] 3 5),(NF [0,1,0] [[0],[0]] [] [] 7 5),(NF [0,2,0] [[0,1],[]] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0,1],[]] [] [] 7 7),(NF [2] [] [] [] 7 7),(NF [2,0,2] [[],[0,1]] [] [] 2 7),(NF [2,1,2] [[],[0,1]] [] [] 2 7)]
private def t1 : NarTree := (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3349 2 0 1 0 [6,7,2,1,4,3])) (DN (SW 3418 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3370 1 2 0 0 [4,3,7,6,1,2]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3373 1 2 0 0 [4,3,7,6,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3373 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,3,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [4,3,7,6,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3420 2 0 1 0 [6,7,2,1,4,3]))) (DG 2 0))))))) (DF 1) (SB (SW 1727 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)) (DG 1 0))))) (DF 1) (SB (SW 1729 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 0) (SB (SW 1727 1 2 0 0 [0,0,2,3,1,6,5])) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 1 2 0 0 [0,2,3,1,6]))) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [0,1,4])) (DF 0))) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,2,3,1,6,5])) (DF 1))
private theorem t1_ok : checkNarTree certNarTbl st_5056 4 t1 = true := rfl
private def t0 : NarTree := FR 2 t1 (SB (SW 1513 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (SB (SW 714 0 1 0 0 [5,2,1,6])) (DF 2) (SB (SW 614 0 1 0 0 [5,5,1,6])) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [5,2,1,6,3,4]))
private theorem t0_ok : checkNarTree certNarTbl st_5056 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_5056_ok : ∃ st tr, certNarTbl.get 5056 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_5056) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5284 1 0 2 0 [3,4,5,0,1,2,7,6])) (DN (SW 5287 1 0 2 0 [3,4,5,0,1,2,7,6]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4776 1 0 2 0 [3,4,5,0,1,2,7,6])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 589 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 992 0 1 0 0 [6,2,7,7,4])) (DF 2)) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (SB (SW 1336 1 2 0 0 [0,0,3,4,1,6])) (DF 0) (DF 2) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5287 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4776 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (BP 1 (DG 1 1) (DN (SW 845 1 0 0 0 [3,7,4,6,2])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 2) (DF 0) (DF 1) (DF 2))
]
private theorem sl22_ok : checkNarSlice certNarTbl 5057 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5285 1 0 2 0 [3,4,5,0,1,2,7,6]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (SB (SW 1337 1 2 0 0 [0,0,3,4,1,6])) (DF 0) (DF 2) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5286 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 992 0 1 0 0 [6,2,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 2) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5309 1 0 2 0 [3,4,5,0,1,2,7,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1375 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1))
]
private theorem sl23_ok : checkNarSlice certNarTbl 5059 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5310 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1367 0 1 0 0 [6,6,2,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4795 2 0 1 0 [5,6,7,0,2,1,4,3])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4796 2 0 1 0 [5,6,7,0,2,1,4,3])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 4) (SB (SW 1375 0 2 0 0 [3,3,1,2,4,6])) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 1) (SB (SW 740 1 2 0 0 [0,1,6,5])) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5316 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5317 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1753 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 5) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl24_ok : checkNarSlice certNarTbl 5062 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5308 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DN (SW 1012 0 1 0 0 [6,6,1,7,4])))) (BS 1 (DG 1 0) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 5) (DF 5) (DF 1)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4796 2 0 1 0 [5,6,7,0,2,1,4,3])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1459 2 0 0 0 [4,7,6,3,2,1])))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5317 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1782 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 471 0 1 0 0 [2,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl25_ok : checkNarSlice certNarTbl 5065 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5308 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1012 0 1 0 0 [6,6,1,7,4])) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2083 0 2 1 0 [2,1,5])) (DN (SW 2094 2 0 1 0 [6,7,1]))) (BP 2 (DN (SW 1990 2 0 1 0 [6,7,1])) (DN (SW 2082 0 2 1 0 [2,1,5])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2013 2 0 1 0 [6,1,5]))) (BP 2 (DG 2 1) (DN (SW 2025 1 0 2 0 [4,5,2])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 499 0 1 0 0 [2,1,5])) (DG 1 1))) (DG 2 0)) (DL 6)))) (DF 2) (SB (SW 178 1 0 0 0 [3,7,5])) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 389 0 2 0 0 [3,2,6]))) (BP 2 (DG 2 1) (DG 6 0))) (DG 1 0)))) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [4,3])) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl26_ok : checkNarSlice certNarTbl 5068 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2378 0 2 1 0 [0,2,1,6,7])) (DG 2 1)) (BP 2 (DN (SW 1965 1 2 0 0 [5,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 178 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 0) (SB (SW 1568 1 2 0 0 [0,3,4,1,6,5])) (SB (SW 448 1 2 0 0 [0,4,5])) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DG 4 1) (DN (SW 1090 1 2 0 0 [0,3,4,1,6]))) (DL 1))) (DL 0)))) (DF 0) (SB (SW 1571 1 2 0 0 [0,3,4,1,6,5])) (SB (SW 285 1 2 0 0 [0,4,1]))) (SB (SW 1727 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [6,6,2,1,7,4,5]))) (SB (SW 1727 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1729 0 2 0 0 [3,3,1,2,4,5,6])))
]
private theorem sl27_ok : checkNarSlice certNarTbl 5070 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2])) (DN (SW 3420 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2]))) (DG 1 0))))))) (SB (SW 1598 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [3,3,1,2,4,5,6]))) (DF 0) (SB (SW 1567 2 1 0 0 [1,5,6,0,4,3])) (DF 2) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (SB (SW 1570 1 2 0 0 [0,3,4,1,6,5])) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5283 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 992 1 0 0 0 [7,5,0,6,1]))) (DG 1 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (SB (SW 924 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 373 1 2 0 0 [0,4,5])) (DF 0) (DF 1) (DF 1))
]
private theorem sl28_ok : checkNarSlice certNarTbl 5072 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5315 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2601 1 0 2 0 [4,5,1,2,6])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 792 0 1 0 0 [2,1,4,5])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 792 0 2 0 0 [1,2,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (SB (SW 772 1 2 0 0 [0,3,4,1])) (DF 1) (DF 0) (SB (SW 704 1 2 0 0 [0,3,4,6])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5311 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 1127 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 1) (DF 1))
]
private theorem sl29_ok : checkNarSlice certNarTbl 5074 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3349 2 0 1 0 [6,7,2,1,5,4])) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))))))) (SB (SW 1517 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (SB (SW 986 0 1 0 0 [6,2,1,7,4])) (DF 2) (SB (SW 964 0 1 0 0 [0,6,1,3,7])) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5]))) (SB (SW 1207 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (DF 5) (DF 3) (DF 5) (SB (SW 1518 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (SB (SW 315 0 2 0 0 [3,2,4]))) (SB (SW 1207 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (DF 2) (DF 0) (DF 2) (SB (SW 1518 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (SB (SW 315 1 2 0 0 [0,4,1])))
]
private theorem sl30_ok : checkNarSlice certNarTbl 5076 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DG 2 0) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))))))))) (SB (SW 1208 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (DF 5) (DF 3) (DF 5) (SB (SW 1742 0 2 0 0 [0,3,1,2,4,5,6])) (DF 5) (DF 5)) (SB (SW 1208 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (DF 2) (DF 0) (DF 2) (SB (SW 1742 1 2 0 0 [0,0,3,4,1,6,5])) (DF 2) (DF 2))
]
private theorem sl31_ok : checkNarSlice certNarTbl 5077 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [6,7,2,1,5,4]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 964 0 1 0 0 [0,6,1,3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 424 0 1 0 0 [6,1,5]))) (DL 7))) (DL 6))))) (SB (SW 370 2 0 0 0 [4,2,1])) (DF 5) (DF 5) (DF 3) (DF 5) (DF 5) (DF 5) (SB (SW 502 2 0 0 0 [6,5,1]))) (SB (SW 370 2 1 0 0 [1,4,3])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 2) (DF 2) (SB (SW 502 2 1 0 0 [5,6,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3400 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 344 0 1 0 0 [6,1,7]))) (DL 7))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 455 0 2 0 0 [1,2,6])) (DF 5) (DF 5) (DF 3) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 455 1 2 0 0 [3,4,5])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl32_ok : checkNarSlice certNarTbl 5078 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5295 0 1 2 3 [0,1,2,3,4,5,6,7])) (DN (SW 5298 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 832 0 1 0 0 [6,2,1,7,4])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (DG 2 0))))) (SB (SW 1922 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 5) (SB (SW 303 2 0 0 0 [4,5,3])) (DF 5) (DF 3) (SB (SW 1270 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 303 2 1 0 0 [1,6,0])) (DF 2) (DF 0) (SB (SW 1270 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5298 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (SB (SW 476 2 0 0 0 [6,5,1])) (DF 5) (DF 3) (SB (SW 888 0 2 0 0 [3,1,2,4,5])) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 476 2 1 0 0 [5,6,3])) (DF 2) (DF 0) (SB (SW 888 1 2 0 0 [0,3,4,1,6])) (DF 2) (DF 2) (DF 2))
]
private theorem sl33_ok : checkNarSlice certNarTbl 5080 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5296 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 1922 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1909 0 1 0 0 [6,6,2,1,7,7,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 3) (SB (SW 1271 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 0) (SB (SW 1271 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5297 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 964 0 1 0 0 [6,6,1,7,7])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 3) (SB (SW 574 0 2 0 0 [3,1,2,6])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 0) (SB (SW 574 1 2 0 0 [0,3,4,5])) (DF 2) (DF 2) (DF 2))
]
private theorem sl34_ok : checkNarSlice certNarTbl 5082 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5299 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5287 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4776 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1919 1 0 0 0 [3,7,5,4,0,6,1,2]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (BP 1 (DG 1 1) (DN (SW 845 1 0 0 0 [3,7,4,6,2]))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 2 0))))) (DF 2)) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5)) (DF 6) (DF 1) (DF 2) (DF 0) (SB (SW 954 1 2 0 0 [0,0,3,4,6])) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5278 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5286 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1921 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5)) (SB (SW 229 1 2 0 0 [0,3,4])) (DF 1) (DF 2) (DF 0) (DF 6) (DF 1) (DF 1) (DF 2))
]
private theorem sl35_ok : checkNarSlice certNarTbl 5084 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5300 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 5277 1 0 2 0 [3,4,5,0,1,2,7,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 833 0 1 0 0 [6,2,1,7,4])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (DG 2 0))))) (SB (SW 1775 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1270 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 303 2 0 0 0 [4,5,3])) (DF 1) (SB (SW 1776 0 2 0 0 [3,3,1,2,4,5,6]))) (DF 2) (DF 1) (DF 2) (DF 0) (SB (SW 1747 2 1 0 0 [1,5,6,0,0,4,3])) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5277 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 888 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 262 0 2 0 0 [3,2,5])) (DF 1) (DF 5)) (DF 2) (DF 1) (DF 2) (DF 0) (SB (SW 1071 2 1 0 0 [1,5,0,4,3])) (DF 1) (DF 1) (DF 2))
]
private theorem sl36_ok : checkNarSlice certNarTbl 5086 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5279 1 0 2 0 [3,4,5,0,1,2,7,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 1775 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1906 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1271 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (SB (SW 1777 0 2 0 0 [3,3,1,2,4,5,6]))) (DF 2) (DF 1) (DF 2) (DF 0) (SB (SW 1466 1 2 0 0 [0,3,4,1,6,5])) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5280 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 613 1 0 0 0 [7,7,4,6]))) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 574 0 2 0 0 [3,1,2,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5)) (DF 2) (DF 1) (DF 2) (DF 0) (SB (SW 724 1 2 0 0 [0,3,4,5])) (DF 1) (DF 1) (DF 2))
]
private theorem sl37_ok : checkNarSlice certNarTbl 5088 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3988 0 2 1 0 [0,2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1910 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (SB (SW 1255 2 0 0 0 [4,4,6,5,3,2])) (DF 5) (DF 1)) (SB (SW 339 2 1 0 0 [1,6,3])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5308 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DN (SW 1012 0 1 0 0 [6,6,1,7,4]))))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 5) (DF 5) (DF 1)) (SB (SW 469 1 2 0 0 [3,4,5])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3985 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 888 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (DF 3) (DF 5) (DF 5) (DF 1)) (DF 2) (SB (SW 211 1 2 0 0 [0,4])) (DF 2) (DF 0) (SB (SW 744 1 2 0 0 [0,3,4,5])) (DF 1) (DF 2) (DF 2))
]
private theorem sl38_ok : checkNarSlice certNarTbl 5090 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3984 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1910 0 1 0 0 [6,6,2,1,7,7,4,5])) (DG 5 0))) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1271 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 3) (DF 5) (DF 5) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 0) (SB (SW 745 1 2 0 0 [0,3,4,6])) (DF 1) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5305 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5317 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1764 0 2 0 0 [0,3,1,2,4,5,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1782 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1)))) (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 1763 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 2) (DF 1) (DF 0) (DF 6) (DF 1) (DF 2) (DF 1))
]
private theorem sl39_ok : checkNarSlice certNarTbl 5093 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3988 0 2 1 0 [0,2,1,6,7,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3374 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3358 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1911 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 1255 2 0 0 0 [4,4,6,5,3,2])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 7) (DF 1)) (DF 4) (DF 2) (DF 1) (DF 0) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5308 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1012 0 1 0 0 [6,6,1,7,4])) (DG 1 1)))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 3) (DF 1) (DF 7) (DF 1)) (DF 4) (DF 2) (DF 1) (DF 0) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3987 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 765 0 2 0 0 [3,1,2,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 3)))) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 4) (DF 1) (DF 1) (DF 2))
]
private theorem sl40_ok : checkNarSlice certNarTbl 5095 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3986 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DN (SW 1911 0 1 0 0 [6,6,2,1,7,7,4,5])))) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 4) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5281 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 3964 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1747 2 0 0 0 [4,7,6,3,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1771 0 2 0 0 [3,3,1,2,4,6,7]))) (SB (SW 1074 0 1 0 0 [5,2,1,6,3])) (DF 2) (DF 2) (SB (SW 405 0 1 0 0 [5,1,6])) (SB (SW 1571 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 2 1 0 0 [1,5,6,0,0,3,2])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (SB (SW 1771 1 2 0 0 [0,0,2,3,1,6,5])))
]
private theorem sl41_ok : checkNarSlice certNarTbl 5098 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3962 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1571 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1466 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1772 0 2 0 0 [3,3,1,2,4,6,7]))) (SB (SW 1466 1 2 0 0 [0,2,3,1,6,5])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (SB (SW 1772 1 2 0 0 [0,0,2,3,1,6,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5282 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 5283 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 722 0 1 0 0 [6,2,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,1,7,5])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1766 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1390 1 2 0 0 [0,3,4,1,6,5])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl42_ok : checkNarSlice certNarTbl 5100 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5283 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 992 0 1 0 0 [6,2,3,7,4])) (DG 1 1)) (DG 1 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 373 0 2 0 0 [3,2,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 924 1 2 0 0 [0,3,4,1,6])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5306 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5307 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 2 0 0 [1,2,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl43_ok : checkNarSlice certNarTbl 5102 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5288 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3969 0 2 1 0 [0,2,1,6,7,4,5]))))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5289 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 3967 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 1) (SB (SW 1747 2 0 0 0 [4,7,6,3,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 1336 0 1 0 0 [5,5,2,1,6,3])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 1421 2 1 0 0 [1,5,6,0,3,2])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5014 2 0 1 0 [5,6,7,0,2,1,4,3])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (DL 6))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 724 0 2 0 0 [3,1,2,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 746 1 2 0 0 [0,2,3,5])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl44_ok : checkNarSlice certNarTbl 5105 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5290 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5291 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 3971 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1337 0 1 0 0 [5,5,2,1,6,3])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5012 2 0 1 0 [5,6,7,0,2,1,4,3])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (DL 6))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5292 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 5) (SB (SW 1771 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1771 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 1 2 0 0 [0,3,4,1,6,5])) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 375 1 2 0 0 [0,4,5])) (DF 1) (SB (SW 1584 1 2 0 0 [0,3,4,1,6,5])))
]
private theorem sl45_ok : checkNarSlice certNarTbl 5108 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5293 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (SB (SW 1771 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 1729 0 1 0 0 [6,6,2,1,7,4,5])) (DG 5 0)) (DG 1 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1580 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1354 1 2 0 0 [0,3,4,1,6,5])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (SB (SW 1581 2 1 0 0 [1,5,6,0,4,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5315 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2601 1 0 2 0 [4,5,1,2,6])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 792 0 1 0 0 [2,1,4,5])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 792 0 2 0 0 [1,2,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 1) (SB (SW 772 1 2 0 0 [0,3,4,1])) (DF 1) (DF 0) (SB (SW 704 1 2 0 0 [0,3,4,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl46_ok : checkNarSlice certNarTbl 5112 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5313 0 2 1 0 [0,2,1,6,7,3,4,5])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 373 0 2 0 0 [3,2,6])))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 0) (SB (SW 337 1 2 0 0 [0,3,4])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5314 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1754 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 1459 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 0) (SB (SW 473 1 2 0 0 [3,4,5])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5311 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1127 1 2 0 0 [0,3,4,1,5])) (DF 1) (DF 1) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 5114 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5312 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1782 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 356 1 2 0 0 [0,4,5])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3029 2 0 1 0 [5,6,7,1,2,3]))) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 607 0 2 0 0 [0,1,5,6]))) (DL 5)) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 39 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2290 2 0 1 0 [5,6,0,2,4]))) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 4) (DF 2)) (SB (SW 1349 0 1 0 0 [0,5,1,2,6,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2304 2 0 1 0 [5,6,1,2,4])) (DG 3 1)) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 1349 0 1 0 0 [0,5,1,2,6,4])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 5117 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2567 1 0 2 0 [4,3,5,1,7])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2567 1 0 2 0 [4,3,5,1,7])) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3742 0 2 1 0 [0,1,3,2,5,7,6]))))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 921 0 2 0 0 [0,1,3,6,7]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 518 1 0 0 0 [4,0,2,3])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 197 2 0 0 0 [4,1,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 4964 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 4 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 197 0 0 0 0 [0,5,5,1]))) (SB (SW 1191 1 2 0 0 [1,0,2,3,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 5121 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 469 2 0 0 0 [7,6,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 0) (DG 3 0)) (BS 2 (BP 2 (DN (SW 926 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 631 0 1 0 0 [0,7,4,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 6 1)) (BS 2 (DG 6 1) (DG 6 1))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 6 1)) (BS 2 (BP 2 (DN (SW 926 0 1 0 0 [0,1,2,3,4])) (DN (SW 926 0 1 0 0 [0,1,2,3,4]))) (DG 6 1))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 22 0 0 0 0 [0,5])) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2305 1 0 2 0 [4,5,6,1,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 632 0 1 0 0 [0,7,4,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 600 1 2 0 0 [0,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 5126 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 918 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (SB (SW 30 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 918 2 0 0 0 [5,7,6,0,1]))) (DG 4 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 22 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2767 0 1 2 0 [0,1,2,3,5,7])) (DG 7 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1461 1 2 0 0 [0,3,2,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 918 0 2 0 0 [0,1,3,5,7]))) (DG 3 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 660 0 1 0 0 [0,3,5,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (SB (SW 22 2 0 0 0 [3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 5130 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 918 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 976 0 1 0 0 [0,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 636 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 22 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 918 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 22 0 0 0 0 [0,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 22 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 22 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 918 2 0 0 0 [5,7,6,0,1])) (DR 5)) (DG 4 0))) (DG 2 0))) (DL 0))) (SB (SW 30 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 22 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3741 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 5134 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4941 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4942 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3741 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))))) (DL 0))) (SB (SW 126 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2769 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 121 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 121 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 121 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4943 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 125 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 121 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 121 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 5138 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2769 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 126 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 126 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 126 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 918 2 0 0 0 [5,7,6,0,1])) (DR 5)) (DG 4 0))) (DL 2))) (DL 0))) (SB (SW 22 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 46 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 918 1 0 0 0 [2,4,3,0,1]))) (DG 5 0)) (DR 2)) (DL 2))) (DL 0))) (SB (SW 22 0 0 0 0 [0,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (SB (SW 46 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [5,7,6,3])) (DG 4 1)) (DL 5)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [5,7,6,3])) (DG 4 1)) (DL 5)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (SB (SW 153 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl54_ok : checkNarSlice certNarTbl 5143 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (BP 2 (DG 5 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 746 1 2 0 0 [3,4,5,7])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DG 2 1))) (DG 4 0)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 7) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2290 2 0 1 0 [5,6,0,1,3]))) (DL 5)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 7) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1054 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 574 2 1 0 0 [5,7,6,4])) (DG 6 0)) (DL 5)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 54 1 0 0 0 [5,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 746 2 1 0 0 [5,7,6,3])) (DG 4 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 887 1 2 0 0 [3,4,5,6,7]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 202 2 0 0 0 [3,3,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1))
]
private theorem sl55_ok : checkNarSlice certNarTbl 5147 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 887 1 2 0 0 [3,4,5,6,7]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 202 2 0 0 0 [3,3,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 4838 1 2 0 0 [2,4,5,3,6,7,0,1]))) (DG 5 0))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (SB (SW 131 1 0 0 0 [2,6,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 131 2 0 0 0 [4,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 884 1 2 0 0 [2,3,4,5,7])) (DG 7 0)) (DG 4 0))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 4) (DF 5) (DF 4) (SB (SW 646 1 0 0 0 [2,4,0,5])) (DF 4) (DF 4) (DF 5)) (SB (SW 98 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 1) (BP 2 (DG 7 0) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 6 1) (BP 2 (DG 7 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DG 2 1)))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1117 2 1 0 0 [6,7,3,5,4])))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 202 2 0 0 0 [3,3,4,5])) (DF 1) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 5152 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1103 2 1 0 0 [5,7,6,3,4])))) (DG 4 0))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2311 0 2 1 0 [0,2,1,5,4])) (DN (SW 3757 0 2 1 0 [0,2,1,5,6,7,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 885 1 2 0 0 [3,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 885 1 2 0 0 [3,4,5,6,7]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 635 0 1 0 0 [0,2,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 196 2 0 0 0 [3,4,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 2984 2 1 0 0 [5,7,6,2,3,1]))) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 5157 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 573 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DL 6))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (SB (SW 42 0 0 0 0 [0,3])) (DF 6) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (DF 6)) (SB (SW 24 0 0 0 0 [0,2])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 90 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2319 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 24 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 42 0 0 0 0 [0,3])) (DF 7) (DF 7) (DF 3) (SB (SW 69 0 0 0 0 [6,0,3])) (DF 3) (DF 7) (DF 7)) (SB (SW 154 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2319 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 24 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 42 0 0 0 0 [0,3])) (DF 7) (DF 7) (DF 3) (SB (SW 69 0 0 0 0 [5,0,3])) (DF 3) (DF 7) (DF 7)) (SB (SW 154 2 0 0 0 [1,3,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 5161 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 573 0 1 0 0 [0,1,2,4]))))) (DL 4))) (DL 0))) (SB (SW 42 0 0 0 0 [0,3])) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (SB (SW 24 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 86 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 573 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 5) (DF 7) (DF 5) (DF 3) (SB (SW 69 0 0 0 0 [6,0,3])) (DF 3) (DF 7) (DF 5)) (SB (SW 154 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 573 0 1 0 0 [0,1,2,4])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 5) (DF 7) (DF 3) (DF 3) (DF 5) (DF 7) (DF 7) (DF 3)) (SB (SW 173 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 573 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 3) (SB (SW 69 0 0 0 0 [6,0,3])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 7) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 575 0 2 0 0 [0,1,3,7])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 6) (DF 5) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 5)) (SB (SW 154 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 5164 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 575 0 2 0 0 [0,1,3,7])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 6) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (SB (SW 173 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 2298 2 0 1 0 [5,6,7,0,3]))) (DL 5))) (DG 2 0))) (DL 0))) (SB (SW 863 0 1 0 0 [5,0,1,2,3])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 2692 1 2 0 0 [3,4,5,6,2,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2680 0 1 2 0 [0,1,2,3,4,7])) (DG 7 0)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 7)) (SB (SW 127 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 5169 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2682 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 127 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4828 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4838 0 2 1 0 [0,1,3,2,6,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4)) (SB (SW 131 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 884 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 98 1 0 0 0 [6,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 4) (DF 2) (SB (SW 1003 0 2 0 0 [0,2,3,4,5])) (DF 2) (DF 2) (DF 4)) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 5173 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2683 0 1 2 0 [0,1,2,3,5,6]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)) (SB (SW 131 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2684 0 1 2 0 [0,1,2,3,5,7]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)) (SB (SW 904 1 2 0 0 [0,3,1,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 887 0 2 0 0 [0,1,3,5,7])))) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 202 2 0 0 0 [1,1,3,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 884 0 1 0 0 [0,1,2,3,4])) (DG 5 1))) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 5) (SB (SW 978 1 0 0 0 [7,4,6,2,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 6) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 3) (DF 2) (DF 7) (DF 2) (DF 2) (DF 3))
]
private theorem sl62_ok : checkNarSlice certNarTbl 5176 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4835 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4839 0 2 1 0 [0,1,3,2,6,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2685 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3625 0 2 1 0 [0,1,3,2,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 106 0 0 0 0 [6,0,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2685 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3625 0 2 1 0 [0,1,3,2,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 30 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 5180 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4836 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2711 0 2 1 0 [0,3,2,6,7,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1360 0 1 0 0 [0,1,2,6,6,5])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 29 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 2 0 0 [0,1,3,5,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 2 0 0 [0,1,3,5,7]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 647 0 1 0 0 [0,3,5,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (SB (SW 106 2 0 0 0 [1,3,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4837 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3674 0 2 1 0 [0,3,2,6,7,5,4])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1048 0 1 0 0 [6,1,2,5,4])) (DN (SW 879 0 1 0 0 [0,6,2,5,4]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 29 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 5183 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 885 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 106 0 0 0 0 [6,0,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 106 2 0 0 0 [3,4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 106 1 0 0 0 [0,1,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [5,7,6,0,1])) (DN (SW 583 1 2 0 0 [3,4,5,7]))) (DG 4 0))) (DG 2 0))) (DL 0))) (SB (SW 30 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 106 1 0 0 0 [0,1,0])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4835 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 131 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2685 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 131 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 131 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 5186 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 885 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1003 0 1 0 0 [0,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 669 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1667 0 1 0 0 [6,0,1,2,7,4,5])) (DF 3)) (SB (SW 302 0 2 0 0 [0,2,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 885 0 1 0 0 [0,1,2,4,5]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2562 0 1 2 0 [1,2,3,4,7]))))) (DG 2 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 202 2 0 0 0 [1,1,3,5])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 5190 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,3,4])) (DG 7 0)) (DL 5))) (DG 2 0))) (DL 0))) (DF 7) (DF 5) (DF 5) (DF 6) (SB (SW 196 1 0 0 0 [5,3,5,4])) (DF 5) (DF 5) (DF 5)) (SB (SW 985 0 2 0 0 [0,2,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 196 1 0 0 0 [0,1,0,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [5,7,6,0,1])) (DN (SW 2764 1 2 0 0 [3,4,7,6,2,1]))) (DG 4 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1048 2 0 0 0 [3,6,5,2,1])) (DN (SW 925 2 0 0 0 [3,6,5,2,1]))) (DL 3))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 29 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 887 0 2 0 0 [0,1,3,6,7])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 729 0 2 0 0 [4,3,5,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 202 2 0 0 0 [1,1,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 3627 0 1 2 0 [0,1,2,3,5,6,7])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 731 0 2 0 0 [3,4,5,6])) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 5194 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 206 1 0 0 0 [4,7,6,5])) (DG 5 0)))) (DL 0)))) (DF 3)) (DF 2) (SB (SW 302 0 2 0 0 [0,2,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4861 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0)) (DL 5)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1668 0 2 0 0 [3,0,1,4,5,6,7])) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 196 0 0 0 0 [5,0,5,1])) (DF 4) (DF 5) (DF 4)) (SB (SW 994 2 1 0 0 [3,4,5,0,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 887 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))))) (DL 0))) (DF 3) (SB (SW 729 0 1 0 0 [6,2,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4854 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 5198 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4855 0 1 2 0 [0,1,2,3,4,5,6,7]))))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3631 0 1 2 0 [0,1,2,4,5,6,7])) (DG 7 0)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 3632 0 1 2 0 [0,1,2,4,5,6,7]))))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 3634 0 1 2 0 [0,1,2,3,5,6,7])))) (DG 2 1)))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 731 0 2 0 0 [3,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 251 0 2 0 0 [0,2,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 251 0 2 0 0 [0,2,7])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 160 2 0 0 0 [4,4,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1149 1 2 0 0 [2,0,3,4,1,5])) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 5202 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 251 0 2 0 0 [0,2,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 2 0 0 [0,2,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 982 0 2 0 0 [0,3,2,4,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1303 2 1 0 0 [1,5,0,2,4,3])) (DF 0) (DF 0) (SB (SW 1034 2 1 0 0 [1,0,2,4,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DN (SW 747 1 2 0 0 [3,4,5,6])) (DG 2 1)))))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 6) (DF 2)) (DF 5) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 573 2 0 0 0 [5,7,6,0])) (DG 4 1)) (DL 5)) (DG 1 1)))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 4) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 573 2 0 0 0 [4,7,5,0])) (DG 5 0)) (DL 4)) (DG 1 1)))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 69 0 0 0 0 [2,0,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 3) (DF 1)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2742 0 2 1 0 [0,2,7,3,5,4]))))))) (DL 0))) (SB (SW 1859 1 2 0 0 [0,0,3,4,1,5,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl70_ok : checkNarSlice certNarTbl 5207 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4885 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 6) (DF 2) (SB (SW 985 0 1 0 0 [0,2,3,5,4])) (DF 2) (DF 2) (DF 6)) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 3) (DF 1) (SB (SW 98 2 0 0 0 [3,4,5])) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4835 1 0 2 0 [2,4,3,5,0,1,6,7])) (DN (SW 4839 1 0 2 0 [2,4,3,5,0,1,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,1,2,4])) (DN (SW 583 0 1 0 0 [0,1,2,4]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2685 1 0 2 0 [2,4,3,5,0,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 583 0 1 0 0 [0,1,2,4]))) (DG 5 0))) (DG 1 0))) (DL 0))) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 1 0 0 0 [2,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl71_ok : checkNarSlice certNarTbl 5212 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5067 0 2 1 0 [0,2,1,5,6,7,3,4])))) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 151 2 0 0 0 [4,5,7]))))) (DL 0)))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3689 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1055 0 2 0 0 [3,1,2,4,7]))) (DG 2 0))) (DL 0)))) (DF 1)) (SB (SW 769 1 0 0 0 [6,3,5,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 769 1 2 0 0 [0,3,1,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 253 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (SB (SW 379 2 1 0 0 [1,0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 379 0 1 0 0 [5,6,3])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl72_ok : checkNarSlice certNarTbl 5215 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4902 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 1560 1 0 0 0 [6,4,3,5,1,2]))))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1560 1 2 0 0 [0,2,3,1,6,5]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (DG 2 0))) (DL 0))) (SB (SW 1583 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 6 0) (DR 1)) (DL 1)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 3 1) (DN (SW 1329 1 2 0 0 [1,2,3,4,6,7])))) (DG 2 0)) (DL 1))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4918 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 7 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 127 0 0 0 0 [0,4,2])) (DF 4) (DF 4) (DF 4)) (DF 7) (DF 7) (DF 7) (DF 7) (SB (SW 127 0 0 0 0 [0,6,3])) (DF 7) (DF 7) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 127 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 913 0 1 0 0 [0,1,2,3,4])) (DG 7 0)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 5218 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4919 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4920 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2204 1 0 2 0 [3,5,1,6])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3348 1 0 2 0 [3,5,1,2,7,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1917 0 1 0 0 [0,6,2,1,7,7,3,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1917 2 1 0 0 [1,1,5,6,0,0,4,2])) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 127 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 1355 0 2 0 0 [3,1,2,4,5,6])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2616 1 0 2 0 [3,5,4,6,0,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2758 0 1 2 0 [0,1,2,4,6,7])) (DG 2 1)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1))
]
private theorem sl74_ok : checkNarSlice certNarTbl 5223 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 262 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3383 1 0 2 0 [3,5,1,2,7,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2758 0 1 2 0 [0,1,2,3,5,7])) (DG 2 1)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 30 0 0 0 0 [0,3])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3383 1 0 2 0 [3,5,1,2,7,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2758 0 1 2 0 [0,1,2,3,5,7])) (DG 2 1)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 263 0 1 0 0 [0,1,3]))) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (SB (SW 26 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 1 2 0 0 [4,3,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3363 1 2 0 0 [4,3,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (SB (SW 99 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 5227 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [7,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3363 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (SB (SW 577 2 0 0 0 [4,6,3,2])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2056 0 2 1 0 [2,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4666 1 0 2 0 [3,5,4,6,0,1,2,7])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1364 0 2 0 0 [0,3,1,2,4,5])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,7])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [7,5])) (DG 5 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,6])) (DG 7 0)) (BP 2 (DN (SW 3491 1 2 0 0 [2,4,5,3,7,0,1])) (DG 7 0))) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 71 1 0 0 0 [6,2,5])) (DF 5) (DF 5) (SB (SW 180 1 0 0 0 [6,2,6,4])) (DF 5) (DF 7) (DF 5)) (DF 1) (SB (SW 176 2 0 0 0 [3,4,5])) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 5231 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 476 2 1 0 0 [7,6,5]))) (BP 2 (DG 2 1) (DN (SW 3740 0 2 1 0 [0,2,7,6,3,4,5])))) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0))) (SB (SW 98 1 0 0 0 [6,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 979 1 2 0 0 [0,4,1,5,6])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 5) (DF 6) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 4927 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 4 0)) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 895 1 2 0 0 [0,2,3,5,4]))) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 98 1 0 0 0 [6,2,3])) (DF 4) (DF 4) (SB (SW 98 1 0 0 0 [6,2,3])) (DF 4) (DF 5) (DF 4) (DF 5)) (DF 3) (DF 1) (DF 1) (DF 3) (SB (SW 722 2 0 0 0 [2,4,3,1])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4928 0 1 2 3 [0,1,2,3,4,5,6,7])) (DN (SW 2761 0 1 2 0 [0,1,2,4,5,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2761 0 2 1 0 [0,2,1,7,6,4])) (DN (SW 2762 0 1 2 0 [0,1,2,4,5,7]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1912 2 1 0 0 [1,1,6,5,0,0,4,3])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl77_ok : checkNarSlice certNarTbl 5234 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3401 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 102 1 0 0 0 [0,2,3])) (DG 4 1)) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4837 1 2 0 0 [2,4,5,3,7,6,0,1])) (DN (SW 3674 1 0 2 0 [2,3,5,0,1,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 2764 0 1 2 0 [0,1,4,5,6,7])) (DN (SW 2763 0 1 2 0 [0,1,4,5,6,7]))) (DG 5 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1048 1 2 0 0 [0,3,4,5,6])) (DN (SW 879 1 2 0 0 [0,0,4,5,6]))) (DG 4 0)) (BS 2 (BP 2 (DN (SW 925 1 2 0 0 [0,3,4,5,6])) (DN (SW 928 1 2 0 0 [0,3,4,5,6]))) (DG 4 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5059 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1337 0 2 0 0 [0,3,1,2,4,5])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1002 1 0 0 0 [3,3,4,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 2 0 0 [3,4,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 5237 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4934 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4932 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1754 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1)) (DF 2) (SB (SW 1459 1 0 0 0 [3,5,4,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 1 2 0 0 [3,4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3864 0 2 1 0 [0,2,1,6,7,4,5])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3861 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1388 0 2 0 0 [0,3,1,2,4,5])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1782 0 1 0 0 [0,6,2,1,3,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 1 2 0 0 [0,4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 0) (BP 2 (DG 3 1) (DG 7 1)))) (BP 1 (DG 2 1) (BS 2 (DG 7 0) (BP 2 (DG 3 1) (DN (SW 1329 0 1 0 0 [0,1,2,4,5,6])))))) (DG 1 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 5240 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 476 2 0 0 0 [7,6,1]))) (BP 2 (DG 5 1) (DN (SW 5004 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1))) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 979 0 2 0 0 [3,1,4,5,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 608 0 1 0 0 [0,1,3,4])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DG 4 0)))) (DL 0))) (SB (SW 424 1 2 0 0 [0,4,5])) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 56 1 0 0 0 [0,3])) (DG 4 1)) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 2) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 5) (DF 5)) (DF 4) (DF 5) (DF 4) (DF 1) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 4) (DF 4))
]
private theorem sl80_ok : checkNarSlice certNarTbl 5243 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 608 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 328 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 5 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 328 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 5 0)) (DG 4 0)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 1020 2 1 0 0 [1,5,6,0,2])) (DF 0) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 106 0 0 0 0 [3,0,3])) (DF 4) (DF 1) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1986 0 1 2 0 [1,5,7])) (DG 5 1)) (DG 5 0)) (DR 2)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2790 0 1 2 0 [0,1,2,3,5,7])) (DG 5 1)) (DG 5 0)) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 3490 1 0 2 0 [2,4,3,5,0,1,6])) (DR 6)) (DG 5 0)) (DR 2)))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 71 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 106 0 0 0 0 [2,0,2])) (DF 2) (DF 1) (SB (SW 30 0 0 0 0 [0,2])) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 218 1 0 0 0 [4,1]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 845 1 0 0 0 [7,7,3,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (SB (SW 379 2 1 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 5245 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3383 1 0 2 0 [3,5,1,2,7,6])) (DG 2 1)) (DG 2 0)) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 30 0 0 0 0 [0,3])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4966 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 7 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 288 1 2 0 0 [3,5,7])) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4999 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))))) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5000 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 5248 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 476 1 0 0 0 [4,3,1])) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5002 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))))) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5003 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 476 2 0 0 0 [7,6,1]))) (BP 2 (DG 5 1) (DN (SW 5004 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1))) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 979 0 2 0 0 [3,1,4,5,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3590 1 0 2 0 [3,4,5,1,2,7,6]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1351 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0)))) (DF 1)) (SB (SW 768 1 0 0 0 [7,4,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (SB (SW 846 1 2 0 0 [0,0,4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 5252 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5009 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2607 1 2 0 0 [5,4,6,1,2]))))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 773 1 2 0 0 [0,3,4,1])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3398 1 0 2 0 [4,5,1,2,7,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5015 0 2 1 0 [0,2,1,6,7,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 589 0 1 0 0 [6,2,7,4])) (DN (SW 1295 0 1 0 0 [6,6,2,1,4,5]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1074 0 2 0 0 [3,1,2,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 91 0 0 0 0 [3,4,2])) (DG 1 0)) (DL 0)))) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [1,5,0,4])) (DR 1)) (DL 1)) (BS 2 (BP 2 (DN (SW 1295 2 1 0 0 [1,1,5,6,4,3])) (DR 1)) (DL 1))) (DL 0))) (TR (D (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [1,0,2])) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1583 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))
]
private theorem sl84_ok : checkNarSlice certNarTbl 5256 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5011 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (DG 4 0) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5013 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 746 2 0 0 0 [4,6,5,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 214 2 0 0 0 [4,5])) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (DG 4 0) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 724 1 0 0 0 [7,5,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2224 2 1 0 0 [7,6,5,1]))) (BP 2 (DG 2 1) (DN (SW 5016 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 502 0 1 0 0 [2,1,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 262 1 2 0 0 [0,4,6]))) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1))
]
private theorem sl85_ok : checkNarSlice certNarTbl 5259 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2587 2 1 0 0 [7,6,4,2,1])) (DG 2 1)) (BP 2 (DN (SW 5018 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 574 1 0 0 0 [7,5,4,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 502 0 1 0 0 [2,1,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 303 2 1 0 0 [1,6,0])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 746 2 0 0 0 [4,6,5,1])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 4 1)) (BP 2 (DN (SW 305 0 2 0 0 [0,1,5])) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 5 0)) (BP 2 (DN (SW 305 0 2 0 0 [0,1,5])) (DG 5 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 2) (SB (SW 1153 2 0 0 0 [4,4,7,6,5,3])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 7 0) (DR 4)) (DL 4)) (DG 1 0)) (DL 3)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 5262 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5407 1 0 2 0 [3,4,5,0,1,2,7,6])) (DN (SW 5376 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4064 0 1 2 0 [0,1,2,4,5,6,7])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 607 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 1367 0 1 0 0 [6,6,2,7,4,5])) (DF 2)) (DF 1) (SB (SW 999 0 2 0 0 [0,3,1,2,4])) (DF 1) (DF 1) (SB (SW 1753 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4793 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4057 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 5) (SB (SW 471 0 2 0 0 [1,2,6])) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1557 2 1 0 0 [1,5,6,0,4,3])) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 5264 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5400 0 2 1 0 [0,2,1,5,6,7,3,4])) (DN (SW 4055 0 2 1 0 [0,2,1,6,7,3,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)) (DG 1 0))))) (DF 4) (DF 1)) (DF 4) (DF 2) (SB (SW 999 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1730 0 1 0 0 [5,5,2,1,6,3,4]))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1562 1 2 0 0 [0,2,3,1,6,5])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5325 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3998 0 1 2 0 [0,1,2,3,4,6,7]))))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 133 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 5266 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3999 0 1 2 0 [0,1,2,3,4,6,7])) (DG 3 1)))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (SB (SW 1755 0 1 0 0 [0,3,1,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 133 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 1) (BP 2 (DR 5) (DN (SW 4000 0 1 2 0 [0,1,2,3,4,5,7]))))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 5323 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 731 0 2 0 0 [3,4,5,6])) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4001 0 1 2 0 [0,1,2,4,5,6,7]))))))) (BP 0 (DR 0) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 4002 0 1 2 0 [0,1,2,3,5,6,7])))) (DG 2 1)))) (BP 0 (DR 0) (DG 1 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 731 0 2 0 0 [3,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 5269 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 4010 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 6 1))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 1701 0 1 0 0 [6,0,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (SB (SW 133 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 133 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5374 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3392 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1))) (DR 3)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 472 0 1 0 0 [2,1,5])) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 774 1 0 0 0 [7,5,4,1])) (DR 3))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 472 0 2 0 0 [1,2,6])) (DG 2 1)))) (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 774 2 0 0 0 [4,6,5,2])) (DR 4)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (SB (SW 1120 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 5274 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2088 1 2 0 0 [6,2,3])) (DG 3 1)) (BP 2 (DN (SW 2079 1 2 0 0 [6,5,7])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2021 0 1 2 0 [2,3,6])) (DG 3 1)) (BP 2 (DN (SW 2023 0 1 2 0 [2,5,6])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 1199 0 1 0 0 [7,7,3,2,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 430 1 2 0 0 [0,4,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3400 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DN (SW 344 0 1 0 0 [6,1,7]))) (DL 7)) (BS 1 (DG 1 0) (DL 7))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 465 0 2 0 0 [1,2,6])) (DF 5) (DF 1) (DF 1) (DF 5) (DF 5) (DF 5) (DF 1)) (SB (SW 765 1 2 0 0 [0,3,4,6])) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 2) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 5276 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5395 1 0 2 0 [3,4,5,0,1,2,7,6])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4081 0 1 2 0 [0,1,2,4,5,6,7]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 426 1 0 0 0 [7,4,2])) (DN (SW 392 0 1 0 0 [6,1,5]))) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2)) (DF 7) (DF 5) (DF 1) (DF 1) (DF 7) (DF 5) (DF 5) (DF 1)) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 5278 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2])) (DN (SW 3420 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2]))))))))) (SB (SW 1591 0 2 0 0 [3,3,1,2,4,5,6])) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1598 0 2 0 0 [3,3,1,2,4,5,6])) (DF 5) (DF 1)) (DF 2) (SB (SW 1742 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0) (DF 0) (SB (SW 1255 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (SB (SW 1744 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 5279 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [6,7,2,1,5,4]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 613 0 1 0 0 [6,6,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DN (SW 69 0 0 0 0 [6,0,2]))) (DL 7)) (DG 2 0)) (DL 6))))) (SB (SW 369 2 0 0 0 [4,2,1])) (DF 5) (DF 1) (DF 1) (DF 5) (DF 5) (DF 5) (DF 1)) (DF 2) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 2) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 5280 sl94 = true := rfl

private def st_5281 : NState := [(NF [0] [] [] [] 5 5),(NF [0,1,0] [[0],[0]] [] [] 7 5),(NF [0,2,0] [[0,1],[]] [] [] 7 7),(NF [1,0,1] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0,1],[]] [] [] 7 7),(NF [2] [] [] [] 7 7),(NF [2,0,2] [[],[0,1]] [] [] 2 7),(NF [2,1,2] [[],[0,1]] [] [] 2 7)]
private def t3 : NarTree := (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3349 2 0 1 0 [6,7,2,1,4,3])) (DN (SW 3418 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3370 1 2 0 0 [4,3,7,6,1,2]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3373 1 2 0 0 [4,3,7,6,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3373 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,3,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [4,3,7,6,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3420 2 0 1 0 [6,7,2,1,4,3]))) (DG 2 0))))))) (DF 1) (SB (SW 1727 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)) (DG 1 0))))) (DF 1) (SB (SW 1729 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (SB (SW 1727 1 2 0 0 [0,0,2,3,1,6,5])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 1 2 0 0 [0,2,3,1,6]))) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [0,1,4])) (DF 0))) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,2,3,1,6,5])) (DF 0))
private theorem t3_ok : checkNarTree certNarTbl st_5281 4 t3 = true := rfl
private def t2 : NarTree := FR 2 t3 (SB (SW 1513 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (SB (SW 714 0 1 0 0 [5,2,1,6])) (DF 2) (SB (SW 614 0 1 0 0 [5,5,1,6])) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [5,2,1,6,3,4]))
private theorem t2_ok : checkNarTree certNarTbl st_5281 0 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private theorem st_5281_ok : ∃ st tr, certNarTbl.get 5281 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_5281) (tr := t2) rfl (checkNarRoot_of rfl t2_ok)

private def sl95 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5366 1 0 2 0 [3,4,5,0,1,2,7,6])) (DN (SW 5369 1 0 2 0 [3,4,5,0,1,2,7,6]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4777 1 0 2 0 [3,4,5,0,1,2,7,6])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 589 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 992 0 1 0 0 [6,2,3,7,4])) (DF 2)) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5368 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 992 0 1 0 0 [6,2,3,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 5282 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5407 1 0 2 0 [3,4,5,0,1,2,7,6])) (DN (SW 5410 1 0 2 0 [3,4,5,0,1,2,7,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4064 0 1 2 0 [0,1,2,4,5,6,7])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 607 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 1367 0 1 0 0 [6,6,2,7,4,5])) (DF 2)) (DF 1) (SB (SW 999 0 2 0 0 [3,3,1,2,4])) (DF 1) (DF 1) (SB (SW 1753 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5410 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4064 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1002 1 0 0 0 [7,7,4,6,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 1000 0 2 0 0 [3,3,1,2,4])) (DF 1) (DF 1) (SB (SW 471 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 5284 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5408 1 0 2 0 [3,4,5,0,1,2,7,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1375 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5409 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1367 0 1 0 0 [6,6,2,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4793 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4088 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 5) (SB (SW 471 0 2 0 0 [1,2,6])) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1557 2 1 0 0 [1,5,6,0,4,3])) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 5286 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5400 0 2 1 0 [0,2,1,5,6,7,3,4])) (DN (SW 4066 0 2 1 0 [0,2,1,6,7,3,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)) (DG 1 0))))) (DF 4) (DF 1)) (DF 4) (DF 2) (SB (SW 999 0 1 0 0 [5,5,2,1,6])) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1730 0 1 0 0 [5,5,2,1,6,3,4]))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1562 1 2 0 0 [0,2,3,1,6,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4797 2 0 1 0 [5,6,7,0,2,1,4,3])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1459 2 0 0 0 [4,7,6,3,2,1])))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 5289 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5400 0 2 1 0 [0,2,1,5,6,7,3,4])) (DN (SW 4066 0 2 1 0 [0,2,1,6,7,3,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3358 2 0 1 0 [6,7,2,1,4,3]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1917 0 2 0 0 [3,3,1,2,4,4,6,7])) (DG 7 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 4) (DF 2) (SB (SW 1000 0 1 0 0 [5,5,2,1,6])) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1596 0 1 0 0 [5,5,2,1,6,3,4]))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1559 1 2 0 0 [0,2,3,1,6,5])) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 5291 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0))))) (SB (SW 341 1 2 0 0 [0,4,5])) (SB (SW 1568 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DG 4 1) (DN (SW 1090 1 2 0 0 [0,3,4,1,6]))) (DL 1))) (DL 0)))) (DF 0) (SB (SW 1571 1 2 0 0 [0,3,4,1,6,5])) (DF 0)) (SB (SW 1727 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [6,6,2,1,7,4,5]))) (SB (SW 1727 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1729 0 2 0 0 [3,3,1,2,4,5,6])))
]
private theorem sl100_ok : checkNarSlice certNarTbl 5292 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3373 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,4,7,6,1,2])) (DN (SW 3420 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2]))) (DG 1 0))))))) (SB (SW 1598 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [3,3,1,2,4,5,6]))) (DF 2) (SB (SW 1567 2 1 0 0 [1,5,6,0,4,3])) (DF 0) (DF 0) (SB (SW 1256 2 1 0 0 [1,1,5,6,0,4])) (DF 0) (SB (SW 1570 1 2 0 0 [0,3,4,1,6,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5364 1 0 2 0 [3,4,5,0,1,2,7,6]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0) (DF 1) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 5293 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3349 2 0 1 0 [6,7,2,1,5,4])) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))))))) (SB (SW 1517 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (SB (SW 986 0 1 0 0 [6,2,1,7,4])) (DF 2) (SB (SW 964 0 1 0 0 [6,6,1,7,7])) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [6,6,2,1,7,7,4,5]))) (SB (SW 1207 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (DF 3) (SB (SW 719 2 0 0 0 [4,5,3,1])) (DF 5) (SB (SW 1518 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (DF 3)) (SB (SW 1207 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (DF 0) (SB (SW 719 2 1 0 0 [1,6,0,3])) (DF 2) (SB (SW 1518 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 5295 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,4,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DG 2 0) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5]))))))))) (SB (SW 1208 0 2 0 0 [3,1,2,4,5,6])) (DF 5) (DF 3) (DF 5) (DF 5) (SB (SW 1742 0 2 0 0 [3,3,1,2,4,5,6])) (DF 5) (DF 3)) (SB (SW 1208 1 2 0 0 [0,3,4,1,6,5])) (DF 2) (DF 0) (DF 2) (DF 2) (SB (SW 1742 1 2 0 0 [0,0,3,4,1,6,5])) (DF 2) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 5296 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [6,7,2,1,5,4]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 964 0 1 0 0 [6,6,1,7,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 69 0 0 0 0 [6,0,2]))) (DL 7))) (DL 6))))) (SB (SW 370 2 0 0 0 [4,2,1])) (DF 5) (DF 3) (DF 5) (DF 5) (DF 5) (DF 5) (DF 3)) (SB (SW 370 2 1 0 0 [1,4,3])) (DF 2) (DF 0) (DF 2) (DF 2) (DF 2) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3400 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 344 0 1 0 0 [6,1,7]))) (DL 7))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 455 0 2 0 0 [1,2,6])) (DF 5) (DF 3) (SB (SW 765 0 2 0 0 [3,1,2,5])) (DF 5) (DF 5) (DF 5) (DF 3)) (SB (SW 455 1 2 0 0 [3,4,5])) (DF 2) (DF 0) (SB (SW 765 1 2 0 0 [0,3,4,6])) (DF 2) (DF 2) (DF 2) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 5297 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5396 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4082 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 2) (SB (SW 1919 1 0 0 0 [3,7,5,4,0,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 3) (DF 1) (DF 5) (DF 1) (DF 5) (DF 3)) (SB (SW 463 1 2 0 0 [3,4,6])) (DF 2) (DF 0) (DF 1) (DF 6) (DF 2) (DF 2) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 5299 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3349 2 0 1 0 [6,7,2,1,5,4])) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3373 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))))))) (SB (SW 719 2 0 0 0 [4,5,3,1])) (SB (SW 1518 0 2 0 0 [3,1,2,4,5,6])) (DF 3) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,5]))) (DG 2 0)))))) (DF 1) (SB (SW 1743 0 2 0 0 [3,3,1,2,4,5,6])) (DF 3)) (SB (SW 1512 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (SB (SW 987 0 1 0 0 [6,2,1,7,4])) (DF 2) (SB (SW 613 1 0 0 0 [7,7,4,6])) (DF 2) (DF 2) (SB (SW 1906 1 0 0 0 [7,7,5,4,0,6,1,2]))) (SB (SW 1714 2 1 0 0 [1,5,6,0,0,4,3])) (DF 2) (DF 0) (DF 1) (DF 2) (SB (SW 1727 1 2 0 0 [0,0,3,4,1,6,5])) (DF 2) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 5300 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5394 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 5390 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5376 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4064 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (DG 2 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1921 0 1 0 0 [6,6,2,1,7,7,4,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1002 1 0 0 0 [7,7,4,6,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 2 0))))) (DF 2)) (DF 1) (SB (SW 988 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (SB (SW 1763 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 1) (DF 0) (DF 2) (SB (SW 916 1 2 0 0 [0,2,3,4,1])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5392 0 1 2 0 [0,1,2,3,4,5,6,7]))) (BP 2 (DG 2 1) (DN (SW 5389 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5408 1 0 2 0 [3,4,5,0,1,2,7,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 833 0 1 0 0 [6,2,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1764 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 1) (DF 0) (DF 2) (DF 6) (DF 1) (DF 1) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 5301 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5400 0 2 1 0 [0,2,1,5,6,7,3,4])) (DN (SW 4055 0 2 1 0 [0,2,1,6,7,3,4]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0))))))) (SB (SW 719 2 0 0 0 [4,6,3,1])) (DF 4) (DF 1) (DF 1) (DF 4) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)))))) (DF 4) (DF 1)) (DF 4) (DF 2) (SB (SW 1358 0 1 0 0 [5,2,1,6,6,3])) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1910 0 1 0 0 [5,5,2,1,6,6,3,4]))) (SB (SW 251 2 1 0 0 [1,6,2])) (DF 2) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 5303 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5400 0 2 1 0 [0,2,1,5,6,7,3,4])) (DN (SW 4055 0 2 1 0 [0,2,1,6,7,3,4]))) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3374 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3358 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0))))))) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,1,2,4,6]))) (DG 2 0)))))) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1917 0 2 0 0 [3,3,1,2,4,4,6,7])) (DG 7 0)) (DG 2 0))) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0))))) (DF 1)) (DF 4) (DF 2) (SB (SW 988 0 1 0 0 [5,2,1,6,3])) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1911 0 1 0 0 [5,5,2,1,6,6,3,4]))) (DF 3) (DF 2) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 5403 0 2 1 0 [0,2,1,5,6,7,3,4])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 5401 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4085 0 1 2 0 [0,1,2,3,4,6,7])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1168 0 2 0 0 [3,1,2,4,4,6])) (DG 2 1))) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (SB (SW 1764 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 0) (DF 1) (DF 3) (DF 1) (DF 1) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 5304 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5369 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4777 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (BP 1 (DG 1 1) (DN (SW 845 1 0 0 0 [3,7,4,6,2])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5367 1 0 2 0 [3,4,5,0,1,2,7,6]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 2155 0 2 1 0 [0,2,1,7])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 5402 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 1012 0 2 0 0 [3,3,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 0) (DF 1) (DF 3) (DF 1) (DF 1) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 5306 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5365 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 992 0 1 0 0 [6,2,7,7,4])) (DG 1 1)) (DG 1 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 373 0 2 0 0 [3,2,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 916 1 2 0 0 [0,2,3,4,1])) (DF 1) (DF 0) (DF 2) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5364 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 1) (DF 0) (DF 2) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 5309 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5374 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3392 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 472 0 1 0 0 [2,1,5])) (DG 1 1)))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 774 1 0 0 0 [7,5,4,1])) (DG 5 0))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 472 0 2 0 0 [1,2,6])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 774 2 0 0 0 [4,6,5,2])) (DR 4)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (SB (SW 1120 1 2 0 0 [0,3,4,1,5])) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5371 0 2 1 0 [0,2,1,6,7,3,4,5])))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 471 0 2 0 0 [1,2,6]))))) (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 5311 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5373 0 2 1 0 [0,2,1,5,6,7,3,4])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 4 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 1375 0 2 0 0 [3,3,1,2,4,6])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))))) (DF 1)) (DF 2) (SB (SW 373 0 1 0 0 [5,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5370 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5372 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,3,4,1])) (DR 1))) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 2) (SB (SW 792 0 1 0 0 [2,1,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 0 2 0 0 [1,2,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl113_ok : checkNarSlice certNarTbl 5313 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5413 0 1 2 0 [0,1,2,3,4,5,6,7]))) (BP 2 (DG 2 1) (DN (SW 5411 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 4073 0 2 1 0 [0,2,1,6,7,4,5])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1336 0 1 0 0 [6,6,2,1,7,4])) (DG 5 0))) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 7) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 1) (SB (SW 1552 1 2 0 0 [0,3,4,1,6,5])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 5416 0 2 1 0 [0,2,1,5,6,7,3,4])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 5414 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1337 0 2 0 0 [3,3,1,2,4,6])) (DG 2 1))) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1782 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 356 1 2 0 0 [0,3,5])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3808 2 0 1 0 [7,0,3,1,2,6,5]))) (DL 7)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 1384 0 1 0 0 [0,3,1,2,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl114_ok : checkNarSlice certNarTbl 5316 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3819 0 2 1 0 [0,1,3,2,7,6,5])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1768 0 1 0 0 [0,3,1,2,4,6,5])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3821 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2843 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (SB (SW 1768 0 1 0 0 [0,3,1,2,4,6,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5030 1 0 2 0 [4,0,2,1,3,5,6,7])) (DG 3 1)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 1385 0 2 0 0 [0,2,1,3,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 2838 1 0 2 0 [3,4,5,1,6,7])) (DG 5 1)))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (SB (SW 160 2 0 0 0 [4,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl115_ok : checkNarSlice certNarTbl 5319 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5042 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 471 0 2 0 0 [2,3,5])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 5043 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 188 2 0 0 0 [3,3,5,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5048 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1741 0 1 0 0 [0,1,3,2,4,5,6])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5046 0 2 1 0 [0,1,3,2,7,4,6,5])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3823 0 2 1 0 [0,1,3,2,7,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (SB (SW 471 0 1 0 0 [3,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl116_ok : checkNarSlice certNarTbl 5324 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 3824 0 1 2 0 [0,1,2,3,4,5,7])) (DG 5 0))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 5049 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 178 2 0 0 0 [4,3,5])) (DR 3))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 2846 0 2 1 0 [0,1,3,7,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DG 7 0) (DN (SW 2334 0 2 1 0 [0,1,3,2,7]))) (BP 2 (DG 7 0) (DG 7 0)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 38 0 0 0 0 [0,3])) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 884 0 2 0 0 [4,1,3,5,6])) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 0) (SB (SW 44 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 2 0 0 0 [1,5])))
]
private theorem sl117_ok : checkNarSlice certNarTbl 5329 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 2330 2 0 1 0 [5,6,1,2,4]))) (DL 5))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (SB (SW 884 0 1 0 0 [5,1,2,6,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 1) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 2847 0 1 2 0 [0,1,2,4,6,7]))) (BP 2 (DG 7 0) (DG 7 0)))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 144 1 0 0 0 [3,5,4])) (DF 7) (DF 6) (DF 6) (DF 7) (DF 7) (DF 7) (DF 6)) (SB (SW 38 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 621 0 2 0 0 [0,1,3,7])) (DG 3 1)) (DG 3 0))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 878 2 0 0 0 [5,5,6,0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 284 0 2 0 0 [0,3,7]))) (DG 3 0))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 673 0 2 0 0 [0,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl118_ok : checkNarSlice certNarTbl 5332 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 452 2 0 0 0 [7,6,1])) (DG 6 0)) (DG 6 1))) (DG 3 1)) (BS 1 (BP 1 (DR 2) (BS 2 (DG 6 1) (DG 6 1))) (DG 3 1))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 2 0 0 0 [5,4,1])) (DG 4 0)) (DG 4 1)) (BS 2 (DG 4 1) (DG 4 1))) (DL 0))))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 7) (DF 5) (DF 6) (DF 6)) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))) (DL 0))) (SB (SW 198 0 0 0 0 [0,3,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 71 0 0 0 0 [3,0,2]))) (DL 4))) (DL 0))))) (SB (SW 198 1 0 0 0 [1,0,0,2])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 71 1 0 0 0 [0,1,2]))) (DL 4))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 1767 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1767 0 1 0 0 [0,6,1,2,3,4,5]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 2334 1 2 0 0 [3,5,6,4,7]))) (BP 2 (DG 7 0) (DG 7 0)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (SB (SW 167 1 0 0 0 [0,3,4])) (DF 0) (SB (SW 44 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4]))) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1))
]
private theorem sl119_ok : checkNarSlice certNarTbl 5336 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2334 1 2 0 0 [3,5,6,4,7])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2201 2 0 1 0 [6,2,1,5])) (DN (SW 2066 0 2 1 0 [2,1,5]))) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 819 0 1 0 0 [6,0,3,4,5])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,3,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1352 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1352 0 2 0 0 [3,1,2,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0))))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))
]
private theorem sl120_ok : checkNarSlice certNarTbl 5339 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 334 0 2 0 0 [0,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 241 1 2 0 0 [3,5,7]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 798 1 2 0 0 [0,0,4,1,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 5) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5029 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (DL 0))))) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1154 1 2 0 0 [0,0,3,2,4,6]))) (DL 1))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5029 0 2 1 0 [0,2,1,5,7,6,3,4]))) (DG 2 0))))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1154 2 1 0 0 [1,1,6,4,5,3]))) (DL 1))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7))
]
private theorem sl121_ok : checkNarSlice certNarTbl 5343 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5024 0 2 1 0 [0,2,1,6,7,3,5,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3805 0 2 1 0 [0,2,1,6,7,3,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1259 1 0 0 0 [7,5,3,0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1231 1 0 0 0 [7,7,4,5,3,2])) (DG 5 0)) (DG 1 0))) (DL 0))))) (SB (SW 1259 1 2 0 0 [0,2,4,1,1,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1231 1 2 0 0 [0,0,3,2,4,5]))) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (SB (SW 69 0 0 0 0 [3,0,1])) (DF 1) (SB (SW 1348 0 2 0 0 [3,0,1,2,4,6])) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 380 0 2 0 0 [3,2,4]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2839 0 2 1 0 [0,2,1,7,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl122_ok : checkNarSlice certNarTbl 5347 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5029 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (DL 0))))) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1154 1 2 0 0 [0,0,3,2,4,6]))) (DL 1))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5025 0 2 1 0 [0,2,1,6,7,3,5,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1150 0 1 0 0 [6,6,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1150 2 1 0 0 [1,1,6,0,3,2]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 2330 0 1 2 0 [0,1,4,5,7]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 146 1 0 0 0 [3,4,5]))) (SB (SW 892 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (SB (SW 892 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 44 2 0 0 0 [3,5])))
]
private theorem sl123_ok : checkNarSlice certNarTbl 5349 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 2330 0 1 2 0 [0,1,4,5,7]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 892 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (SB (SW 892 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 44 1 0 0 0 [6,4]))) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 44 2 0 0 0 [3,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2330 0 1 2 0 [0,1,4,5,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 884 2 1 0 0 [1,6,5,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (SB (SW 44 1 0 0 0 [6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 44 1 0 0 0 [6,4]))) (SB (SW 58 2 0 0 0 [4,5])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DN (SW 2838 0 1 2 0 [0,1,2,4,6,7]))))) (DG 1 0))) (DL 0))) (SB (SW 1279 1 2 0 0 [0,3,1,5,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 66 2 0 0 0 [5,4]))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))
]
private theorem sl124_ok : checkNarSlice certNarTbl 5352 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5050 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5061 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))) (DG 1 0))) (DL 0))) (DF 6) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1168 1 2 0 0 [0,3,4,1,1,6])) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (SB (SW 1921 1 0 0 0 [7,7,5,4,6,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 5) (DF 1) (DF 7) (DF 1) (DF 1) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 626 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (DL 2)))) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 143 0 0 0 0 [0,6,1])) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 143 0 0 0 0 [0,4,1])) (DF 2) (DF 4) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (DL 2)))) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 143 0 0 0 0 [0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 143 0 0 0 0 [0,6,1])) (DF 3) (DF 7) (DF 3))
]
private theorem sl125_ok : checkNarSlice certNarTbl 5355 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 143 0 0 0 0 [0,6,1])) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 143 0 0 0 0 [0,4,1])) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 625 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 143 0 0 0 0 [0,4,1])) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [5,6,7])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 625 0 1 0 0 [0,1,2,5]))) (DG 3 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (SB (SW 61 1 0 0 0 [5,6])) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1))
]
private theorem sl126_ok : checkNarSlice certNarTbl 5358 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 625 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 1)) (DF 7) (DF 3) (DF 3) (DF 5) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5062 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2)) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5061 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 992 0 1 0 0 [6,2,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5101 1 0 2 0 [3,4,5,0,1,2,7,6])) (DN (SW 5104 1 0 2 0 [3,4,5,0,1,2,7,6])))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 607 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 1367 0 1 0 0 [6,6,2,7,4,5])) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1753 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1))
]
private theorem sl127_ok : checkNarSlice certNarTbl 5363 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5104 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1002 1 0 0 0 [7,7,4,6,2])) (DG 1 1)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 471 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5102 1 0 2 0 [3,4,5,0,1,2,7,6])))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1375 0 2 0 0 [3,3,1,2,4,5])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5103 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 1367 0 1 0 0 [6,6,2,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5115 0 2 1 0 [0,2,1,5,6,7,3,4])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1459 2 0 0 0 [4,7,6,3,2,1])))) (DG 1 0)) (DL 0)))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl128_ok : checkNarSlice certNarTbl 5367 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5117 0 2 1 0 [0,2,1,5,6,7,3,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1782 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1)) (DF 2) (SB (SW 471 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5113 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (SB (SW 773 1 2 0 0 [0,3,4,1])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5114 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1375 0 1 0 0 [6,6,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5116 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 472 0 1 0 0 [2,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 472 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl129_ok : checkNarSlice certNarTbl 5371 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5058 1 0 2 0 [3,4,5,0,1,2,7,6]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5059 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 7) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1337 0 2 0 0 [3,3,1,2,4,5])) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1002 1 0 0 0 [7,7,4,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 792 1 2 0 0 [3,4,6,5])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2842 0 1 2 0 [0,1,2,3,6,7]))))) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (DF 6) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4])))
]
private theorem sl130_ok : checkNarSlice certNarTbl 5375 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2847 0 1 2 0 [0,1,2,4,6,7])) (DG 5 1)) (BP 2 (DG 7 0) (DG 5 1)))) (DL 3))) (DL 0))) (DF 7) (DF 7) (SB (SW 44 0 0 0 0 [6,1])) (DF 5) (DF 7) (DF 5) (DF 7) (SB (SW 44 0 0 0 0 [6,1]))) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3) (DF 3) (DF 5)) (SB (SW 58 2 0 0 0 [4,5])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2847 0 1 2 0 [0,1,2,4,5,7])) (DG 5 0)) (BP 2 (DG 7 0) (DG 5 0)))) (DL 3))) (DL 0))) (SB (SW 58 2 0 0 0 [4,5])) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3) (DF 3) (DF 6)) (DF 7) (DF 7) (SB (SW 44 0 0 0 0 [5,1])) (DF 5) (DF 7) (DF 5) (DF 7) (SB (SW 44 0 0 0 0 [5,1]))) (SB (SW 58 2 0 0 0 [3,5])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (SB (SW 146 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 578 0 2 0 0 [4,1,3,5])) (DF 2) (DF 2) (SB (SW 578 0 2 0 0 [4,1,3,5])) (DF 2) (DF 4) (DF 2) (SB (SW 44 0 0 0 0 [4,1]))) (DF 3) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 7 0) (DN (SW 5043 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 4 1) (BP 2 (DG 6 0) (DG 5 0)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 59 2 0 0 0 [3,5])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 7) (DF 7) (DF 4) (DF 4) (DF 7) (DF 4) (DF 7) (DF 4))
]
private theorem sl131_ok : checkNarSlice certNarTbl 5378 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3823 0 2 1 0 [0,1,3,2,7,4,5])) (DG 3 1)))))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 6 0)))) (DL 0)))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 4) (DF 5) (DF 2)) (SB (SW 1485 1 2 0 0 [0,2,3,4,1,5])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DN (SW 3825 0 1 2 0 [0,1,2,4,5,6,7]))))))) (DL 0))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 7) (DF 5)) (SB (SW 59 1 0 0 0 [1,2])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,2]))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DN (SW 3822 0 1 2 0 [0,1,2,3,5,6,7]))))))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 4) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 66 2 0 0 0 [5,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5076 0 1 2 3 [0,1,2,3,4,5,6,7])) (DN (SW 5079 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (SB (SW 832 0 1 0 0 [6,2,1,7,4])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (DL 0)))) (SB (SW 1922 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 5) (DF 5) (SB (SW 1270 0 2 0 0 [3,1,2,4,5,6])) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 2) (SB (SW 1270 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 2))
]
private theorem sl132_ok : checkNarSlice certNarTbl 5382 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5079 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (TR (D (BS 0 (DL 6) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 5) (DF 5) (SB (SW 888 0 2 0 0 [3,1,2,4,5])) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 2) (SB (SW 888 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5077 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (SB (SW 1922 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1909 0 1 0 0 [0,6,2,1,3,7,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 5) (DF 5) (SB (SW 1271 0 2 0 0 [3,1,2,4,5,6])) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 2) (SB (SW 1271 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5078 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 964 0 1 0 0 [0,6,1,3,7])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 5) (DF 5) (SB (SW 574 0 2 0 0 [3,1,2,6])) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 2) (SB (SW 574 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (DF 2))
]
private theorem sl133_ok : checkNarSlice certNarTbl 5386 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5051 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5062 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1919 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (DL 3))) (DL 0)))) (DF 2)) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,5,6])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 2) (DF 1) (SB (SW 954 1 2 0 0 [0,0,3,4,6])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5050 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5061 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)))) (DL 3))) (DL 0))) (DF 7) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1168 0 2 0 0 [3,1,2,4,4,5])) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 3) (DF 1) (DF 5)) (DF 2) (SB (SW 1921 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 2) (DF 1) (DF 6) (DF 0) (DF 0) (DF 2))
]
private theorem sl134_ok : checkNarSlice certNarTbl 5389 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5052 1 0 2 0 [3,4,5,0,1,2,7,6])) (DN (SW 5055 1 0 2 0 [3,4,5,0,1,2,7,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (SB (SW 833 0 1 0 0 [6,2,1,7,4])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (DL 0)))) (SB (SW 1775 1 0 0 0 [3,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1270 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 315 0 2 0 0 [3,2,4])) (DR 4)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 3) (DF 1) (SB (SW 1776 0 2 0 0 [0,3,1,2,4,5,6]))) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 1747 2 1 0 0 [1,5,6,0,0,4,3])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5055 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (TR (D (BS 0 (DL 6) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 888 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 1071 2 1 0 0 [1,5,0,4,3])) (DF 0) (DF 0) (DF 2))
]
private theorem sl135_ok : checkNarSlice certNarTbl 5391 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5053 1 0 2 0 [3,4,5,0,1,2,7,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (SB (SW 1775 1 0 0 0 [3,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1906 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1271 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 1777 0 2 0 0 [0,3,1,2,4,5,6]))) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 1466 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5054 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 613 1 0 0 0 [7,7,4,6]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 574 0 2 0 0 [3,1,2,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 502 2 0 0 0 [6,5,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 3) (DF 1) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 724 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (DF 2))
]
private theorem sl136_ok : checkNarSlice certNarTbl 5393 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5089 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 5085 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5104 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (DL 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1921 0 1 0 0 [6,6,2,1,7,7,4,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1002 1 0 0 0 [7,7,4,6,2])) (DG 1 1)) (DL 3))) (DL 0)))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1763 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 1) (DF 2) (SB (SW 924 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5087 0 1 2 0 [0,1,2,3,4,5,6,7]))) (BP 2 (DG 2 1) (DN (SW 5084 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5073 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DL 3))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 833 0 1 0 0 [6,2,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1764 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 1) (DF 2) (DF 6) (DF 0) (DF 0) (DF 1))
]
private theorem sl137_ok : checkNarSlice certNarTbl 5395 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5069 0 2 1 0 [0,2,1,5,6,7,3,4])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5070 0 2 1 0 [0,2,1,5,6,7,3,4]))))))) (DL 0))) (DF 4) (SB (SW 1268 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 4) (SB (SW 642 0 2 0 0 [3,2,6,7])) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 2) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 5091 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (SB (SW 888 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (DF 5) (DF 3) (DF 5) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 744 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5090 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1910 0 1 0 0 [0,6,2,1,3,7,4,5])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (SB (SW 1271 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 5) (DF 3) (DF 5) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 745 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 2))
]
private theorem sl138_ok : checkNarSlice certNarTbl 5397 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2134 0 2 1 0 [0,2,1,7])) (DG 2 1)) (BP 2 (DN (SW 1964 2 0 1 0 [6,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2133 0 2 1 0 [0,2,1,4])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3844 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 3843 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3848 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (SB (SW 1917 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1773 0 1 0 0 [6,6,2,1,7,4,5])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (SB (SW 575 0 2 0 0 [3,1,2,4])) (DF 1) (DF 1) (SB (SW 1012 0 2 0 0 [3,3,2,4,5])) (DF 5) (SB (SW 1758 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 1199 1 2 0 0 [0,0,3,4,1,5])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 5094 0 2 1 0 [0,2,1,5,6,7,3,4])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5115 0 2 1 0 [0,2,1,5,6,7,3,4])))) (DG 1 1)))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 1763 0 2 0 0 [3,3,1,2,4,6,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 959 0 2 0 0 [0,3,2,5,7]))))) (DL 0)))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 1) (DF 1) (DF 6) (DF 0) (DF 0) (DF 1))
]
private theorem sl139_ok : checkNarSlice certNarTbl 5400 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5070 0 2 1 0 [0,2,1,5,6,7,3,4])))) (DG 1 1)))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 178 2 0 0 0 [5,4,7]))))) (DL 0)))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5096 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 1) (DF 4) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5095 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1911 0 1 0 0 [0,6,2,1,3,7,4,5])))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 1) (DF 4) (DF 0) (DF 0) (DF 2))
]
private theorem sl140_ok : checkNarSlice certNarTbl 5402 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5056 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 3830 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1747 2 0 0 0 [4,7,6,3,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1771 0 2 0 0 [3,3,1,2,4,6,7]))) (SB (SW 1074 0 1 0 0 [5,2,1,6,3])) (DF 2) (DF 2) (SB (SW 405 0 1 0 0 [5,1,6])) (SB (SW 1571 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 2 1 0 0 [1,5,6,0,0,3,2])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1771 1 2 0 0 [0,0,2,3,1,6,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3826 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1571 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1551 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1466 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1772 0 2 0 0 [3,3,1,2,4,6,7]))) (SB (SW 1466 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1772 1 2 0 0 [0,0,2,3,1,6,5])))
]
private theorem sl141_ok : checkNarSlice certNarTbl 5405 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5057 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 5060 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 1390 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1336 1 2 0 0 [0,0,3,4,1,6])) (DR 1))) (DR 0)) (DL 0)))) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 722 0 1 0 0 [6,2,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,1,7,5])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1766 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5060 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 992 0 1 0 0 [6,2,7,7,4])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 373 0 2 0 0 [3,2,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 924 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5058 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl142_ok : checkNarSlice certNarTbl 5407 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5059 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 6) (DF 0) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1337 1 2 0 0 [0,0,3,4,1,6])) (DR 1))) (DR 0)) (DL 0)))) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 2 0 0 [1,2,5,6])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5064 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3838 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1753 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 178 1 0 0 0 [3,7,5]))))) (DL 0)))) (DF 2)) (DF 1) (SB (SW 954 0 2 0 0 [3,3,1,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 373 0 2 0 0 [3,2,6])) (DF 1)) (SB (SW 1515 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5063 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3837 0 2 1 0 [0,2,1,6,7,3,4])) (DG 2 1)))))) (DL 0))) (DF 6) (DF 0) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,6,5])) (DR 1))) (DR 0))))) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 2 0 0 [1,2,6,7])) (DF 1)) (DF 2) (SB (SW 1766 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl143_ok : checkNarSlice certNarTbl 5410 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5065 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1071 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)) (SB (SW 744 1 2 0 0 [0,3,4,5])) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5067 0 2 1 0 [0,2,1,5,6,7,3,4])))) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 471 0 2 0 0 [1,2,7]))))) (DL 0)))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5066 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5068 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl144_ok : checkNarSlice certNarTbl 5413 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5071 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 5) (SB (SW 1771 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1771 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 1) (SB (SW 349 1 2 0 0 [0,4,1])) (DF 1) (DF 0) (DF 0) (SB (SW 1584 1 2 0 0 [0,3,4,1,6,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5072 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1771 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 1729 0 1 0 0 [6,6,2,1,7,4,5])) (DG 5 0)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 1580 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1354 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (DF 0) (SB (SW 1581 2 1 0 0 [1,5,6,0,4,3])))
]
private theorem sl145_ok : checkNarSlice certNarTbl 5417 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2235 0 2 1 0 [2,1,4,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1917 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 699 0 2 0 0 [3,1,2,4])) (DF 3) (DF 1) (DF 1) (DF 3) (SB (SW 424 0 2 0 0 [3,2,6])) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 0) (SB (SW 1917 2 1 0 0 [1,1,5,6,0,0,4,3])) (DF 0) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 2975 1 0 2 0 [3,4,0,1,2,6])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1002 1 0 0 0 [7,7,4,6,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 792 1 2 0 0 [3,4,6,5])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 2397 1 0 2 0 [3,4,5,0,2])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 792 1 0 0 0 [5,4,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 792 1 2 0 0 [3,4,6,5])) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1))
]
private theorem sl146_ok : checkNarSlice certNarTbl 5419 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3806 1 0 2 0 [4,5,2,1,3,6,7])) (DG 6 0)) (DG 6 1)) (BS 2 (DG 6 1) (DG 6 1))) (DL 4))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 949 1 2 0 0 [2,0,1,4,5])) (DG 4 0)) (DG 4 1)) (BS 2 (DG 4 1) (DG 4 1))) (DL 2))))) (DF 6) (DF 6) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6) (DF 6)) (DF 6) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 2957 0 2 1 0 [0,1,3,2,5,6]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 383 2 0 0 0 [5,7,6])) (DG 6 0))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 736 2 0 0 0 [5,7,6,1])) (DG 6 0))) (DG 2 1)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 169 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2833 1 0 2 0 [3,5,4,6,2,7])) (DG 6 1)) (DG 6 0)) (BS 2 (DG 6 0) (DG 6 0))) (DL 3))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 3))))) (DF 6) (DF 6) (DF 6) (DF 2) (DF 7) (DF 2) (DF 6) (DF 6)) (SB (SW 61 1 0 0 0 [4,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1223 2 1 0 0 [1,6,0,2,5,4]))) (DF 5) (DF 3) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3) (DF 6))
]
private theorem sl147_ok : checkNarSlice certNarTbl 5422 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2834 1 0 2 0 [2,4,3,5,6,7])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DL 2))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2))))) (SB (SW 61 1 0 0 0 [3,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1331 1 2 0 0 [1,0,3,4,5,6])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 1))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 5) (DF 1) (DF 2) (DF 1) (DF 2) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 383 1 0 0 0 [2,4,3])) (DG 7 0))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 735 1 0 0 0 [2,4,3,1])) (DG 7 0))) (DG 1 1)))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 7) (DF 5)) (SB (SW 71 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 383 1 0 0 0 [2,4,3])) (DG 6 0))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 735 1 0 0 0 [2,4,3,1])) (DG 6 0))) (DG 1 1)))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (SB (SW 71 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 7 0) (DN (SW 4501 1 2 0 0 [3,5,6,4,7,1,2]))) (DG 2 0))))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl148_ok : checkNarSlice certNarTbl 5426 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DG 7 0) (DN (SW 4496 1 2 0 0 [2,4,5,3,7,6,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4496 1 2 0 0 [2,4,5,3,7,6,1])) (DG 5 1)) (DG 5 0))))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DG 7 0) (DN (SW 4500 1 2 0 0 [2,4,5,3,7,6,1]))) (DG 5 0))))))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 4497 1 2 0 0 [3,5,6,4,7,1,2]))) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4497 1 2 0 0 [3,5,6,4,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl149_ok : checkNarSlice certNarTbl 5430 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 4496 1 2 0 0 [2,4,5,3,7,6,1]))) (DG 5 0)) (DG 1 1)))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4496 1 2 0 0 [2,4,5,3,7,6,1])) (DG 5 1)) (DG 5 0)) (DG 1 1)))))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [4,5,1,2,7,6]))))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1561 1 2 0 0 [0,3,4,1,6,5]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4504 1 0 2 0 [3,5,4,6,1,2,7]))))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 396 1 0 0 0 [1,3,2])) (DG 6 0))) (DG 2 0)))) (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (DG 2 0) (DG 2 0)))))) (SB (SW 176 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 1847 1 2 0 0 [0,2,1,3,4,6,5])) (DF 0) (DF 2) (DF 0) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl150_ok : checkNarSlice certNarTbl 5435 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [7,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [7,3])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 2631 0 1 2 0 [0,1,2,3,4,7])) (DG 7 0)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 45 2 0 0 0 [5,6])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 45 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 5 0))) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DR 1)) (DL 1)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl151_ok : checkNarSlice certNarTbl 5440 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DR 6))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 218 0 1 0 0 [1,3])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 230 2 0 0 0 [6,7,0])) (DR 6))) (DG 4 0))) (DR 0)))) (DF 5) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 4 1)) (BP 2 (DN (SW 496 0 1 0 0 [1,2,3])) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (BP 2 (DG 4 1) (DG 4 1))) (DG 3 0))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 71 2 0 0 0 [4,3,6])) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2790 1 0 2 0 [4,5,0,2,3,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3490 0 1 2 0 [0,1,2,3,4,5,6])) (DR 6)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 13 1 0 0 0 [2,0])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl152_ok : checkNarSlice certNarTbl 5442 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 5) (DN (SW 698 2 0 0 0 [5,7,6,3]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 404 2 0 0 0 [5,6,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 106 2 0 0 0 [3,1,3])) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 1) (DN (SW 2446 1 2 0 0 [4,5,7,6,2]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [7,6,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 5) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [3,5,4,2])) (DG 7 0)) (DG 6 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [3,4,1])) (DN (SW 404 1 0 0 0 [3,4,1]))) (DG 6 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl153_ok : checkNarSlice certNarTbl 5445 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 754 1 0 0 0 [3,5,4,2]))) (DL 6))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 404 1 0 0 0 [3,4,1]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [3,5,4,2])) (DG 6 0)) (DL 6))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [3,4,1])) (DN (SW 404 1 0 0 0 [3,4,1]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 754 1 0 0 0 [3,5,4,2]))) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 404 1 0 0 0 [3,4,1]))) (DL 6)) (BS 2 (BP 2 (DR 6) (DN (SW 404 2 0 0 0 [6,7,1]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 5448 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 714 2 1 0 0 [5,7,6,3]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (SB (SW 1027 0 2 0 0 [0,1,2,3,4])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)) (SB (SW 163 1 0 0 0 [3,5,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 4) (DN (SW 714 2 1 0 0 [4,7,6,2]))) (DG 5 1))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 247 2 1 0 0 [3,4,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 1028 0 2 0 0 [0,1,2,3,4])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 3) (DF 1) (DF 2)) (SB (SW 163 1 0 0 0 [2,5,3])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 309 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 230 2 1 0 0 [5,7,3])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 230 2 0 0 0 [5,6,0])) (DG 4 1))) (DR 3)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 230 2 0 0 0 [5,6,0])) (DR 5))) (DR 3))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1024 0 1 0 0 [0,5,1,3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2))
]
private theorem sl155_ok : checkNarSlice certNarTbl 5451 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 310 1 0 0 0 [3,4,0])) (DG 2 1)) (BP 2 (DN (SW 2082 1 2 0 0 [5,4,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 230 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DN (SW 230 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 211 2 1 0 0 [6,7])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 310 0 2 0 0 [0,2,6])) (DG 2 1))))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 140 0 0 0 0 [3,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 211 0 1 0 0 [0,1]))) (DG 4 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)))) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 954 1 0 0 0 [6,6,4,3,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 1021 0 2 0 0 [0,2,4,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl156_ok : checkNarSlice certNarTbl 5454 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5437 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,6])) (DG 7 0)) (BP 2 (DN (SW 3491 1 2 0 0 [2,4,5,3,7,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 99 1 0 0 0 [6,2,5])) (DF 5) (DF 5) (SB (SW 12 1 0 0 0 [2,6])) (DF 5) (DF 7) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 2020 1 2 0 0 [5,4,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 1019 1 2 0 0 [0,2,4,1,6])) (DF 1) (DF 1) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 1))
]
private theorem sl157_ok : checkNarSlice certNarTbl 5457 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 317 1 0 0 0 [2,3,0])) (DR 6)) (BP 2 (DN (SW 317 1 0 0 0 [2,3,0])) (DR 6))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 7) (DF 5)) (SB (SW 148 1 0 0 0 [0,1,3])) (DF 1) (DF 1) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 317 1 0 0 0 [2,3,0])) (DG 6 0))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (SB (SW 148 1 0 0 0 [0,1,3])) (DF 1) (DF 1) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5453 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl158_ok : checkNarSlice certNarTbl 5460 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4093 1 0 2 0 [3,4,5,1,2,7,6]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 1788 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1743 1 0 0 0 [7,7,5,4,6,1,2]))) (SB (SW 1319 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 341 0 2 0 0 [3,2,6])) (DF 1) (SB (SW 1465 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (SB (SW 448 0 2 0 0 [3,2,6]))) (SB (SW 1788 2 1 0 0 [1,1,5,6,0,4,3])) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (SB (SW 1743 1 2 0 0 [0,0,3,4,1,6,5]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 396 2 0 0 0 [5,7,6])) (DG 6 0))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 469 2 0 0 0 [7,6,1])) (DG 6 0)))))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 203 1 0 0 0 [1,1,0,2])) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2607 1 2 0 0 [6,5,7,2,3]))))))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 773 1 2 0 0 [0,3,4,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl159_ok : checkNarSlice certNarTbl 5463 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4422 1 2 0 0 [4,6,5,7,2,3,1])) (DG 3 1)))))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 721 0 2 0 0 [4,5,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 740 2 1 0 0 [1,0,4,3])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 2596 2 1 0 0 [7,6,4,3,2])) (DG 3 1)))))) (BP 0 (DG 1 0) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 4)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 3) (SB (SW 1789 0 1 0 0 [0,3,1,2,6,6,4])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 1492 2 1 0 0 [1,3,4,5,0,2])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2590 1 2 0 0 [6,5,7,2,3])) (DG 3 1))) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (SB (SW 1422 0 1 0 0 [0,1,2,4,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1420 0 2 0 0 [0,2,1,3,5,6])) (DF 2) (DF 2) (SB (SW 721 0 2 0 0 [4,5,5,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 1091 1 2 0 0 [0,3,4,1,5])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 4 0 0 0 0 [7,1])) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 5466 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 38 0 0 0 0 [7,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,3,5])) (DR 5)) (BP 2 (DN (SW 322 0 2 0 0 [0,3,5])) (DR 5))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,3,5])) (DR 5)) (BP 2 (DN (SW 322 0 2 0 0 [0,3,5])) (DR 5))) (DR 4))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,3,5])) (DR 5)) (BP 2 (DN (SW 322 0 2 0 0 [0,3,5])) (DR 5))) (DG 4 0))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4891 1 2 0 0 [4,5,7,6,0,2,3,1])) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 55 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 5470 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3935 0 2 1 0 [0,1,3,6,7,4,5])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 55 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4825 1 2 0 0 [3,4,5,6,7,0,2,1])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4832 1 2 0 0 [3,4,5,6,7,0,2,1])) (DG 7 0))) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4847 1 2 0 0 [3,4,5,6,7,0,2,1])) (DG 5 1))) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 5222 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 3934 0 1 2 0 [0,1,2,3,4,5,7])) (DG 5 1))) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 5474 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 746 2 0 0 0 [5,7,6,1])) (DG 6 0))) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2902 0 2 1 0 [0,1,3,7,4,5])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2902 0 2 1 0 [0,1,3,7,4,5])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 55 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2900 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2900 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 55 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 5480 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2900 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (SB (SW 55 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 55 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [6,7,2,1,5,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (SB (SW 797 0 1 0 0 [0,6,2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 71 0 0 0 0 [6,0,2])) (DG 1 1)) (DL 7)) (DR 0)) (DL 6))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1987 2 0 1 0 [5,6,1])) (DG 7 0)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 7) (DF 2) (DF 2) (DF 7) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2))
]
private theorem sl164_ok : checkNarSlice certNarTbl 5485 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1993 2 0 1 0 [5,6,1])) (DG 7 0)) (BP 2 (DN (SW 1989 2 0 1 0 [5,6,1])) (DG 7 0))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (BP 2 (DG 4 1) (DG 7 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DG 7 0))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DG 7 0))) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 7) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 7) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1988 2 0 1 0 [5,6,1])) (DG 7 0)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (SB (SW 582 2 0 0 0 [4,5,3,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 7) (DF 2) (DF 2) (DF 4) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1986 2 1 0 0 [6,3,2])) (DG 7 0)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 9 2 0 0 0 [4,7])) (DF 1) (DF 1) (SB (SW 582 2 0 0 0 [4,5,3,0])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 7) (DF 2) (DF 2) (DF 4) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2))
]
private theorem sl165_ok : checkNarSlice certNarTbl 5488 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 328 2 0 0 0 [5,6,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 878 2 0 0 0 [4,5,6,3,0]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 383 1 0 0 0 [2,4,3])) (DG 7 0)) (BP 2 (DN (SW 383 1 0 0 0 [2,4,3])) (DG 7 0))) (DG 3 0))) (BS 1 (DL 2) (BP 1 (BS 2 (DG 7 1) (DG 7 1)) (DG 3 0)))) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 383 1 2 0 0 [2,4,5])) (DG 7 0)) (BP 2 (DN (SW 307 0 2 0 0 [0,6,7])) (DG 7 0))) (DG 3 0))) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 168 1 0 0 0 [2,4,5])) (DG 3 0))) (DR 6)) (DL 6)))) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 168 1 0 0 0 [0,2,1])) (DG 5 0)) (BP 2 (DG 5 0) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3))) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))
]
private theorem sl166_ok : checkNarSlice certNarTbl 5491 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 2 0 0 0 [4,7,5])) (DG 5 0)) (DL 4)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 383 2 0 0 0 [4,7,5])) (DG 5 0)) (DL 4)) (DG 3 0))) (BS 1 (DG 3 1) (DG 3 1))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 2 1 0 0 [4,7,6])) (DG 5 0)) (DL 4)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 307 0 1 0 0 [0,2,3])) (DG 5 0)) (DL 4)) (DG 3 0))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 168 2 0 0 0 [3,6,5])) (DG 4 0)) (DL 3)) (DR 2)) (DL 2)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 168 2 0 0 0 [2,5,3])) (DG 3 0)) (DL 2)) (DG 1 0)) (BP 1 (DG 1 0) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,1,5])) (DG 2 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,1,5])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 751 1 0 0 0 [3,5,4,1])) (DG 2 1)) (BP 2 (DN (SW 751 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 99 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [2,0,4])) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl167_ok : checkNarSlice certNarTbl 5493 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4693 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,3])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4708 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 4725 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (DL 6))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4722 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,6])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4724 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 5495 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4725 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 5499 sl169 = true := rfl

theorem nar_part10_ok : ∀ i, 5000 ≤ i → i < 5500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 5259
  · 
    by_cases h1 : i < 5100
    · 
      by_cases h2 : i < 5054
      · 
        by_cases h3 : i < 5028
        · 
          by_cases h4 : i < 5016
          · 
            by_cases h5 : i < 5008
            · 
              by_cases h6 : i < 5005
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 5005; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 5008; omega)
            · 
              by_cases h7 : i < 5009
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 5009; omega)
              · 
                by_cases h8 : i < 5012
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 5012; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 5016; omega)
          · 
            by_cases h9 : i < 5024
            · 
              by_cases h10 : i < 5020
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 5020; omega)
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 5024; omega)
            · 
              by_cases h11 : i < 5025
              · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 5025; omega)
              · 
                by_cases h12 : i < 5026
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 5026; omega)
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 5028; omega)
        · 
          by_cases h13 : i < 5041
          · 
            by_cases h14 : i < 5032
            · 
              by_cases h15 : i < 5029
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 5029; omega)
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 5032; omega)
            · 
              by_cases h16 : i < 5035
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 5035; omega)
              · 
                by_cases h17 : i < 5038
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 5038; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 5041; omega)
          · 
            by_cases h18 : i < 5051
            · 
              by_cases h19 : i < 5045
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 5045; omega)
              · 
                by_cases h20 : i < 5049
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 5049; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 5051; omega)
            · 
              by_cases h21 : i < 5052
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 5052; omega)
              · 
                by_cases h22 : i < 5053
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 5053; omega)
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 5054; omega)
      · 
        by_cases h23 : i < 5077
        · 
          by_cases h24 : i < 5065
          · 
            by_cases h25 : i < 5057
            · 
              by_cases h26 : i < 5056
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 5056; omega)
              · exact (by omega : 5056 = i) ▸ st_5056_ok
            · 
              by_cases h27 : i < 5059
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 5059; omega)
              · 
                by_cases h28 : i < 5062
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 5062; omega)
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 5065; omega)
          · 
            by_cases h29 : i < 5072
            · 
              by_cases h30 : i < 5068
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 5068; omega)
              · 
                by_cases h31 : i < 5070
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 5070; omega)
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 5072; omega)
            · 
              by_cases h32 : i < 5074
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 5074; omega)
              · 
                by_cases h33 : i < 5076
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 5076; omega)
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 5077; omega)
        · 
          by_cases h34 : i < 5086
          · 
            by_cases h35 : i < 5080
            · 
              by_cases h36 : i < 5078
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 5078; omega)
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 5080; omega)
            · 
              by_cases h37 : i < 5082
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 5082; omega)
              · 
                by_cases h38 : i < 5084
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 5084; omega)
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 5086; omega)
          · 
            by_cases h39 : i < 5093
            · 
              by_cases h40 : i < 5088
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 5088; omega)
              · 
                by_cases h41 : i < 5090
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 5090; omega)
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 5093; omega)
            · 
              by_cases h42 : i < 5095
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 5095; omega)
              · 
                by_cases h43 : i < 5098
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 5098; omega)
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 5100; omega)
    · 
      by_cases h44 : i < 5180
      · 
        by_cases h45 : i < 5134
        · 
          by_cases h46 : i < 5114
          · 
            by_cases h47 : i < 5105
            · 
              by_cases h48 : i < 5102
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 5102; omega)
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 5105; omega)
            · 
              by_cases h49 : i < 5108
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 5108; omega)
              · 
                by_cases h50 : i < 5112
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 5112; omega)
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 5114; omega)
          · 
            by_cases h51 : i < 5121
            · 
              by_cases h52 : i < 5117
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 5117; omega)
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 5121; omega)
            · 
              by_cases h53 : i < 5126
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 5126; omega)
              · 
                by_cases h54 : i < 5130
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 5130; omega)
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 5134; omega)
        · 
          by_cases h55 : i < 5157
          · 
            by_cases h56 : i < 5143
            · 
              by_cases h57 : i < 5138
              · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 5138; omega)
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 5143; omega)
            · 
              by_cases h58 : i < 5147
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 5147; omega)
              · 
                by_cases h59 : i < 5152
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 5152; omega)
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 5157; omega)
          · 
            by_cases h60 : i < 5169
            · 
              by_cases h61 : i < 5161
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 5161; omega)
              · 
                by_cases h62 : i < 5164
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 5164; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 5169; omega)
            · 
              by_cases h63 : i < 5173
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 5173; omega)
              · 
                by_cases h64 : i < 5176
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 5176; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 5180; omega)
      · 
        by_cases h65 : i < 5223
        · 
          by_cases h66 : i < 5198
          · 
            by_cases h67 : i < 5186
            · 
              by_cases h68 : i < 5183
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 5183; omega)
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 5186; omega)
            · 
              by_cases h69 : i < 5190
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 5190; omega)
              · 
                by_cases h70 : i < 5194
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 5194; omega)
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 5198; omega)
          · 
            by_cases h71 : i < 5212
            · 
              by_cases h72 : i < 5202
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 5202; omega)
              · 
                by_cases h73 : i < 5207
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 5207; omega)
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 5212; omega)
            · 
              by_cases h74 : i < 5215
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 5215; omega)
              · 
                by_cases h75 : i < 5218
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 5218; omega)
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 5223; omega)
        · 
          by_cases h76 : i < 5240
          · 
            by_cases h77 : i < 5231
            · 
              by_cases h78 : i < 5227
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 5227; omega)
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 5231; omega)
            · 
              by_cases h79 : i < 5234
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 5234; omega)
              · 
                by_cases h80 : i < 5237
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 5237; omega)
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 5240; omega)
          · 
            by_cases h81 : i < 5248
            · 
              by_cases h82 : i < 5243
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 5243; omega)
              · 
                by_cases h83 : i < 5245
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 5245; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 5248; omega)
            · 
              by_cases h84 : i < 5252
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 5252; omega)
              · 
                by_cases h85 : i < 5256
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 5256; omega)
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 5259; omega)
  · 
    by_cases h86 : i < 5363
    · 
      by_cases h87 : i < 5299
      · 
        by_cases h88 : i < 5281
        · 
          by_cases h89 : i < 5274
          · 
            by_cases h90 : i < 5264
            · 
              by_cases h91 : i < 5262
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 5262; omega)
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 5264; omega)
            · 
              by_cases h92 : i < 5266
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 5266; omega)
              · 
                by_cases h93 : i < 5269
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 5269; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 5274; omega)
          · 
            by_cases h94 : i < 5278
            · 
              by_cases h95 : i < 5276
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 5276; omega)
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 5278; omega)
            · 
              by_cases h96 : i < 5279
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 5279; omega)
              · 
                by_cases h97 : i < 5280
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 5280; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 5281; omega)
        · 
          by_cases h98 : i < 5291
          · 
            by_cases h99 : i < 5284
            · 
              by_cases h100 : i < 5282
              · exact (by omega : 5281 = i) ▸ st_5281_ok
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 5284; omega)
            · 
              by_cases h101 : i < 5286
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 5286; omega)
              · 
                by_cases h102 : i < 5289
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 5289; omega)
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 5291; omega)
          · 
            by_cases h103 : i < 5295
            · 
              by_cases h104 : i < 5292
              · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 5292; omega)
              · 
                by_cases h105 : i < 5293
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 5293; omega)
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 5295; omega)
            · 
              by_cases h106 : i < 5296
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 5296; omega)
              · 
                by_cases h107 : i < 5297
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 5297; omega)
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 5299; omega)
      · 
        by_cases h108 : i < 5324
        · 
          by_cases h109 : i < 5306
          · 
            by_cases h110 : i < 5301
            · 
              by_cases h111 : i < 5300
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 5300; omega)
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 5301; omega)
            · 
              by_cases h112 : i < 5303
              · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 5303; omega)
              · 
                by_cases h113 : i < 5304
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 5304; omega)
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 5306; omega)
          · 
            by_cases h114 : i < 5313
            · 
              by_cases h115 : i < 5309
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 5309; omega)
              · 
                by_cases h116 : i < 5311
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 5311; omega)
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 5313; omega)
            · 
              by_cases h117 : i < 5316
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 5316; omega)
              · 
                by_cases h118 : i < 5319
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 5319; omega)
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 5324; omega)
        · 
          by_cases h119 : i < 5343
          · 
            by_cases h120 : i < 5332
            · 
              by_cases h121 : i < 5329
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 5329; omega)
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 5332; omega)
            · 
              by_cases h122 : i < 5336
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 5336; omega)
              · 
                by_cases h123 : i < 5339
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 5339; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 5343; omega)
          · 
            by_cases h124 : i < 5352
            · 
              by_cases h125 : i < 5347
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 5347; omega)
              · 
                by_cases h126 : i < 5349
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 5349; omega)
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 5352; omega)
            · 
              by_cases h127 : i < 5355
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 5355; omega)
              · 
                by_cases h128 : i < 5358
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 5358; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 5363; omega)
    · 
      by_cases h129 : i < 5426
      · 
        by_cases h130 : i < 5395
        · 
          by_cases h131 : i < 5382
          · 
            by_cases h132 : i < 5371
            · 
              by_cases h133 : i < 5367
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 5367; omega)
              · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 5371; omega)
            · 
              by_cases h134 : i < 5375
              · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 5375; omega)
              · 
                by_cases h135 : i < 5378
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 5378; omega)
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 5382; omega)
          · 
            by_cases h136 : i < 5389
            · 
              by_cases h137 : i < 5386
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 5386; omega)
              · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 5389; omega)
            · 
              by_cases h138 : i < 5391
              · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 5391; omega)
              · 
                by_cases h139 : i < 5393
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 5393; omega)
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 5395; omega)
        · 
          by_cases h140 : i < 5407
          · 
            by_cases h141 : i < 5400
            · 
              by_cases h142 : i < 5397
              · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 5397; omega)
              · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 5400; omega)
            · 
              by_cases h143 : i < 5402
              · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 5402; omega)
              · 
                by_cases h144 : i < 5405
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 5405; omega)
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 5407; omega)
          · 
            by_cases h145 : i < 5417
            · 
              by_cases h146 : i < 5410
              · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 5410; omega)
              · 
                by_cases h147 : i < 5413
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 5413; omega)
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 5417; omega)
            · 
              by_cases h148 : i < 5419
              · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 5419; omega)
              · 
                by_cases h149 : i < 5422
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 5422; omega)
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 5426; omega)
      · 
        by_cases h150 : i < 5463
        · 
          by_cases h151 : i < 5445
          · 
            by_cases h152 : i < 5435
            · 
              by_cases h153 : i < 5430
              · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 5430; omega)
              · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 5435; omega)
            · 
              by_cases h154 : i < 5440
              · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 5440; omega)
              · 
                by_cases h155 : i < 5442
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 5442; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 5445; omega)
          · 
            by_cases h156 : i < 5454
            · 
              by_cases h157 : i < 5448
              · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 5448; omega)
              · 
                by_cases h158 : i < 5451
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 5451; omega)
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 5454; omega)
            · 
              by_cases h159 : i < 5457
              · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 5457; omega)
              · 
                by_cases h160 : i < 5460
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 5460; omega)
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 5463; omega)
        · 
          by_cases h161 : i < 5485
          · 
            by_cases h162 : i < 5470
            · 
              by_cases h163 : i < 5466
              · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 5466; omega)
              · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 5470; omega)
            · 
              by_cases h164 : i < 5474
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 5474; omega)
              · 
                by_cases h165 : i < 5480
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 5480; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 5485; omega)
          · 
            by_cases h166 : i < 5493
            · 
              by_cases h167 : i < 5488
              · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 5488; omega)
              · 
                by_cases h168 : i < 5491
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 5491; omega)
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 5493; omega)
            · 
              by_cases h169 : i < 5495
              · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 5495; omega)
              · 
                by_cases h170 : i < 5499
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 5499; omega)
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 5500; omega)

end NarP10

end XYXAvoid
