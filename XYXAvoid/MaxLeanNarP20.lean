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
# Shared Narayana Library Verification Part 20 (states 10000..10499)
-/

@[expose] public section

namespace XYXAvoid

section NarP20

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9808 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 9) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [4,8,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9809 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1658 0 1 0 0 [0,1,3,2,7,5,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9810 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 621 0 1 0 0 [0,1,2,4]))) (DL 6))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 82 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9811 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [3,7,5])) (DG 5 0)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl0_ok : checkNarSlice certNarTbl 10000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9812 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9813 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 455 0 1 0 0 [1,2,4]))) (DL 6))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (SB (SW 82 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9814 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1632 0 1 0 0 [0,6,1,2,7,4,5])) (DG 5 0)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9815 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl1_ok : checkNarSlice certNarTbl 10004 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9816 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,7,6]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 159 2 0 0 0 [6,5,7]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9817 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1659 0 2 0 0 [0,1,2,3,4,7,6]))) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,8,6]))) (DG 2 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9818 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 185 0 0 0 0 [0,3,1,2]))) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl2_ok : checkNarSlice certNarTbl 10008 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9819 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [3,7,5]))) (DG 2 0)) (DR 6)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9820 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 2 0 0 0 [5,4,7])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9821 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 185 0 0 0 0 [0,3,1,2]))) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl3_ok : checkNarSlice certNarTbl 10011 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9822 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1633 0 1 0 0 [0,6,1,2,7,4,5]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9823 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 2 0 0 0 [5,4,7])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9676 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9692 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 2 1)) (DL 7)) (DG 1 1)) (DL 3))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 2) (DF 7) (DF 2) (DF 7) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl4_ok : checkNarSlice certNarTbl 10014 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9677 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DN (SW 9680 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6443 1 0 2 0 [3,5,4,0,1,2,7,8,9])) (DN (SW 9696 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])))) (DG 1 1)) (DL 3))) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (DF 6) (DF 7) (DF 9) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (SB (SW 49 2 0 0 0 [4,7])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9683 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])) (DN (SW 9684 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6443 1 0 2 0 [3,5,4,0,1,2,6,7,9])) (DN (SW 9698 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])))) (DG 1 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 80 0 0 0 0 [3,0,1])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 9) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9680 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9696 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1176 1 0 0 0 [3,6,0,7,1,2])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,7,2])) (DG 1 1)) (DL 3))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl5_ok : checkNarSlice certNarTbl 10017 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9684 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9698 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 183 1 0 0 0 [3,7,7,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,2])) (DG 1 1)) (DL 3))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 8) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 9 0)) (BP 2 (DG 2 1) (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))))))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 9)) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1531 1 2 0 0 [0,4,3,5,1,8]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9829 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 336 1 0 0 0 [3,5,4]))) (DG 6 0))) (DL 3))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 7)) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,4]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3))
]
private theorem sl6_ok : checkNarSlice certNarTbl 10020 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 1036 2 1 0 0 [7,9,3,6,5])) (DN (SW 3555 0 1 2 0 [0,1,2,3,5,6,8]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 336 1 0 0 0 [3,5,4])) (DN (SW 336 1 0 0 0 [3,5,4]))))) (DL 3))) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (DF 6) (DF 6) (DF 9) (DF 2)) (DF 0) (DF 0) (SB (SW 71 2 0 0 0 [6,1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,8]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9830 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 465 1 2 0 0 [5,6,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (SB (SW 80 0 0 0 0 [7,0,2])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9831 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 922 2 1 0 0 [6,9,8,3,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 91 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl7_ok : checkNarSlice certNarTbl 10023 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9832 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1886 0 1 0 0 [0,7,2,1,3,4,5,6]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9833 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1635 0 1 0 0 [0,6,2,1,3,7,5]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl8_ok : checkNarSlice certNarTbl 10026 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9834 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9835 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9836 0 2 1 0 [0,2,1,7,8,9,3,4,6,5])) (DN (SW 1092 1 2 0 0 [3,5,6,7,9])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9720 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6503 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3189 1 0 2 0 [3,5,4,6,7,9])) (DN (SW 1092 1 2 0 0 [3,5,6,7,9]))))))) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (DF 7) (DF 6) (DF 9) (DF 2)) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,4]))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 5) (DF 1))
]
private theorem sl9_ok : checkNarSlice certNarTbl 10028 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9835 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 1092 1 2 0 0 [3,5,6,7,9])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6503 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1092 1 2 0 0 [3,5,6,7,9])) (DG 2 1)))))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1640 0 1 0 0 [0,7,2,1,3,5,6])) (DN (SW 51 1 0 0 0 [3,6])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 84 0 0 0 0 [0,7,2])) (DN (SW 51 1 0 0 0 [3,6]))))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 5) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9836 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 2 (DL 6) (BP 2 (DN (SW 1092 2 1 0 0 [6,9,8,3,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3189 2 0 1 0 [6,9,7,8,3,5])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1092 2 1 0 0 [6,9,8,3,5])) (DG 2 1)))))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 172 1 0 0 0 [3,7,5])) (DN (SW 170 1 0 0 0 [3,7,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 172 1 0 0 0 [3,7,5])) (DN (SW 170 1 0 0 0 [3,7,5]))))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl10_ok : checkNarSlice certNarTbl 10029 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 921 1 2 0 0 [3,5,6,7,9]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 105 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 1 0 0 0 [2,0,3]))) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9837 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 2 0)) (BS 2 (DG 6 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 2 (DG 6 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1887 0 1 0 0 [0,7,2,1,3,4,5,6])) (DG 6 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 10031 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9839 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 2 (DG 8 1) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1636 0 1 0 0 [0,6,2,1,3,7,5])) (DR 7)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9840 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1638 0 1 0 0 [0,7,2,1,3,4,6]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1637 0 2 0 0 [0,3,1,2,5,4,7]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5263 1 0 2 0 [3,5,4,1,2,8,7,9]))))) (BP 1 (DG 1 1) (DG 5 0)))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1153 2 1 0 0 [1,1,8,6,7,0]))))) (BP 1 (DR 0) (DG 4 0)))))) (SB (SW 42 2 0 0 0 [4,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (SB (SW 6 0 0 0 0 [0,3]))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2))
]
private theorem sl12_ok : checkNarSlice certNarTbl 10035 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9648 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1805 2 1 0 0 [4,7,5,6,0,2,1])) (DG 3 1)) (DL 4)) (DR 0)) (BP 1 (DG 1 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 450 1 0 0 0 [5,4,1])) (DN (SW 450 1 0 0 0 [5,4,1])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DN (SW 227 0 1 0 0 [0,1,2]))))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 9) (DF 3)) (SB (SW 1173 0 2 0 0 [4,1,3,5,7,8])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 450 1 0 0 0 [4,3,1])) (DN (SW 450 1 0 0 0 [4,3,1])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 460 2 0 0 0 [9,7,1])) (DN (SW 227 0 1 0 0 [0,1,2]))))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 9) (DF 5)) (SB (SW 1612 0 2 0 0 [3,0,1,4,5,7,8])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl13_ok : checkNarSlice certNarTbl 10038 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 521 0 2 0 0 [0,1,3,9])) (DN (SW 229 0 2 0 0 [0,1,3])))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 9) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1301 0 2 0 0 [0,4,1,6,5,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 521 0 2 0 0 [0,1,3,9])) (DN (SW 229 0 2 0 0 [0,1,3])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 229 0 1 0 0 [0,1,2])) (DN (SW 229 0 1 0 0 [0,1,2])))))) (DR 0)) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 9) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1301 0 2 0 0 [0,4,1,6,5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 228 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 228 0 2 0 0 [0,1,3])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (SB (SW 1301 0 1 0 0 [0,7,1,4,8,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 10041 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 460 2 0 0 0 [9,7,1])) (DN (SW 525 0 2 0 0 [0,1,6,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 460 2 0 0 0 [9,7,1])) (DN (SW 229 0 1 0 0 [0,1,2])))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 1301 0 2 0 0 [0,3,1,5,4,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 460 2 0 0 0 [9,7,1])) (DN (SW 228 0 1 0 0 [0,1,2])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (SB (SW 1301 0 2 0 0 [0,3,1,5,4,7])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,9])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 233 0 2 0 0 [0,2,8])) (DR 7)) (BP 2 (DN (SW 809 1 2 0 0 [3,5,6,7,9])) (DR 7))) (DR 3))) (DR 0)) (DL 0))) (DF 2) (SB (SW 99 0 0 0 0 [7,0,2])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,7])) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1))
]
private theorem sl15_ok : checkNarSlice certNarTbl 10044 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9655 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1054 1 2 0 0 [0,3,5,1,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 9656 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6351 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 9) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1441 1 2 0 0 [2,3,5,6,8,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1749 1 2 0 0 [0,2,3,5,1,8,6])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 9) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 183 1 0 0 0 [3,7,7,5])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 10047 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 9659 0 2 1 0 [0,2,1,7,8,9,3,4,6,5])) (DN (SW 6360 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 6359 0 2 1 0 [0,2,1,7,9,3,4,6,5])) (DN (SW 1092 1 2 0 0 [3,5,6,7,9])))))) (DR 0)) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 9) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1844 1 2 0 0 [2,0,4,3,5,8,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7))) (DR 4)))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (SB (SW 1708 0 1 0 0 [0,1,3,2,4,7,6])) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 4)) (DF 0) (DF 0) (SB (SW 38 2 0 0 0 [1,7])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1792 2 1 0 0 [5,1,7,6,2,0,3])))
]
private theorem sl17_ok : checkNarSlice certNarTbl 10051 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1709 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4)) (DF 6) (DF 9) (DF 6) (DF 3) (DF 9) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 6)) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,3])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1545 2 1 0 0 [1,7,5,6,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1710 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 6) (DF 3) (DF 9) (DF 3) (DF 6)) (DF 0) (DF 0) (SB (SW 24 2 0 0 0 [1,7])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1791 1 2 0 0 [2,0,3,4,1,7,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 3) (DF 3) (SB (SW 1708 0 1 0 0 [0,1,3,2,4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1796 1 2 0 0 [2,0,3,4,5,1,7])))
]
private theorem sl18_ok : checkNarSlice certNarTbl 10053 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DR 7)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1712 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4)) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1794 1 2 0 0 [2,0,3,4,1,7,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (SB (SW 1709 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1546 1 2 0 0 [0,3,2,4,1,7])))
]
private theorem sl19_ok : checkNarSlice certNarTbl 10056 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1]))) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1708 0 1 0 0 [0,1,3,2,4,7,6]))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1312 2 1 0 0 [5,1,7,2,0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1713 0 2 0 0 [0,1,2,3,4,7,6])) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1793 1 2 0 0 [2,0,3,4,1,7,5])))
]
private theorem sl20_ok : checkNarSlice certNarTbl 10059 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1709 0 1 0 0 [0,1,3,2,7,5,6]))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1123 1 2 0 0 [0,3,2,4,1]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (BP 2 (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6))) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 3)) (DF 0) (DF 0) (SB (SW 154 2 0 0 0 [4,7,5])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1795 1 2 0 0 [1,0,2,3,4,7,5]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1312 0 1 0 0 [0,6,1,3,7,5])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9])) (DG 5 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0)) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1797 1 2 0 0 [1,0,2,3,4,6,5]))) (DF 5) (DF 5) (SB (SW 1312 0 1 0 0 [0,6,1,3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl21_ok : checkNarSlice certNarTbl 10062 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6))) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1799 2 1 0 0 [4,7,5,6,0,2,1]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1123 1 0 0 0 [7,4,5,3,6])) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0)) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1442 2 1 0 0 [4,5,6,0,2,1]))) (DF 5) (DF 5) (SB (SW 1123 1 0 0 0 [7,4,5,3,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (SB (SW 1710 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1532 1 2 0 0 [0,3,2,4,1,7])))
]
private theorem sl22_ok : checkNarSlice certNarTbl 10065 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1710 0 1 0 0 [0,1,3,2,7,5,6]))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1110 1 2 0 0 [0,3,2,4,1]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)))))) (DL 0))) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1798 2 1 0 0 [4,7,5,6,0,2,1]))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 1110 1 0 0 0 [7,4,5,3,6])) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0))))) (DL 0))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1443 2 1 0 0 [4,5,6,0,2,1]))) (DF 5) (DF 5) (SB (SW 1110 1 0 0 0 [7,4,5,3,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4))
]
private theorem sl23_ok : checkNarSlice certNarTbl 10068 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 7 1)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DR 3)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 8 0) (DR 4)) (DG 6 1)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (DR 6) (BS 1 (DG 2 0) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 7) (DF 2))) (DF 5)) (DF 0) (DF 0) (SB (SW 154 2 0 0 0 [4,7,5])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1800 2 1 0 0 [4,7,5,6,1,0,3]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 6 1) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1786 2 1 0 0 [4,7,5,6,1,0,3]))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1035 0 1 0 0 [0,6,1,3,7]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DR 3)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1458 1 2 0 0 [1,0,3,4,7,5]))) (DF 5) (DF 5) (SB (SW 1035 0 1 0 0 [0,6,1,3,7])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl24_ok : checkNarSlice certNarTbl 10071 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 7 1))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (DG 7 1)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 5 1)) (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))))) (DL 0)))) (DF 5)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 154 2 0 0 0 [4,7,5])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1417 1 2 0 0 [1,0,3,4,7,5]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1191 1 2 0 0 [1,0,3,4,7,5]))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1398 1 0 0 0 [7,3,4,0,6,1]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1418 1 2 0 0 [1,0,3,4,7,5]))) (DF 5) (DF 5) (SB (SW 1398 1 0 0 0 [7,3,4,0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl25_ok : checkNarSlice certNarTbl 10074 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1712 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1573 2 1 0 0 [1,7,5,6,0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,7,6]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])))
]
private theorem sl26_ok : checkNarSlice certNarTbl 10077 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,8,6]))) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [5,1,6]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1713 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,8,6]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1437 1 2 0 0 [2,0,4,1,7,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1712 0 1 0 0 [0,1,3,2,7,5,6]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2])))
]
private theorem sl27_ok : checkNarSlice certNarTbl 10080 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6))) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6))) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1802 2 1 0 0 [4,7,5,6,0,2,1]))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 778 0 1 0 0 [6,7,4,5])) (DF 5)) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl28_ok : checkNarSlice certNarTbl 10083 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1444 2 1 0 0 [4,5,6,0,2,1]))) (DF 5) (DF 5) (SB (SW 778 0 1 0 0 [6,7,4,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [4,7,6]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [2,0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1713 0 2 0 0 [0,1,2,3,4,7,6]))) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,7,3]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1130 2 1 0 0 [1,7,5,6,0])))
]
private theorem sl29_ok : checkNarSlice certNarTbl 10086 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))) (DF 5) (DF 5) (SB (SW 105 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 6)) (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1801 2 1 0 0 [4,7,5,6,0,2,1]))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 1130 1 0 0 0 [7,4,5,3,6])) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])))
]
private theorem sl30_ok : checkNarSlice certNarTbl 10089 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1445 2 1 0 0 [4,5,6,0,2,1]))) (DF 5) (DF 5) (SB (SW 1130 1 0 0 0 [7,4,5,3,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7))) (DR 3)))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 2) (DF 7) (DF 2) (SB (SW 105 0 0 0 0 [0,7,2])) (DF 6)) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,4])) (DF 0) (SB (SW 4 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [6,1,7]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3))
]
private theorem sl31_ok : checkNarSlice certNarTbl 10092 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DR 6)) (DG 2 0)) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6]))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3]))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 85 0 0 0 0 [7,0,1])) (DF 3)) (DF 9) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 6)) (DF 8) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (SB (SW 1715 0 1 0 0 [0,7,1,2,4,8,5])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 6)) (SB (SW 85 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl32_ok : checkNarSlice certNarTbl 10095 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9824 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5044 0 1 2 0 [0,1,2,5,6,7,8,9])) (DG 5 1)))) (DL 3))) (DL 0))) (DF 8) (DF 3) (DF 5) (DF 3) (SB (SW 160 2 0 0 0 [4,4,8])) (DF 3) (DF 3) (DF 5)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9825 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4764 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 5 1)))))) (DL 0))) (DF 3) (SB (SW 160 2 0 0 0 [4,4,8])) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 151 2 0 0 0 [4,5,7])) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5))
]
private theorem sl33_ok : checkNarSlice certNarTbl 10099 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10255 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10252 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10251 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 7) (SB (SW 111 0 0 0 0 [0,1,3])) (DF 9) (DF 7) (DF 9) (DF 7) (SB (SW 112 0 0 0 0 [0,1,3])) (DF 9)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (SB (SW 1733 0 2 0 0 [0,1,2,3,6,8,7])) (DF 4) (SB (SW 1731 0 2 0 0 [0,1,2,3,5,8,7])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (SB (SW 1165 0 2 0 0 [4,1,3,6,5,8]))) (DF 0) (SB (SW 7 2 0 0 0 [1,7])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 2 0 0 0 [1,7])) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 10101 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10256 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 4) (SB (SW 7 2 0 0 0 [4,7])) (DF 5) (DF 4) (DF 5) (DF 4) (SB (SW 24 2 0 0 0 [4,7])) (DF 5)) (DF 9) (SB (SW 7 0 0 0 0 [7,1])) (DF 9) (DF 9) (DF 9) (DF 9) (SB (SW 24 0 0 0 0 [7,1])) (DF 9)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 1))
]
private theorem sl35_ok : checkNarSlice certNarTbl 10102 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10257 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10253 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 7) (DF 9) (DF 3) (DF 3) (DF 7) (DF 7) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1243 1 0 0 0 [7,4,5,0,3,1])) (DN (SW 1716 1 0 0 0 [7,4,6,0,2,3,1]))) (DG 2 0)) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3)) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (SB (SW 70 2 0 0 0 [6,5,8])) (DF 4) (SB (SW 1726 0 2 0 0 [0,4,1,2,5,8,7])) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (SB (SW 70 2 0 0 0 [6,5,8]))) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 1))
]
private theorem sl36_ok : checkNarSlice certNarTbl 10103 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10258 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10261 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))))))))) (DF 7) (SB (SW 1731 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 7) (DF 7) (SB (SW 1452 0 1 0 0 [7,1,3,2,8,5])) (DF 3)) (DF 4) (SB (SW 111 0 0 0 0 [0,1,2])) (DF 5) (DF 4) (DF 5) (DF 4) (SB (SW 112 0 0 0 0 [0,1,2])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10259 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 4) (SB (SW 42 2 0 0 0 [4,7])) (DF 5) (DF 4) (DF 5) (DF 4) (SB (SW 42 2 0 0 0 [4,7])) (DF 5)) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (SB (SW 1452 0 1 0 0 [7,1,3,2,8,5])) (DF 3)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 1))
]
private theorem sl37_ok : checkNarSlice certNarTbl 10104 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10260 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 7) (DF 9) (DF 3) (DF 3) (DF 7) (DF 7) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1285 1 0 0 0 [7,5,0,2,3,1])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3)) (DF 5) (SB (SW 7 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [4,1])) (DF 5)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 4) (DF 6) (DF 5) (DF 4) (DF 5) (DF 4) (DF 6) (DF 5)) (DF 9) (DF 3) (SB (SW 24 0 0 0 0 [7,1])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 1531 0 1 0 0 [7,1,3,2,8,5]))) (DF 0) (DF 3) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3) (DF 1))
]
private theorem sl38_ok : checkNarSlice certNarTbl 10106 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10262 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9827 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 9 0)))))))) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1914 1 0 0 0 [3,7,5,4,0,6,2,1])) (DN (SW 1683 0 1 0 0 [6,0,1,2,7,3,5]))) (DG 2 0)) (DG 1 0)) (DL 6)))) (DF 5)) (DF 3) (SB (SW 7 0 0 0 0 [3,1])) (SB (SW 70 2 0 0 0 [5,4,8])) (DF 3) (SB (SW 1726 0 2 0 0 [0,3,1,2,4,8,7])) (DF 3) (SB (SW 24 0 0 0 0 [3,1])) (SB (SW 70 2 0 0 0 [5,4,8]))) (DF 0) (SB (SW 59 2 0 0 0 [7,5])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 177 2 0 0 0 [4,7,5])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9826 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0))) (DG 4 0)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 9 0)))))))) (DF 0) (SB (SW 7 1 0 0 0 [0,2])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 24 1 0 0 0 [0,2])) (DF 1)) (DF 6) (DF 9) (DF 5) (DF 5) (DF 6) (DF 6) (SB (SW 1452 1 0 0 0 [7,4,5,3,6,1])) (DF 5)) (DF 4) (SB (SW 7 0 0 0 0 [3,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 24 0 0 0 0 [3,1])) (DF 4))
]
private theorem sl39_ok : checkNarSlice certNarTbl 10108 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10263 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10264 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0))))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 9 0))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 9 0)))))))) (DF 6) (DF 9) (DF 3) (DF 3) (DF 7) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1642 1 0 0 0 [4,7,6,0,2,3,1])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3)) (DF 4) (SB (SW 1726 0 2 0 0 [0,4,1,2,5,8,7])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 207 2 0 0 0 [6,5,8,7])) (DF 2)) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 2 0 0 0 [1,7])) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 9828 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 9 0))) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 176 2 0 0 0 [4,6,7])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 6) (DF 9) (DF 3) (DF 3) (DF 9) (DF 6) (SB (SW 207 1 0 0 0 [4,8,5,6])) (DF 3)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 1))
]
private theorem sl40_ok : checkNarSlice certNarTbl 10110 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10265 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9843 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0))))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 9 0)))))))) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1916 0 1 0 0 [0,6,1,2,3,7,4,5])) (DG 5 0))) (DG 1 0)) (DL 6)))) (DF 5)) (DF 3) (SB (SW 1726 0 2 0 0 [0,3,1,2,4,8,7])) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 207 2 0 0 0 [5,4,8,7])) (DF 2)) (DF 0) (SB (SW 59 2 0 0 0 [7,5])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 177 2 0 0 0 [4,7,5])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (DG 7 1) (DG 5 0)))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))))) (DF 5) (DF 5) (SB (SW 24 0 0 0 0 [6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (DG 1 0)) (BP 0 (DR 6) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))))))))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (DF 0) (DF 7) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 1))
]
private theorem sl41_ok : checkNarSlice certNarTbl 10112 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10266 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 4 0))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 4 0)))))) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 1)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1350 0 1 0 0 [6,1,2,7,4,5])) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 207 2 0 0 0 [5,4,8,7])) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10267 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10254 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0)))))) (DF 6) (DF 9) (DF 2) (DF 2) (DF 7) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 854 1 0 0 0 [3,6,5,7,0])) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1214 1 0 0 0 [3,6,5,7,0,2])) (DG 5 0)))) (DL 7)))) (DF 2)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 1915 0 2 0 0 [0,3,1,2,5,4,6,7])) (DG 7 0))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1194 2 0 0 0 [4,4,7,3,0,1])) (DG 7 0)))) (DL 3))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 5) (DF 4) (DF 4) (DF 2))) (DF 1)) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (SB (SW 70 1 0 0 0 [2,0,4])) (DF 0) (SB (SW 1507 1 2 0 0 [0,4,3,5,8,7])) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (SB (SW 70 1 0 0 0 [2,0,4])))
]
private theorem sl42_ok : checkNarSlice certNarTbl 10114 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 667 0 2 0 0 [0,1,3,9]))) (BP 2 (DR 7) (DG 9 0)))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 667 0 2 0 0 [0,1,3,9]))) (BP 2 (DG 6 1) (DG 9 0)))))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 114 0 0 0 0 [0,3,1])) (DF 7) (DF 7) (DF 7) (DF 7) (DF 9) (DF 7) (SB (SW 40 1 0 0 0 [4,7]))) (SB (SW 114 0 0 0 0 [0,2,1])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 115 0 0 0 0 [0,1,2])) (DF 4) (SB (SW 40 0 0 0 0 [0,4]))) (SB (SW 1904 2 1 0 0 [1,5,7,6,0,2,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 40 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 667 0 1 0 0 [0,1,2,5]))))) (BP 1 (DR 4) (DG 5 0)))) (BP 0 (DR 0) (DG 1 0)))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (SB (SW 118 0 0 0 0 [0,3,1])) (DF 7) (DF 3)) (SB (SW 42 2 0 0 0 [5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 1 2 0 0 0 [5,4]))) (SB (SW 42 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1 2 0 0 0 [5,1])))
]
private theorem sl43_ok : checkNarSlice certNarTbl 10116 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 667 0 1 0 0 [0,1,2,5]))))) (BP 1 (DR 4) (DG 5 0)))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 59 2 0 0 0 [6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 50 2 0 0 0 [4,7]))) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 9) (DF 3)) (SB (SW 59 2 0 0 0 [5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 40 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 667 0 1 0 0 [0,1,2,5]))))) (BP 1 (DG 5 0) (DG 5 0)))) (BP 0 (DR 0) (DG 1 0)))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 9) (DF 7) (DF 3)) (SB (SW 42 2 0 0 0 [6,7])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1 2 0 0 0 [6,5]))) (SB (SW 72 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1 2 0 0 0 [5,1]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 3471 2 0 1 0 [6,9,7,0,1,2,5]))))) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5263 0 1 2 0 [0,1,2,4,5,7,8,9]))))))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 42 2 0 0 0 [5,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 1 2 0 0 0 [5,4]))) (SB (SW 42 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 40 1 0 0 0 [1,0]))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 9) (DF 6) (DF 5))
]
private theorem sl44_ok : checkNarSlice certNarTbl 10118 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10245 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 670 0 1 0 0 [0,3,2,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1001 2 1 0 0 [5,1,6,2,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10248 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 670 0 1 0 0 [0,3,2,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 941 1 2 0 0 [0,2,3,4,1])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl45_ok : checkNarSlice certNarTbl 10121 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10244 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 944 1 0 0 0 [7,4,5,0,3]))) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1717 1 2 0 0 [0,2,4,5,1,6,7])) (DR 1)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 688 0 2 0 0 [0,2,3,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 7477 0 1 2 0 [0,1,2,3,4,6,7,8,9])) (DG 3 1)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 944 1 0 0 0 [7,4,5,0,3]))) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 1325 1 2 0 0 [0,2,4,1,6,7])) (DR 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5267 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 5 1)))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1717 1 0 0 0 [7,3,4,0,6,2,1]))) (DG 2 0)) (DR 0)) (DL 6)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 8) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 10123 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10247 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1473 1 0 0 0 [8,6,5,7,2,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 7) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 959 1 2 0 0 [2,0,4,5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 10246 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 302 0 2 0 0 [0,2,3])))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DR 1) (DN (SW 1376 1 2 0 0 [2,0,3,4,5,7])))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl47_ok : checkNarSlice certNarTbl 10126 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 7481 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 133 1 0 0 0 [4,7,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 133 1 0 0 0 [2,0,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [6,7])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10249 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 6 0) (DG 2 1))) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 729 0 2 0 0 [4,3,5,8])) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 2) (BP 1 (DG 3 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 10128 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7488 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 5 1))))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 1376 0 1 0 0 [0,6,1,2,3,4])))) (DR 0)) (DL 6)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5272 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 179 1 0 0 0 [7,4,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10250 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 133 1 0 0 0 [4,7,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 133 1 0 0 0 [2,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1086 0 2 0 0 [4,1,2,3,5])) (DF 2) (DF 2) (DF 2))
]
private theorem sl49_ok : checkNarSlice certNarTbl 10130 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 2375 0 1 2 0 [0,1,2,5,7])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 304 1 0 0 0 [3,4,1])) (DG 5 1)))) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DG 5 1)))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 149 2 0 0 0 [4,4,8])) (DF 2) (DF 2) (DF 3) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4268 2 0 1 0 [6,9,7,8,1,2,5])) (DG 5 1)) (DL 6)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DL 6)) (DG 2 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 38 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10052 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 922 0 2 0 0 [0,1,3,7,9]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 91 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 10133 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10053 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 465 2 0 0 0 [9,7,1]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 9)) (SB (SW 91 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10054 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 455 2 0 0 0 [9,7,1])) (DG 3 1)) (DG 6 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (SB (SW 237 2 1 0 0 [1,7,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 10286 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 922 0 1 0 0 [0,1,2,4,5]))))) (DL 4))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 91 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 10136 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 10287 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 922 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 91 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10055 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1708 0 1 0 0 [0,1,3,2,4,7,6]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10056 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10057 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 9) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 10139 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10058 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1709 0 1 0 0 [0,1,3,2,7,5,6]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10059 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10060 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10061 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10062 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 10143 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10063 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 465 2 0 0 0 [9,7,1]))) (DG 5 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (SB (SW 163 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10064 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1312 0 1 0 0 [0,6,1,3,7,5]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10065 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 465 1 0 0 0 [4,3,1]))) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (SB (SW 247 1 2 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10066 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1123 1 0 0 0 [7,4,5,3,6]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4))
]
private theorem sl54_ok : checkNarSlice certNarTbl 10148 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10067 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1710 0 1 0 0 [0,1,3,2,7,5,6])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10068 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10069 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 455 1 0 0 0 [4,3,1]))) (DG 5 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 237 1 2 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10070 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1110 1 0 0 0 [7,4,5,3,6])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl55_ok : checkNarSlice certNarTbl 10152 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DN (SW 2565 1 0 2 0 [4,3,5,1,9])) (DG 5 1)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 8) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 6232 2 0 1 0 [9,7,8,3,1,2,6,5])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3750 0 1 2 0 [0,1,2,3,4,6,7]))))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10071 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 465 2 0 0 0 [9,7,1]))) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (SB (SW 203 1 0 0 0 [1,1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10072 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl56_ok : checkNarSlice certNarTbl 10156 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10073 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 1035 0 1 0 0 [0,6,1,3,7])))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10074 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 465 2 0 0 0 [9,7,1]))) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 169 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 10075 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10076 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1398 1 0 0 0 [7,3,4,0,6,1])) (DG 2 1))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 10160 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 921 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1356 0 1 0 0 [0,3,2,7,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 631 0 2 0 0 [0,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 121 0 0 0 0 [0,4,2]))) (SB (SW 197 2 0 0 0 [5,1,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 921 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1913 0 2 0 0 [0,1,2,3,4,5,7,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 121 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 197 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 921 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 121 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 121 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 121 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 10164 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10077 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,7,6]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 159 2 0 0 0 [6,5,7]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10078 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1712 0 2 0 0 [0,1,2,3,4,7,6]))) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,8,6]))) (DG 2 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10079 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 10167 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10080 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 2 0 0 0 [5,4,7])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10081 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1713 0 2 0 0 [0,1,2,3,4,7,6])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10082 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10083 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 105 0 0 0 0 [0,3,2]))) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl60_ok : checkNarSlice certNarTbl 10170 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10084 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [3,7,5]))) (DG 2 0)) (DR 6)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10085 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 105 0 0 0 0 [0,3,2]))) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10086 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 778 0 1 0 0 [6,7,4,5]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 10174 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10086 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 778 0 1 0 0 [6,7,4,5]))) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 1082 2 0 0 0 [5,4,7,6,2])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10087 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10088 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10089 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6))
]
private theorem sl62_ok : checkNarSlice certNarTbl 10177 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10090 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [3,7,5])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10091 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10092 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1130 1 0 0 0 [7,4,5,3,6])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10093 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5470 1 2 0 0 [3,5,6,4,7,9,8,1]))) (DG 6 0))) (DL 3))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 7)) (SB (SW 91 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3))
]
private theorem sl63_ok : checkNarSlice certNarTbl 10181 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10094 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 105 0 0 0 0 [0,7,2]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10095 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 105 0 0 0 0 [0,6,2]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4978 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 9 0)) (DG 6 0)) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 9) (DF 7) (DF 2) (DF 2) (SB (SW 1368 0 1 0 0 [0,7,1,3,6,5])) (DF 7) (DF 7) (DF 2)) (SB (SW 130 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 98 2 0 0 0 [4,5,7])) (DF 3) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5381 1 0 2 0 [3,5,4,0,2,8,7,9])) (DG 9 0))) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 5) (DF 3) (DF 1) (DF 1) (SB (SW 1369 0 2 0 0 [0,3,2,4,6,7])) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 98 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2) (DF 6) (DF 9) (DF 2))
]
private theorem sl64_ok : checkNarSlice certNarTbl 10185 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7055 1 0 2 0 [3,5,4,0,2,6,8,7,9])))) (DG 5 0)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 5) (DF 3) (DF 1) (DF 1) (DF 8) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4849 1 0 2 0 [3,5,4,0,2,6,7,9])) (DG 9 0)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 1369 0 2 0 0 [0,3,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 196 1 0 0 0 [7,3,7,5])) (DF 2) (DF 2) (DF 2) (DF 6) (DF 9) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4850 1 0 2 0 [3,5,4,0,2,6,7,9]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10096 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 105 0 0 0 0 [0,7,2]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 105 0 0 0 0 [0,3,1]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 10189 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 2 0 0 [0,1,3,7,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 2 0 0 [0,1,3,7,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 3) (SB (SW 866 1 0 0 0 [7,4,5,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 2) (DF 2) (DF 4)) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 886 0 2 0 0 [0,1,3,7,9])) (DG 9 0))) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 3) (SB (SW 902 1 0 0 0 [7,5,4,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 2) (DF 2) (DF 5)) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 10193 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 9946 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4849 0 1 2 0 [0,1,2,3,5,6,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (SB (SW 853 2 1 0 0 [4,5,7,0,1])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 66 2 0 0 0 [7,5])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 3) (DF 2) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (DF 3)) (DF 6) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 7) (DF 6) (DF 9) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 9946 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4849 0 1 2 0 [0,1,2,3,5,6,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (SB (SW 1238 1 2 0 0 [0,1,3,4,5,7])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 66 2 0 0 0 [7,5])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 3) (DF 2) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (DF 3)) (DF 7) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 7) (DF 6) (DF 9) (DF 5))
]
private theorem sl67_ok : checkNarSlice certNarTbl 10195 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 9947 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4850 0 1 2 0 [0,1,2,3,5,6,8,9]))))) (DG 2 0))) (DL 0))) (DF 8) (DF 2) (DF 3) (DF 2) (DF 8) (DF 2) (DF 2) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4892 0 1 2 0 [0,2,4,5,6,7,8,9])) (DG 9 0)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (SB (SW 1283 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 44 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 9) (DF 6) (DF 6) (DF 7) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [6,9,7,0,1])) (DN (SW 2556 1 0 2 0 [4,3,5,1,9]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 885 2 0 0 0 [6,9,7,0,1])) (DN (SW 3685 0 1 2 0 [0,2,4,5,6,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 1572 1 2 0 0 [0,1,2,3,5,7])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl68_ok : checkNarSlice certNarTbl 10197 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4841 0 1 2 0 [0,1,2,3,4,5,6,9]))))) (DG 2 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4991 2 1 0 0 [6,9,8,7,5,4,3,1])) (DG 9 0)) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 1371 2 1 0 0 [4,5,7,0,1,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 9) (DF 5) (DF 6) (DF 5) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 6)) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 9978 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4859 0 1 2 0 [0,1,2,3,5,6,8,9])) (DG 9 0)))))) (DL 0))) (SB (SW 1102 1 2 0 0 [0,2,3,5,7])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 66 2 0 0 0 [7,5])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1083 0 2 0 0 [3,4,6,7,8])) (DF 2)) (DF 5) (SB (SW 196 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 9) (DF 5))
]
private theorem sl69_ok : checkNarSlice certNarTbl 10200 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 9979 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4860 0 1 2 0 [0,1,2,3,5,6,8,9]))))))) (DL 0))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 731 0 2 0 0 [3,4,6,8])) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4852 0 1 2 0 [0,1,2,4,5,6,7,9])) (DG 9 0)) (DG 5 0)) (DG 4 0)))) (DL 0))) (SB (SW 176 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 9) (DF 6) (DF 6) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 6) (DF 6)) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 3630 0 1 2 0 [0,1,2,4,5,6,9])) (DG 9 0))) (DG 4 0)))) (DL 0))) (SB (SW 176 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 9) (DF 5)) (DF 2) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))
]
private theorem sl70_ok : checkNarSlice certNarTbl 10203 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3670 0 1 2 0 [0,1,3,5,6,8,9]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (SB (SW 131 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 131 2 0 0 0 [6,1,7])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4887 0 1 2 0 [0,1,2,3,5,6,7,9])))) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 3) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6814 0 1 2 0 [0,1,2,3,4,5,6,8,9])))) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 5) (DF 1) (DF 3) (DF 1) (DF 8) (DF 1) (DF 1) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1118 1 2 0 0 [3,5,6,7,9])) (DG 9 0))) (DG 5 0)))) (DL 0))) (DF 2) (SB (SW 131 0 0 0 0 [0,7,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9) (DF 2)) (SB (SW 176 1 0 0 0 [0,3,4])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 10206 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 2 0 0 [1,3,7,9])) (DG 9 0)) (BP 2 (DN (SW 10118 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 4) (DF 4) (DF 4)) (DF 9) (SB (SW 127 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (SB (SW 26 0 0 0 0 [0,7])) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5380 1 0 2 0 [3,5,4,6,0,1,2,9])) (DG 9 0)) (BP 2 (DN (SW 10268 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 9) (SB (SW 1298 0 1 0 0 [7,0,2,1,6,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 108 1 0 0 0 [3,5,6])) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 0)))) (DF 2) (DF 9) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1456 1 2 0 0 [0,4,5,1,7,8])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 5) (SB (SW 175 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (DF 1))
]
private theorem sl72_ok : checkNarSlice certNarTbl 10210 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,9])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2946 0 1 2 0 [0,1,2,5,6,7])) (DG 9 0)) (BP 2 (DN (SW 1118 1 2 0 0 [3,5,6,7,9])) (DG 9 0))) (DG 5 0))) (DR 0)) (DL 0))) (DF 6) (SB (SW 1299 0 1 0 0 [7,0,2,1,6,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 1 0 0 0 [5,6])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 2) (DF 9) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1865 1 2 0 0 [0,3,4,5,1,7,8])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 175 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (SB (SW 175 2 0 0 0 [4,5,7])) (DF 1) (DF 5) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3795 0 2 1 0 [0,1,3,8,4,5,6]))) (BP 2 (DG 3 1) (DN (SW 5001 0 2 1 0 [0,1,3,7,9,8,4,6])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 7045 1 0 2 0 [4,5,6,0,1,3,7,8,9]))))) (DG 2 0)) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 108 0 0 0 0 [0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 8) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 202 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 10212 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 476 2 0 0 0 [9,7,1]))) (BP 2 (DG 5 1) (DN (SW 10099 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7055 0 1 2 0 [0,1,2,3,5,6,7,8,9]))))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3794 0 1 2 0 [0,1,2,3,4,5,6]))) (BP 2 (DG 3 1) (DN (SW 7056 0 1 2 0 [0,1,2,3,4,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4998 0 2 1 0 [0,1,3,2,7,9,8,6])))))) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 108 0 0 0 0 [0,1,3])) (DG 6 0))) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 8) (DF 2) (DF 2) (DF 6) (DF 4) (SB (SW 1065 0 2 0 0 [4,1,3,5,8])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 202 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 10214 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 476 2 0 0 0 [9,7,1]))) (BP 2 (DG 5 1) (DN (SW 10100 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7058 0 1 2 0 [0,1,2,3,5,6,7,8,9])))))) (DG 1 0)) (DL 0))) (DF 3) (DF 8) (DF 2) (DF 2) (DF 5) (DF 3) (SB (SW 979 0 2 0 0 [3,1,4,6,8])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10269 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4978 1 0 2 0 [4,5,6,0,1,3,7,9])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 9) (DF 7) (DF 7) (DF 9) (SB (SW 1237 1 0 0 0 [7,4,5,0,3,1])) (DF 7) (DF 7) (DF 7)) (SB (SW 1625 0 2 0 0 [4,0,2,1,3,7,8])) (DF 4) (DF 4) (SB (SW 130 0 0 0 0 [0,4,2])) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 10216 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5379 0 1 2 0 [0,1,2,4,5,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 5) (SB (SW 1371 0 2 0 0 [0,2,1,4,6,7])) (DF 4) (DF 4) (DF 4)) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 9) (DF 3) (DF 9)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4060 0 2 1 0 [0,1,3,9,4,5,6])) (DG 9 0)) (BP 2 (DN (SW 10271 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 7044 1 0 2 0 [4,5,6,0,1,3,7,8,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 9) (SB (SW 1237 1 0 0 0 [7,4,5,0,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 108 0 0 0 0 [0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 7) (DF 9) (DF 3)) (SB (SW 1370 0 2 0 0 [0,2,3,6,7,8])) (DF 4) (DF 4) (DF 6) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 10218 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2953 0 2 1 0 [0,1,3,4,6,5])) (DN (SW 626 0 2 0 0 [0,1,3,8]))) (BP 2 (DN (SW 10272 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10098 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 130 0 0 0 0 [0,7,3])) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 7) (SB (SW 1063 0 1 0 0 [7,1,2,8,5])) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 5) (SB (SW 993 0 2 0 0 [0,2,1,4,7])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 2 0 0 [1,3,7,9])) (DG 9 0)) (BP 2 (DN (SW 10273 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 5) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 4) (DF 4) (DF 4)) (DF 9) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 9) (DF 9) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 176 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 10220 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [5,6,8,9])) (DG 9 0)) (BP 2 (DN (SW 7604 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 9) (SB (SW 1283 1 0 0 0 [7,5,4,0,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [7,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 7) (DF 9) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 626 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 10098 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1669 0 1 0 0 [7,0,1,2,8,4,5])) (DF 3) (SB (SW 1669 0 1 0 0 [7,0,1,2,8,4,5])) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 5) (SB (SW 994 0 2 0 0 [0,2,1,4,6])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 10222 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3795 0 2 1 0 [0,1,3,8,4,5,6]))) (BP 2 (DG 3 1) (DN (SW 5001 0 2 1 0 [0,1,3,7,9,8,4,6])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 7045 1 0 2 0 [4,5,6,0,1,3,7,8,9]))))) (DG 2 0)) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 108 0 0 0 0 [0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 8) (DF 4) (DF 4) (DF 6) (DF 8) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 202 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 605 0 2 0 0 [0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 10097 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 5) (DF 9) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2954 0 2 1 0 [0,1,3,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 7605 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (SB (SW 1063 0 1 0 0 [7,1,2,8,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 0 0 0 0 [7,1])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 5) (DF 9) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 10224 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 995 2 0 0 0 [6,9,7,0,1])) (DG 9 0)) (BP 2 (DN (SW 10275 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5381 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 1183 0 2 0 0 [3,0,2,4,7,8])) (DF 3) (DF 3) (DF 5) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1238 1 2 0 0 [0,1,3,4,5,7])) (DF 0) (DF 0) (DF 0)) (DF 9) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 6) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 476 2 0 0 0 [9,7,1]))) (BP 2 (DG 5 1) (DN (SW 10099 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7055 0 1 2 0 [0,1,2,3,5,6,7,8,9]))))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 5) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5))
]
private theorem sl80_ok : checkNarSlice certNarTbl 10227 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [4,5,8,9])) (DG 9 0)) (BP 2 (DN (SW 6255 1 0 2 0 [4,3,5,2,1,8,7,9])) (DG 9 0))) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1284 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0)) (DF 9) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 6) (DF 9) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 2560 1 0 2 0 [5,4,6,1,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (SB (SW 1371 0 1 0 0 [0,3,1,7,6,5])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 9) (DF 3)) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 7053 0 1 2 0 [0,1,2,3,4,5,6,7,9]))))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 202 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 10229 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4993 0 1 2 0 [0,1,2,3,4,5,6,8]))) (BP 2 (DG 3 1) (DN (SW 7054 0 1 2 0 [0,1,2,3,4,5,6,7,9])))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 108 0 0 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1065 0 2 0 0 [4,1,3,5,8])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 202 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 2 1 0 0 [7,9,8,6])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 626 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2153 0 2 1 0 [0,1,3,6])) (DG 9 0)) (BP 2 (DN (SW 10276 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5382 0 2 1 0 [0,1,3,2,7,9,8,4])) (DG 9 0))))) (DG 1 0)) (DL 0))) (DF 6) (SB (SW 993 0 1 0 0 [0,3,1,7,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 108 0 0 0 0 [0,1,3])) (DG 6 0))) (DG 1 0)) (DL 0)))) (DF 6) (DF 9) (DF 3)) (DF 6) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [4,0,1])) (DF 4) (SB (SW 1456 0 2 0 0 [4,1,3,5,7,8])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 10232 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,9])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,8])) (DG 9 0)) (BP 2 (DN (SW 4625 0 2 1 0 [1,3,2,7,9,8,5])) (DG 9 0))) (DG 5 0))) (DG 1 0)) (DL 0))) (DF 5) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 50 2 0 0 0 [4,7])) (DR 4))) (DG 1 0)) (DL 0)))) (DF 4) (DF 5) (DF 2)) (DF 6) (SB (SW 176 1 0 0 0 [8,6,5])) (DF 3) (DF 3) (SB (SW 98 0 0 0 0 [7,0,1])) (DF 6) (DF 9) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 176 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 3 1)) (BP 2 (DG 6 1) (DG 3 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 626 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 5382 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 5 0))) (DG 1 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (BP 1 (DN (SW 206 1 0 0 0 [4,8,6,5])) (DG 5 0))) (DG 1 0)) (DL 0)))) (DF 3)) (DF 5) (SB (SW 994 0 2 0 0 [0,2,1,4,6])) (DF 2) (DF 2) (DF 6) (DF 4) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 10234 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3794 0 1 2 0 [0,1,2,3,4,5,6]))) (BP 2 (DG 3 1) (DN (SW 7056 0 1 2 0 [0,1,2,3,4,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4998 0 2 1 0 [0,1,3,2,7,9,8,6])))))) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 108 0 0 0 0 [0,1,3])) (DG 6 0))) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 6) (DF 8) (DF 2) (DF 2) (DF 6) (DF 4) (SB (SW 1065 0 2 0 0 [4,1,3,5,8])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 202 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 661 1 2 0 0 [4,5,6,9])) (DG 3 1)) (BP 2 (DN (SW 2152 0 1 2 0 [0,1,2,9])) (DG 3 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 763 1 2 0 0 [4,5,6,9])) (DG 3 1)) (BP 2 (DN (SW 7614 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)) (DL 0))) (DF 3) (SB (SW 1456 0 1 0 0 [7,1,2,8,6,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 0 0 0 0 [7,1])) (DG 5 0)) (DL 8)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 9) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 108 0 0 0 0 [0,1,2])) (DG 3 1))) (DG 1 0)) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 108 0 0 0 0 [0,1,2])) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 4) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 10236 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 2 1 0 0 [6,9,8,5])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 626 0 1 0 0 [0,1,2,4])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 995 2 0 0 0 [6,9,7,0,1])) (DG 9 0)) (BP 2 (DN (SW 10277 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7057 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0))))) (DG 1 0)) (DL 0))) (DF 5) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 3) (SB (SW 1457 0 2 0 0 [3,1,4,6,7,8])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1102 1 2 0 0 [0,2,3,5,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 476 2 0 0 0 [9,7,1]))) (BP 2 (DG 5 1) (DN (SW 10100 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7058 0 1 2 0 [0,1,2,3,5,6,7,8,9])))))) (DG 1 0)) (DL 0))) (DF 5) (DF 8) (DF 2) (DF 2) (DF 5) (DF 3) (SB (SW 979 0 2 0 0 [3,1,4,6,8])) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl85_ok : checkNarSlice certNarTbl 10238 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,9])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,5])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,8])) (DG 9 0)) (BP 2 (DN (SW 5383 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 9 0))) (DG 4 0))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 176 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 9) (DF 5)) (DF 4) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (SB (SW 98 0 0 0 0 [3,0,1])) (DF 4) (DF 4) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 626 0 1 0 0 [0,1,2,4])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7057 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0))) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 206 2 0 0 0 [5,4,7,8])) (DG 8 0))) (DG 1 0)) (DL 0)))) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 771 1 2 0 0 [0,3,5,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 98 0 0 0 0 [6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5))
]
private theorem sl86_ok : checkNarSlice certNarTbl 10240 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 2818 0 2 1 0 [0,1,3,2,7,9])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4997 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))))) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 108 0 0 0 0 [0,1,2])) (DG 3 1))) (DG 1 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (SB (SW 1065 0 1 0 0 [7,1,2,8,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,9])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2956 0 1 2 0 [0,1,2,3,5,6])) (DG 9 0)) (BP 2 (DN (SW 1118 1 2 0 0 [3,5,6,7,9])) (DG 9 0))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1118 1 2 0 0 [3,5,6,7,9])) (DG 9 0))) (DG 5 0)))) (DL 0))) (DF 6) (SB (SW 1238 0 1 0 0 [7,0,1,3,6,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 1 0 0 0 [5,6])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 6) (DF 9) (DF 2)) (SB (SW 1527 1 2 0 0 [0,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 176 1 0 0 0 [0,3,4])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 175 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (SB (SW 175 2 0 0 0 [4,5,7])) (DF 3) (DF 5) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 10242 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5319 0 2 1 0 [0,1,3,2,7,9,8,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 944 1 0 0 0 [7,4,5,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 1717 1 2 0 0 [0,2,4,5,1,6,7])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5318 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1473 1 0 0 0 [8,6,5,7,2,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 670 0 2 0 0 [0,2,3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 1001 1 2 0 0 [2,0,4,5,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5321 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1054 0 1 0 0 [7,3,2,8,6]))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0))))) (DF 3)) (SB (SW 302 0 2 0 0 [0,2,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 1376 1 2 0 0 [2,0,3,4,5,7])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3999 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1)))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (SB (SW 1473 1 0 0 0 [8,6,5,7,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 10244 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5322 0 1 2 0 [0,1,2,3,4,7,8,9])))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 729 0 2 0 0 [4,3,5,8])) (DF 2) (DF 2) (DF 2)) (SB (SW 941 1 2 0 0 [0,2,3,4,1])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5327 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)))))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (SB (SW 729 0 1 0 0 [7,2,8,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2919 0 1 2 0 [0,1,2,3,4,9]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 133 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 133 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 133 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 10248 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,9])) (DG 2 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2942 0 1 2 0 [0,1,2,5,6,8])) (DG 2 1)) (BP 2 (DN (SW 809 1 2 0 0 [3,5,6,7,9])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (SB (SW 686 1 0 0 0 [3,6,4,0])) (DF 2) (DF 2) (SB (SW 140 0 0 0 0 [7,0,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 180 2 0 0 0 [4,5,4,7])) (DF 1) (DF 1) (SB (SW 140 0 0 0 0 [3,0,3])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5351 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 9 0)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 9) (DF 2) (DF 2) (DF 7) (SB (SW 1716 0 1 0 0 [7,0,2,3,4,6,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 25 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 1063 1 2 0 0 [0,4,5,1,8])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 3) (SB (SW 1683 2 0 0 0 [4,5,7,6,3,0,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 10251 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5380 1 0 2 0 [3,5,4,6,0,1,2,9])) (DG 9 0)) (BP 2 (DN (SW 10268 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (DG 1 0)) (DR 0)))) (DF 7) (SB (SW 1716 0 1 0 0 [7,0,2,3,4,6,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 146 1 0 0 0 [3,5,6])) (DG 5 0)) (DG 1 0)) (DR 0)) (DL 7)))) (DF 2) (DF 9) (DF 2)) (DF 0) (SB (SW 25 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 1456 1 2 0 0 [0,4,5,1,7,8])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 3) (SB (SW 1194 2 0 0 0 [4,4,7,3,0,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl91_ok : checkNarSlice certNarTbl 10253 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,9])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2946 0 1 2 0 [0,1,2,5,6,7])) (DG 9 0)) (BP 2 (DN (SW 1118 1 2 0 0 [3,5,6,7,9])) (DG 9 0))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (BP 1 (DG 1 1) (DG 5 0))) (DR 0)))) (DF 6) (SB (SW 1214 1 0 0 0 [3,6,5,7,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 1 0 0 0 [5,6])) (DG 5 0))) (DR 0)) (DL 7)))) (DF 2) (DF 9) (DF 2)) (DF 3) (SB (SW 1194 2 0 0 0 [4,4,7,3,0,1])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 50 2 0 0 0 [4,7])) (DR 4))) (DR 0)) (DL 3))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2))) (DF 1) (DF 5) (DF 1)) (DF 0) (SB (SW 43 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 1865 1 2 0 0 [0,3,4,5,1,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 10254 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10269 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10270 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 9) (DF 9) (DF 7) (DF 7) (SB (SW 1243 1 0 0 0 [7,4,5,0,3,1])) (DF 7) (DF 9) (DF 7)) (SB (SW 1733 0 2 0 0 [4,2,1,3,5,7,8])) (SB (SW 9 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 1262 0 2 0 0 [4,2,1,3,5,8])) (DF 4) (SB (SW 25 0 0 0 0 [4,1])) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1914 1 2 0 0 [2,0,3,4,5,1,6,7])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7599 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 5) (DF 4) (DF 4) (SB (SW 1285 2 0 0 0 [4,7,0,3,2,1])) (DF 4) (DF 5) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 9) (SB (SW 1262 0 1 0 0 [7,3,1,2,8,5])) (DF 9) (DF 9) (DF 9)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1262 2 1 0 0 [1,5,7,6,0,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 10255 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4060 0 2 1 0 [0,1,3,9,4,5,6])) (DG 9 0)) (BP 2 (DN (SW 10271 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 7576 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 7) (SB (SW 1243 1 0 0 0 [7,4,5,0,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 146 0 0 0 0 [0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 7) (DF 9) (DF 3)) (SB (SW 1599 0 2 0 0 [4,2,1,5,5,7,8])) (SB (SW 9 0 0 0 0 [4,1])) (DF 4) (DF 4) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 4) (SB (SW 25 0 0 0 0 [4,1])) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1915 1 2 0 0 [2,0,3,4,5,1,6,7])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2953 0 2 1 0 [0,1,3,4,6,5])) (DN (SW 2955 0 2 1 0 [0,1,3,4,6,5]))) (BP 2 (DN (SW 10272 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10274 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 7) (SB (SW 1262 0 1 0 0 [7,3,1,2,8,5])) (DF 3) (DF 3) (SB (SW 1682 0 1 0 0 [7,0,1,2,8,4,5])) (DF 7) (SB (SW 1063 0 1 0 0 [7,1,2,8,5])) (DF 3)) (DF 5) (DF 5) (DF 4) (DF 4) (SB (SW 1642 2 0 0 0 [4,4,7,0,3,2,1])) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1916 1 2 0 0 [2,0,3,4,5,1,7,6])) (DF 0) (DF 1) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 10257 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 2 0 0 [1,3,7,9])) (DG 9 0)) (BP 2 (DN (SW 10273 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 5) (DF 4) (DF 4) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 4) (DF 5) (DF 4)) (DF 9) (SB (SW 1262 0 1 0 0 [7,3,1,2,8,5])) (DF 3) (DF 3) (SB (SW 1682 0 1 0 0 [7,0,1,2,8,4,5])) (DF 9) (DF 9) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [1,5,7])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [5,6,8,9])) (DG 9 0)) (BP 2 (DN (SW 7604 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 7) (SB (SW 1285 1 0 0 0 [7,5,0,2,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [7,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 7) (DF 9) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1643 2 1 0 0 [1,1,7,6,0,2,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 10259 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2954 0 2 1 0 [0,1,3,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 7605 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (SB (SW 1063 0 1 0 0 [7,1,2,8,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 0 0 0 0 [7,1])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 4) (DF 4) (DF 9) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 8) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 995 2 0 0 0 [6,9,7,0,1])) (DG 9 0)) (BP 2 (DN (SW 10275 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5381 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (SB (SW 1599 0 2 0 0 [3,2,1,4,4,7,8])) (SB (SW 9 0 0 0 0 [3,1])) (DF 3) (DF 3) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 3) (SB (SW 25 0 0 0 0 [3,1])) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 854 2 1 0 0 [4,5,7,0,1])) (DF 0) (DF 1) (DF 0)) (DF 6) (SB (SW 1914 1 0 0 0 [3,7,5,4,0,6,2,1])) (DF 5) (DF 5) (SB (SW 1774 1 0 0 0 [7,7,5,4,6,6,2])) (DF 6) (DF 9) (DF 5))
]
private theorem sl96_ok : checkNarSlice certNarTbl 10261 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 2 1 0 0 [7,9,8,6])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 764 2 1 0 0 [7,9,8,6])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2153 0 2 1 0 [0,1,3,6])) (DG 9 0)) (BP 2 (DN (SW 10276 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5382 0 2 1 0 [0,1,3,2,7,9,8,4])) (DG 9 0))))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (SB (SW 1642 1 0 0 0 [4,7,6,0,2,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 146 0 0 0 0 [0,1,3])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 6) (DF 9) (DF 3)) (DF 4) (SB (SW 176 2 0 0 0 [5,7,8])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 44 0 0 0 0 [4,1])) (DR 5))) (DG 1 0)) (DL 4))) (DF 5) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 8) (DF 3))) (DF 4) (SB (SW 1456 0 2 0 0 [4,1,3,5,7,8])) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1951 1 2 0 0 [2,0,3,4,5,1,6,7])) (DF 0) (DF 1) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 10263 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 661 1 2 0 0 [4,5,6,9])) (DG 3 1)) (BP 2 (DN (SW 2152 0 1 2 0 [0,1,2,9])) (DG 3 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 763 1 2 0 0 [4,5,6,9])) (DG 3 1)) (BP 2 (DN (SW 7614 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (SB (SW 1456 0 1 0 0 [7,1,2,8,6,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 0 0 0 0 [7,1])) (DG 5 0)) (DL 8)) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 9) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 146 0 0 0 0 [0,1,2])) (DG 3 1))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 108 0 0 0 0 [4,1,2])) (DG 1 0)) (DL 4)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 4) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 8) (DF 0) (DF 1) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 10264 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 2 1 0 0 [6,9,8,5])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 764 2 1 0 0 [6,9,8,5])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 995 2 0 0 0 [6,9,7,0,1])) (DG 9 0)) (BP 2 (DN (SW 10277 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7617 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0))))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 44 0 0 0 0 [3,1])) (DR 4))) (DG 1 0)) (DL 3)))) (DF 3) (SB (SW 1457 0 2 0 0 [3,1,4,6,7,8])) (DF 2)) (DF 5) (SB (SW 1916 0 1 0 0 [0,6,1,2,3,7,4,5])) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 44 0 0 0 0 [6,1])) (DG 5 0))) (DG 1 0)) (DL 6))) (DF 3) (DF 5) (DF 2) (DF 2) (DF 5) (DF 3) (SB (SW 98 0 0 0 0 [4,3,1])) (DF 2))) (DF 5) (DF 9) (DF 5)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1102 1 2 0 0 [0,2,3,5,7])) (DF 0) (DF 1) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 10265 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,9])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,5])) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,8])) (DG 9 0)) (BP 2 (DN (SW 5383 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 9 0))) (DG 4 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (SB (SW 176 1 0 0 0 [7,5,4])) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 44 0 0 0 0 [6,1])) (DG 4 0))) (DG 1 0)) (DL 6)))) (DF 5) (DF 9) (DF 5)) (DF 4) (SB (SW 176 2 0 0 0 [4,7,8])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 44 0 0 0 0 [3,1])) (DR 4))) (DG 1 0)) (DL 3))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4))) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 176 1 0 0 0 [0,1,2])) (DF 0) (DF 1) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 10266 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,9])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2956 0 1 2 0 [0,1,2,3,5,6])) (DG 9 0)) (BP 2 (DN (SW 1118 1 2 0 0 [3,5,6,7,9])) (DG 9 0))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1118 1 2 0 0 [3,5,6,7,9])) (DG 9 0))) (DG 5 0)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 5 0)) (BP 1 (DG 1 1) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0)))))) (DF 6) (SB (SW 854 1 0 0 0 [3,6,5,7,0])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 5 0)) (BP 1 (DN (SW 66 1 0 0 0 [5,6])) (DG 5 0))) (DG 2 0)) (DL 7)))) (DF 6) (DF 9) (DF 2)) (DF 3) (SB (SW 1915 0 2 0 0 [0,3,1,2,5,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 50 2 0 0 0 [4,7])) (DR 4))) (DG 1 0)) (DL 3))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 7) (DF 2))) (DF 3) (DF 5) (DF 1)) (SB (SW 1210 1 2 0 0 [0,3,5,1,7,8])) (SB (SW 43 1 0 0 0 [0,4])) (DF 0) (DF 0) (SB (SW 176 1 0 0 0 [0,3,4])) (DF 0) (SB (SW 43 1 0 0 0 [0,4])) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 10267 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 2 0) (BP 2 (DG 9 0) (DN (SW 5030 0 1 2 0 [0,3,4,5,6,7,8,9]))))) (DG 1 0))) (DL 0))) (SB (SW 1278 1 2 0 0 [0,4,5,1,7,8])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 4 0) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9) (DF 2)) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 50 2 0 0 0 [4,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DN (SW 2846 0 2 1 0 [0,1,3,9,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DG 9 0) (DN (SW 2334 0 2 1 0 [0,1,3,2,9]))) (DL 7))) (DL 4))) (DL 0))) (SB (SW 144 0 0 0 0 [0,3,1])) (DF 7) (DF 9) (DF 9) (DF 9) (DF 7) (DF 7) (SB (SW 146 0 0 0 0 [0,1,3]))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (SB (SW 44 0 0 0 0 [4,1])) (SB (SW 167 0 0 0 0 [4,2,1])) (SB (SW 892 0 2 0 0 [4,1,3,5,8])) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 1871 1 2 0 0 [0,2,3,4,1,5,6,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 2 0 0 0 [1,7])))
]
private theorem sl102_ok : checkNarSlice certNarTbl 10268 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3819 0 2 1 0 [0,1,3,2,7,6,5])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 688 0 1 0 0 [7,3,2,6]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 4) (DF 6)) (SB (SW 1144 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 5041 0 1 2 0 [0,1,2,3,4,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 3821 0 1 2 0 [0,1,2,3,7,8,9]))))) (DL 4))) (DL 0))) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 7) (DF 9) (DF 3)) (SB (SW 59 2 0 0 0 [7,8])) (DF 4) (SB (SW 44 0 0 0 0 [4,1])) (DF 6) (SB (SW 1278 0 2 0 0 [4,1,3,5,7,8])) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 1872 1 2 0 0 [0,2,3,4,1,5,6,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 2 0 0 0 [1,7])))
]
private theorem sl103_ok : checkNarSlice certNarTbl 10270 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3820 0 1 2 0 [0,1,2,3,5,6,7])) (DN (SW 2844 0 1 2 0 [0,1,2,3,5,7]))))) (DL 4))) (DL 0))) (SB (SW 167 0 0 0 0 [7,3,1])) (SB (SW 892 0 1 0 0 [7,1,2,8,5])) (DF 3) (DF 3) (SB (SW 892 0 1 0 0 [7,1,2,8,5])) (DF 7) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 688 0 1 0 0 [7,3,2,6]))) (DL 4))) (DL 0)))) (DF 3)) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 4) (SB (SW 146 0 0 0 0 [0,1,2]))) (SB (SW 1873 1 2 0 0 [0,2,3,4,1,5,7,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 2548 0 1 2 0 [1,2,3,5,9]))))) (DL 4))) (DL 0))) (SB (SW 59 2 0 0 0 [6,7])) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 4) (SB (SW 50 2 0 0 0 [4,7]))) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 9) (DF 3)) (SB (SW 59 2 0 0 0 [5,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3])))
]
private theorem sl104_ok : checkNarSlice certNarTbl 10272 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 2843 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 688 0 1 0 0 [7,3,2,6]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 4) (DF 6)) (SB (SW 1589 1 2 0 0 [0,2,3,4,1,5,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DN (SW 10133 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DN (SW 5044 0 1 2 0 [0,1,2,5,6,7,8,9]))))) (DL 3))) (DL 0))) (SB (SW 59 2 0 0 0 [7,8])) (DF 3) (SB (SW 44 0 0 0 0 [3,1])) (DF 5) (SB (SW 1279 0 2 0 0 [3,1,4,6,7,8])) (DF 3) (DF 3) (SB (SW 44 0 0 0 0 [3,1]))) (SB (SW 59 2 0 0 0 [5,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 66 2 0 0 0 [7,5]))) (DF 9) (DF 9) (DF 5) (DF 5) (DF 9) (DF 6) (DF 9) (DF 5))
]
private theorem sl105_ok : checkNarSlice certNarTbl 10274 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 5045 0 1 2 0 [0,1,2,3,4,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 5048 0 2 1 0 [0,1,3,2,7,9,8,4]))))))) (DL 0))) (DF 6) (SB (SW 1278 0 2 0 0 [4,1,3,5,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 4) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 7 0)))) (DL 0)))) (DF 2)) (DF 6) (DF 9) (DF 3) (DF 3) (DF 9) (DF 6) (DF 9) (DF 3)) (SB (SW 1934 1 2 0 0 [0,2,3,4,1,5,6,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 2 0 0 0 [1,7]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DN (SW 7111 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DN (SW 5049 0 1 2 0 [0,1,2,3,5,6,8,9]))))))) (DL 0))) (DF 5) (SB (SW 1279 0 2 0 0 [3,1,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 6 1) (BP 2 (DG 8 0) (DG 7 0)))) (DL 0)))) (DF 2)) (SB (SW 59 2 0 0 0 [5,7])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 66 2 0 0 0 [7,5]))) (DF 5) (DF 9) (DF 5) (DF 5) (DF 9) (DF 5) (DF 9) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10288 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 1786 0 1 0 0 [0,1,3,2,4,7,5])))) (DG 3 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1) (DF 1))
]
private theorem sl106_ok : checkNarSlice certNarTbl 10276 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10289 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1191 1 0 0 0 [4,7,5,0,1,3])) (DG 2 1))) (DG 3 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,9])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,9])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 2 0 0 [4,6,8])) (DR 7)) (BP 2 (DN (SW 809 0 2 0 0 [0,1,3,7,9])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 71 1 0 0 0 [7,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DR 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1 1 0 0 0 [4,7])) (DR 4))) (DR 0))))) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 180 2 0 0 0 [1,5,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 10279 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 9 0)) (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,4,5])) (DG 9 0))) (DR 4))) (DR 0)))) (DF 2) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 50 2 0 0 0 [4,7])) (DR 4))) (DR 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 71 0 0 0 0 [7,0,3])) (DF 3) (DF 3) (SB (SW 180 0 0 0 0 [7,0,7,1])) (DF 3) (DF 9) (DF 3)) (DF 0) (SB (SW 176 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (SB (SW 180 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 10281 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 497 0 2 0 0 [1,3,9])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 497 0 2 0 0 [1,3,9])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 230 2 1 0 0 [7,8,4])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DR 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1 1 0 0 0 [4,7])) (DR 4))) (DR 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4631 1 0 2 0 [4,3,5,1,8,7,9])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 1086 1 0 0 0 [7,4,5,3,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 6265 0 2 1 0 [1,3,2,7,9,8,6,5])) (DG 9 0))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)))) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1416 0 2 0 0 [0,2,3,4,7,6])) (DF 2)) (DF 6) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (SB (SW 172 1 0 0 0 [4,8,5])) (DF 3)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 10282 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 6 1)) (BP 2 (DG 2 1) (DG 6 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 211 0 2 0 0 [0,2]))) (BP 2 (DG 2 1) (DN (SW 1117 2 1 0 0 [7,9,3,6,5])))) (DR 3))) (DR 0)))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 3)) (BP 1 (DN (SW 1 0 0 0 0 [0,7])) (DR 3))) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DR 7))) (DR 4)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (DG 3 0)) (DL 7)))) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1786 0 2 0 0 [0,1,2,3,5,4,6])) (DF 4)) (DF 8) (DF 1) (SB (SW 38 1 0 0 0 [0,3])) (DF 0) (DF 1) (DF 0) (DF 1) (SB (SW 1426 1 2 0 0 [2,0,3,4,5,1])))
]
private theorem sl110_ok : checkNarSlice certNarTbl 10285 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])))) (DR 4)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1409 2 0 0 0 [5,4,6,0,2,1]))))) (BP 0 (DG 1 0) (DG 1 0))))) (DF 4)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 8) (DF 1) (SB (SW 38 1 0 0 0 [0,3])) (DF 0) (DF 1) (DF 0) (DF 1) (SB (SW 1395 2 1 0 0 [1,5,2,0,4,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 6 1)) (DG 3 0)) (DR 4)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 3) (SB (SW 1786 0 1 0 0 [0,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 8) (DF 2)) (DF 5) (DF 1) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (SB (SW 1069 2 1 0 0 [5,1,7,2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 6 1)) (DG 3 0))))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 3) (SB (SW 1191 1 0 0 0 [4,7,5,0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (SB (SW 1399 1 2 0 0 [0,2,4,5,1,7])))
]
private theorem sl111_ok : checkNarSlice certNarTbl 10287 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 2 1)) (BP 2 (DN (SW 9712 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) (DG 2 1))) (DG 1 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 180 2 0 0 0 [4,5,4,7])) (DG 2 1))))))) (DF 1)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (SB (SW 1417 0 1 0 0 [0,7,1,3,5,6])) (DF 2)) (DF 1) (SB (SW 4 1 0 0 0 [0,4])) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,4])) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 9712 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [4,5,4,7])) (DG 2 1)) (DG 2 0)))))) (DF 1)) (DF 2) (DF 2) (SB (SW 1417 0 1 0 0 [0,7,1,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 9712 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 1418 0 2 0 0 [0,3,2,4,7,6])) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)) (DF 2) (DF 2) (SB (SW 1395 0 1 0 0 [6,0,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl112_ok : checkNarSlice certNarTbl 10290 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DG 7 0) (DR 5)) (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DR 5))))))) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1798 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3)) (DF 5) (SB (SW 4 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 38 0 0 0 0 [4,1])) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0)))) (DR 0)))) (DF 3) (DF 3) (SB (SW 1798 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 6) (DF 2) (DF 2) (DF 5) (DF 5) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1532 1 2 0 0 [0,3,2,4,1,7])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0)))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 176 1 0 0 0 [0,1,2])) (DR 4)) (DG 3 0)))))) (DF 0)) (DF 5) (DF 5) (SB (SW 1791 0 1 0 0 [0,6,1,2,7,4,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2))
]
private theorem sl113_ok : checkNarSlice certNarTbl 10293 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7))) (DR 4))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 4 1)) (BP 2 (DN (SW 180 2 0 0 0 [1,5,1,7])) (DG 4 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DR 5)) (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DR 5))) (DR 2))))) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1795 1 0 0 0 [4,7,6,5,0,1,3])) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DR 4))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1799 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1545 2 1 0 0 [1,7,5,6,0,3])) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 10296 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DG 3 0) (DR 2)) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 180 1 0 0 0 [0,2,0,3])) (DR 5))) (DR 2)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1800 0 2 0 0 [0,1,2,3,5,4,6])) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DR 2)) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 176 2 0 0 0 [1,5,7]))) (DL 1)) (DR 2))))) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1801 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2)) (DF 9) (DF 3) (SB (SW 38 0 0 0 0 [7,1])) (DF 3) (DF 9) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 1 2 0 0 [4,6,7,8,9,0,2,3,1])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 3) (DF 3) (SB (SW 1795 1 0 0 0 [4,7,6,5,0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1796 1 2 0 0 [2,0,3,4,5,1,7])) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 10298 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1802 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2)) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1794 1 2 0 0 [2,0,3,4,1,7,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DR 7)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0)) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (SB (SW 1799 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1546 1 2 0 0 [0,3,2,4,1,7])) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 10301 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 1 0 2 0 [3,4,0,2,1,6,8,7,9])) (DG 5 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0)) (DR 3))) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1797 1 2 0 0 [1,0,2,3,4,6,5])) (DF 0)) (DF 5) (DF 5) (SB (SW 1792 0 1 0 0 [0,6,1,2,3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0)) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1442 2 1 0 0 [4,5,6,0,2,1])) (DF 0)) (DF 5) (DF 5) (SB (SW 1545 1 0 0 0 [7,4,5,3,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9712 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 6 1)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 3) (DF 3) (SB (SW 1800 0 1 0 0 [0,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1069 2 1 0 0 [5,1,7,2,0])) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 10304 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DR 3))) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1458 1 2 0 0 [1,0,3,4,7,5])) (DF 0)) (DF 5) (DF 5) (SB (SW 1426 0 1 0 0 [0,6,1,2,3,7])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (SB (SW 1801 0 1 0 0 [0,1,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1437 2 1 0 0 [5,1,6,0,3,2])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1445 2 1 0 0 [4,5,6,0,2,1])) (DF 0)) (DF 5) (DF 5) (SB (SW 1793 0 1 0 0 [0,6,1,2,7,4,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])))
]
private theorem sl118_ok : checkNarSlice certNarTbl 10307 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 1802 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1573 2 1 0 0 [1,7,5,6,0,3])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2])) (DF 0)) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl119_ok : checkNarSlice certNarTbl 10310 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10281 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DR 6)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1444 2 1 0 0 [4,5,6,0,2,1])) (DF 0)) (DF 5) (DF 5) (SB (SW 1794 0 1 0 0 [0,6,1,2,7,4,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10212 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0))) (DR 0)))) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 6) (SB (SW 1785 1 0 0 0 [3,5,6,0,7,1,2])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,4])) (DF 0)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 3) (SB (SW 172 2 0 0 0 [5,4,7])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7427 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 2 1))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0))) (DR 0)))) (DF 2) (SB (SW 1785 1 0 0 0 [3,5,6,0,7,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 3) (SB (SW 170 2 0 0 0 [5,4,7])) (DF 1))
]
private theorem sl120_ok : checkNarSlice certNarTbl 10313 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7403 0 2 1 0 [0,2,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 1797 0 1 0 0 [0,7,2,1,3,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0)) (DF 1) (DF 1) (SB (SW 1796 0 2 0 0 [0,3,1,2,5,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 5125 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 5 0)) (DG 2 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7645 2 1 0 0 [6,9,8,7,3,5,4,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1191 1 2 0 0 [1,0,3,4,7,5])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl121_ok : checkNarSlice certNarTbl 10316 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 5124 2 1 0 0 [6,9,8,7,3,4,0,1])) (DG 7 0)) (BP 2 (DN (SW 2859 0 1 2 0 [0,2,3,5,7,8])) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 7 1)) (DG 2 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3187 1 0 2 0 [3,4,5,2,1,7])) (DG 7 0)) (BP 2 (DN (SW 307 0 2 0 0 [0,6,7])) (DG 7 0))) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 518 1 2 0 0 [1,4,6,5])) (DG 5 0)) (BP 2 (DG 5 0) (DG 5 0))) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 197 0 0 0 0 [0,6,6,1])) (DG 2 1))) (DR 6)) (DL 6))) (DF 0) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 1) (DF 0))) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5124 2 1 0 0 [6,9,8,7,3,4,0,1])) (DG 7 0)) (BP 2 (DN (SW 2859 0 1 2 0 [0,2,3,5,7,8])) (DG 7 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DG 7 1)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3187 1 0 2 0 [3,4,5,2,1,7])) (DG 7 0)) (BP 2 (DN (SW 307 0 2 0 0 [0,6,7])) (DG 7 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 518 1 2 0 0 [1,4,6,5])) (DG 5 0)) (BP 2 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 197 0 0 0 0 [0,6,6,1])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 6))) (DF 0) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 1) (DF 0))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl122_ok : checkNarSlice certNarTbl 10318 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6409 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 7105 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (DL 7))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9679 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6410 0 1 2 0 [0,1,2,3,4,5,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6440 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DN (SW 4726 0 1 2 0 [0,1,2,3,5,7,8,9]))))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 7) (DF 9) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6418 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DN (SW 6419 0 1 2 0 [0,1,2,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 830 1 2 0 0 [0,2,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 9) (DF 5)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2))
]
private theorem sl123_ok : checkNarSlice certNarTbl 10320 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6419 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DN (SW 183 0 0 0 0 [0,6,6,1]))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0)))) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9692 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9686 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6443 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DN (SW 9696 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 7) (DF 9) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 10323 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6442 0 1 2 0 [0,1,2,3,4,5,7,8,9])))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 7) (SB (SW 1054 0 1 0 0 [7,3,2,8,6])) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9694 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6269 0 1 2 0 [1,2,3,5,6,7,8,9])))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9696 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 1 0 0 0 [4,7,6])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9695 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 10327 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6441 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (SB (SW 1054 0 1 0 0 [7,3,2,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6443 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 9698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 9) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 1 0 0 0 [3,7,5])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9699 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,6])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl126_ok : checkNarSlice certNarTbl 10331 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 9) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0)) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 1442 0 1 0 0 [0,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 0) (SB (SW 1546 1 2 0 0 [0,3,2,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6431 0 2 1 0 [0,1,3,7,9,8,4,5,6])) (DG 3 1)) (DG 6 0))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1177 0 1 0 0 [0,3,4,7,5,6]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 10335 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 9687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9688 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 9688 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1177 0 1 0 0 [0,3,4,7,5,6]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10281 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DR 7)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 1443 0 1 0 0 [0,3,2,7,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1532 1 2 0 0 [0,3,2,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9690 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6428 0 1 2 0 [0,1,2,3,4,5,6,7,9]))))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5))
]
private theorem sl128_ok : checkNarSlice certNarTbl 10339 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9691 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,6])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [5,4])) (DR 4)) (DL 5)) (DR 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9705 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4729 0 1 2 0 [0,1,2,4,5,6,7,9])) (DN (SW 6454 0 1 2 0 [0,1,2,4,5,6,7,8,9])))))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (SB (SW 1441 0 2 0 0 [0,2,3,6,8,7])) (DF 2)) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 10343 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10284 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6456 0 2 1 0 [0,1,3,7,9,8,4,6,5])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 9706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 6270 0 2 1 0 [1,3,2,7,9,8,6,5])))))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3)) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9705 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6454 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1175 0 1 0 0 [0,3,2,4,7,6])) (DN (SW 51 1 0 0 0 [4,6])))) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (SB (SW 55 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6456 0 2 1 0 [0,1,3,7,9,8,4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6270 0 2 1 0 [1,3,2,7,9,8,6,5])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 172 1 0 0 0 [4,8,5])) (DN (SW 51 1 0 0 0 [4,6])))) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 10345 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9706 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 6270 0 1 2 0 [1,2,3,4,5,6,8,9])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1416 0 1 0 0 [0,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6])))) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 9704 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6449 0 2 1 0 [0,1,3,2,7,8,9,4,5])))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9708 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9709 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4729 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,8,9])))))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (SB (SW 1749 0 2 0 0 [3,0,2,5,4,8,7])) (DF 2)) (DF 0) (DF 0) (SB (SW 169 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5))
]
private theorem sl131_ok : checkNarSlice certNarTbl 10348 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9709 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 5 1))))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DN (SW 51 1 0 0 0 [3,5])))) (DR 0)) (DL 0)))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (SB (SW 55 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 9711 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6448 0 1 2 0 [0,1,2,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6456 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6448 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DN (SW 179 1 0 0 0 [7,4,5])))) (DR 0)) (DL 0)))) (DF 5)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2))
]
private theorem sl132_ok : checkNarSlice certNarTbl 10351 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6449 0 2 1 0 [0,1,3,2,7,8,9,4,5])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6456 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 172 2 0 0 0 [5,4,8])) (DN (SW 51 2 0 0 0 [5,7])))) (DR 0)) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9716 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 179 1 0 0 0 [7,4,5])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 51 2 0 0 0 [5,7])) (DR 4))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 10354 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DR 3))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1458 1 2 0 0 [1,0,3,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (SB (SW 1069 0 1 0 0 [0,6,1,3,7])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9712 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1418 1 2 0 0 [1,0,3,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (SB (SW 1399 1 0 0 0 [7,3,4,0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9714 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4727 0 1 2 0 [0,1,2,3,4,5,7,9])))))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 203 1 0 0 0 [1,1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 6451 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DN (SW 6452 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (SB (SW 1749 0 2 0 0 [3,0,2,5,4,8,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5))
]
private theorem sl134_ok : checkNarSlice certNarTbl 10357 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10280 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [4,7,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 1444 0 2 0 0 [0,2,3,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (SB (SW 1573 2 1 0 0 [1,7,5,6,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 1445 0 2 0 0 [0,2,3,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 1435 0 1 0 0 [0,7,3,2,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3]))) (DF 0) (DF 0) (SB (SW 1437 1 2 0 0 [2,0,4,1,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 10361 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9720 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 6503 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3189 1 0 2 0 [3,5,4,6,7,9])) (DN (SW 1092 1 2 0 0 [3,5,6,7,9])))))) (DR 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 6) (DF 9) (DF 2)) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 5) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9637 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 455 0 2 0 0 [1,3,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 9) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1146 0 1 0 0 [0,7,3,4,8,5])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9644 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 198 1 0 0 0 [4,8,8,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl136_ok : checkNarSlice certNarTbl 10364 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9645 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 4) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 198 2 0 0 0 [5,4,4,7])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 2 1)) (BP 2 (DN (SW 10251 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DR 7)) (BP 2 (DN (SW 10280 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DR 7))) (DR 3))) (DR 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (DN (SW 686 1 0 0 0 [3,6,4,0])) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (DN (SW 71 0 0 0 0 [7,0,2])) (DR 3))) (DR 0))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 180 2 0 0 0 [4,5,4,7])) (DG 2 1))) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 7 0) (DR 5)) (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DR 5))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3])) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 10367 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4812 2 1 0 0 [7,9,8,4,5,0,3,1])) (DN (SW 688 0 2 0 0 [0,1,3,9]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6715 2 1 0 0 [7,9,8,4,6,5,0,3,1])) (DN (SW 688 0 2 0 0 [0,1,3,9]))) (DL 7))) (DL 4)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,3])) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4815 1 2 0 0 [4,5,6,9,7,0,2,1])) (DN (SW 688 0 2 0 0 [0,1,3,9]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (BP 2 (DG 9 0) (DG 9 0)))) (DL 4)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (SB (SW 38 0 0 0 0 [0,3])) (DF 9) (DF 3) (DF 3) (SB (SW 1679 1 0 0 0 [8,4,6,0,7,2,3])) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6715 1 2 0 0 [4,5,6,7,9,8,0,2,1])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DL 7))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 10369 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4819 1 2 0 0 [4,5,6,9,7,0,2,1]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (BP 2 (DG 3 1) (DG 9 0)))) (DL 4)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (SB (SW 1679 1 0 0 0 [8,4,6,0,7,2,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6805 1 0 2 0 [4,5,6,0,2,1,3,7,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 10041 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6722 1 2 0 0 [4,5,6,7,9,8,0,2,1])) (DN (SW 6744 1 2 0 0 [4,5,6,7,9,8,0,2,1])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DN (SW 688 0 1 0 0 [0,1,2,5]))))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 10372 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4833 1 2 0 0 [4,5,6,9,7,0,2,1])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 9 0)))) (DL 4)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (SB (SW 1679 1 0 0 0 [8,4,6,0,7,2,3])) (DF 3) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10039 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 9 0)))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (SB (SW 1441 0 2 0 0 [4,1,3,5,7,8])) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6744 1 2 0 0 [4,5,6,7,9,8,0,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 869 1 0 0 0 [4,8,0,7,1])) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3)) (DF 9) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 10375 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4842 1 2 0 0 [4,5,6,9,7,0,2,1])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))))) (DL 4)) (DR 0)) (DL 0))) (DF 8) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 6806 1 0 2 0 [3,4,5,0,2,1,6,7,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6903 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 9 0)))) (DL 3)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 6) (DF 6) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [6,9,7,0,1])) (DN (SW 688 2 0 0 0 [6,9,7,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DN (SW 688 0 1 0 0 [0,1,2,4]))) (DL 6))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1889 1 0 0 0 [7,5,4,3,6,0,2,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 1677 2 0 0 0 [4,5,7,6,0,3,2])) (DF 4) (DF 4) (DF 2))
]
private theorem sl141_ok : checkNarSlice certNarTbl 10378 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10040 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 9 0)))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 6) (DF 6) (DF 5)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 1749 0 2 0 0 [0,3,1,4,5,7,8])) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10041 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6903 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4954 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 9 0)))) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3)) (SB (SW 1441 0 2 0 0 [4,1,3,5,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 10381 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [6,9,7,0,1])) (DN (SW 688 2 0 0 0 [6,9,7,1]))) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 78 1 0 0 0 [7,5,4])) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (SB (SW 1677 2 0 0 0 [4,5,7,6,0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4955 0 1 2 0 [0,1,2,4,5,6,7,9])) (DG 9 0)))) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 1749 0 2 0 0 [0,3,1,4,5,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5005 0 1 2 0 [0,1,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 607 1 0 0 0 [8,6,7,2])) (DF 3) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 3327 2 1 0 0 [9,8,7,4,3,1])) (DG 9 0))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl143_ok : checkNarSlice certNarTbl 10385 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10042 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 10043 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0))))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6904 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0))) (DG 5 0))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (DF 3) (SB (SW 1441 0 1 0 0 [7,1,2,8,6,5])) (DF 3) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10043 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1301 0 1 0 0 [0,7,1,4,8,6])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10044 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10045 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5))
]
private theorem sl144_ok : checkNarSlice certNarTbl 10389 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [6,9,7,0,1])) (DN (SW 688 2 0 0 0 [6,9,7,1]))) (DG 5 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1785 1 0 0 0 [7,5,4,6,0,2,1])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)) (DF 2) (SB (SW 1677 2 0 0 0 [4,5,7,6,0,3,2])) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4612 1 0 2 0 [4,3,5,2,1,7,9])) (DG 9 0))) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (SB (SW 1749 0 2 0 0 [0,3,1,4,5,7,8])) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 10045 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1301 0 2 0 0 [0,3,1,5,4,7])) (DG 8 0))) (DR 0)) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl145_ok : checkNarSlice certNarTbl 10393 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9854 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])) (DN (SW 883 1 2 0 0 [3,5,6,7,9]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6715 2 0 1 0 [7,9,8,0,2,1,3,6,5])) (DN (SW 688 1 2 0 0 [3,5,6,9]))) (DL 7))) (DL 3)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9887 1 2 0 0 [3,5,6,4,7,9,8,0,1,2]))) (DG 6 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 597 1 2 0 0 [3,5,6,7]))) (DL 7))) (DL 3)) (DR 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9934 1 0 2 0 [3,5,4,0,1,2,6,8,7,9]))) (DL 6)) (BS 2 (BP 2 (DG 2 1) (DN (SW 607 1 2 0 0 [3,5,6,8]))) (DL 6))) (DL 3)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2))
]
private theorem sl146_ok : checkNarSlice certNarTbl 10396 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3658 1 2 0 0 [3,6,7,9,8,1,2])) (DG 2 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 2776 1 0 2 0 [3,5,4,0,1,7])) (DG 2 1)) (DL 7))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9932 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0))) (BS 2 (DG 2 0) (BP 2 (DN (SW 10041 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9935 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])) (DG 9 0))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6903 1 0 2 0 [3,5,4,1,2,6,8,7,9])) (DG 9 0)))) (DL 3)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 9933 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4961 1 0 2 0 [3,5,4,6,0,1,7,8]))))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl147_ok : checkNarSlice certNarTbl 10399 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 9936 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2777 1 0 2 0 [3,5,4,6,8,7]))))) (DL 3)) (DR 0)) (DL 0))) (DF 8) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10047 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 6 0))) (DL 3)) (DR 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 10048 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 10049 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 10050 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2))
]
private theorem sl148_ok : checkNarSlice certNarTbl 10403 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10051 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DR 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9844 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 883 0 2 0 0 [0,1,3,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 9854 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DN (SW 883 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4812 2 1 0 0 [7,9,8,4,5,0,3,1])) (DN (SW 688 0 2 0 0 [0,1,3,9]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6715 2 1 0 0 [7,9,8,4,6,5,0,3,1])) (DN (SW 688 0 2 0 0 [0,1,3,9]))) (DL 7))) (DL 4))) (DL 0))) (SB (SW 88 1 0 0 0 [7,4,6])) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (SB (SW 88 0 0 0 0 [4,0,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 88 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 10408 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9845 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 3607 0 1 2 0 [0,1,2,3,4,6,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 883 0 1 0 0 [0,1,2,4,5])) (DN (SW 688 1 2 0 0 [4,5,6,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4815 1 2 0 0 [4,5,6,9,7,0,2,1])) (DN (SW 688 0 2 0 0 [0,1,3,9]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (BP 2 (DG 9 0) (DG 9 0)))) (DL 4))) (DL 0))) (SB (SW 1647 2 0 0 0 [4,6,7,5,0,3,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 88 0 0 0 0 [7,0,3])) (DF 9) (DF 9) (DF 9) (SB (SW 1676 0 1 0 0 [7,0,3,2,8,4,6])) (DF 9) (DF 9) (DF 9)) (SB (SW 1639 1 2 0 0 [0,2,3,4,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3607 0 1 2 0 [0,1,2,3,4,6,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 688 1 2 0 0 [4,5,6,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 688 0 2 0 0 [0,1,3,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1)))) (DL 4))) (DL 0))) (SB (SW 153 2 0 0 0 [4,6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 9)) (SB (SW 153 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 10410 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9846 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 9887 0 2 1 0 [0,1,3,2,7,9,8,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 597 0 2 0 0 [0,1,3,7]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 597 0 2 0 0 [0,1,3,7]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 80 1 0 0 0 [7,4,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 7) (DF 3) (DF 7)) (SB (SW 39 2 0 0 0 [6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 88 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9847 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 607 1 2 0 0 [4,5,7,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 607 0 2 0 0 [0,1,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 607 0 2 0 0 [0,1,7,8]))) (DL 7))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 7) (DF 3) (DF 7)) (SB (SW 39 2 0 0 0 [5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 39 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 10412 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9848 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 883 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4819 1 2 0 0 [4,5,6,9,7,0,2,1]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (BP 2 (DG 3 1) (DG 9 0)))) (DL 4))) (DL 0))) (SB (SW 1676 0 1 0 0 [7,0,3,2,8,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 9) (DF 3) (DF 9)) (SB (SW 78 2 0 0 0 [4,6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 78 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 9849 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2700 0 2 1 0 [0,3,2,7,8,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 597 0 2 0 0 [0,1,3,7]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (DL 7))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 533 1 0 0 0 [7,5,0,3])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 7) (DF 3) (DF 7)) (SB (SW 39 2 0 0 0 [6,7])) (DF 5) (DF 5) (DF 5) (SB (SW 131 2 0 0 0 [6,5,7])) (DF 5) (DF 5) (DF 5)) (SB (SW 1648 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl152_ok : checkNarSlice certNarTbl 10414 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9850 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3658 0 2 1 0 [0,3,7,9,8,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3703 1 0 2 0 [4,0,2,1,3,7,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 2776 0 1 2 0 [0,1,2,4,5,7])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 88 0 0 0 0 [4,0,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 88 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9851 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 883 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4823 1 2 0 0 [4,5,6,7,8,0,2,1])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DL 7))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 183 2 0 0 0 [4,5,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 183 2 0 0 0 [1,5,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 10416 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9852 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 883 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4950 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1)))) (DL 4))) (DL 0))) (SB (SW 1174 2 0 0 0 [4,7,5,0,3,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (SB (SW 1176 2 1 0 0 [1,7,0,2,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9853 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [7,9,8,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4948 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [7,9,8,5])) (DG 3 1)) (DL 7))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 88 0 0 0 0 [4,0,2])) (DF 5) (DF 5) (DF 5) (SB (SW 869 0 2 0 0 [4,0,5,6,7])) (DF 5) (DF 5) (DF 5)) (SB (SW 84 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 10418 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9865 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 9855 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9932 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6805 1 0 2 0 [4,5,6,0,2,1,3,7,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 10041 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DL 4))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 80 1 0 0 0 [7,4,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 7) (DF 7) (DF 3)) (SB (SW 88 0 0 0 0 [4,0,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 88 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl155_ok : checkNarSlice certNarTbl 10420 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9866 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 3609 0 1 2 0 [0,1,2,3,4,6,8]))) (BP 2 (DN (SW 9856 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9864 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 883 0 1 0 0 [0,1,2,4,5])) (DN (SW 883 0 1 0 0 [0,1,2,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6722 1 2 0 0 [4,5,6,7,9,8,0,2,1])) (DN (SW 6744 1 2 0 0 [4,5,6,7,9,8,0,2,1])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DN (SW 688 0 1 0 0 [0,1,2,5]))))) (DL 4))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 7) (DF 7) (DF 3)) (SB (SW 172 2 0 0 0 [4,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 172 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 10421 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9867 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 9857 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 883 0 1 0 0 [0,1,2,4,5])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4833 1 2 0 0 [4,5,6,9,7,0,2,1])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 9 0)))) (DL 4))) (DL 0))) (DF 9) (SB (SW 1676 0 1 0 0 [7,0,3,2,8,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 9) (DF 9) (DF 3)) (SB (SW 1454 0 2 0 0 [0,2,3,4,6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 1640 1 2 0 0 [0,2,3,4,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 10422 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9868 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 9858 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4826 0 1 2 0 [0,1,2,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10039 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 9 0)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 533 1 0 0 0 [7,5,0,3])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 7) (DF 7) (DF 3)) (SB (SW 88 0 0 0 0 [4,0,2])) (DF 5) (DF 5) (DF 5) (SB (SW 1698 0 2 0 0 [4,2,1,3,5,7,8])) (DF 5) (DF 5) (DF 5)) (SB (SW 1650 1 2 0 0 [0,2,3,4,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 10423 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3609 0 1 2 0 [0,1,2,3,4,6,8])) (DG 3 1)) (BP 2 (DN (SW 9864 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 883 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6744 1 2 0 0 [4,5,6,7,9,8,0,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1676 0 1 0 0 [0,7,1,2,4,8,5])) (DN (SW 869 0 1 0 0 [0,7,4,8,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 869 1 0 0 0 [4,8,0,7,1])) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (DL 4))) (DL 0)))) (DF 3)) (DF 9) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 10424 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3648 1 0 2 0 [4,5,1,3,7,8,9]))) (BP 2 (DG 3 1) (DN (SW 9859 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9933 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4882 1 0 2 0 [4,5,6,0,2,1,3,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4961 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 80 1 0 0 0 [7,4,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 8) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 88 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 888 0 2 0 0 [0,1,3,7,8]))) (BP 2 (DG 3 1) (DN (SW 9860 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 883 0 1 0 0 [0,1,2,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 924 0 2 0 0 [0,1,3,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))))) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 9) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 10425 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4599 2 0 1 0 [9,7,8,3,1,2,5]))) (BP 2 (DG 3 1) (DN (SW 9861 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 883 0 1 0 0 [0,1,2,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4842 1 2 0 0 [4,5,6,9,7,0,2,1])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))))) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3)) (DF 8) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4811 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DG 3 1) (DN (SW 9862 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 3620 0 1 2 0 [0,1,2,5,6,7,8]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6900 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 533 1 0 0 0 [7,5,0,3])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 8) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (SB (SW 1652 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 10427 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9869 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 51 2 0 0 0 [5,8])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9870 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 9863 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 883 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4845 1 2 0 0 [4,5,6,7,8,0,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 170 2 0 0 0 [4,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 170 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9871 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1)))) (DL 4))) (DL 0))) (SB (SW 51 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 10429 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9872 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 51 2 0 0 0 [5,8])) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9873 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 9934 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DL 6))) (DL 3))) (DL 0))) (SB (SW 39 2 0 0 0 [5,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 39 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (SB (SW 1774 1 0 0 0 [3,7,5,4,0,6,2])) (DF 5) (DF 6) (DF 5) (DF 6))
]
private theorem sl163_ok : checkNarSlice certNarTbl 10432 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9874 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 4268 2 0 1 0 [6,9,7,8,1,2,5])) (DG 5 1)) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DL 6))) (DL 3))) (DL 0))) (SB (SW 88 0 0 0 0 [3,0,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 88 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9877 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4814 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DN (SW 9875 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9935 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 6806 1 0 2 0 [3,4,5,0,2,1,6,7,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6903 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 9 0)))) (DL 3))) (DL 0))) (SB (SW 88 0 0 0 0 [3,0,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 88 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (SB (SW 1774 1 0 0 0 [3,7,5,4,0,6,2])) (DF 6) (DF 6) (DF 5))
]
private theorem sl164_ok : checkNarSlice certNarTbl 10434 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4813 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DG 5 1) (DN (SW 9876 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 9936 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 4883 1 0 2 0 [3,4,5,0,2,1,6,7])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2777 0 1 2 0 [0,1,2,6,7,8]))))) (DL 3))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1774 1 0 0 0 [3,7,5,4,0,6,2])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9878 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (DL 3))) (DL 0))) (SB (SW 51 2 0 0 0 [4,8])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 88 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl165_ok : checkNarSlice certNarTbl 10436 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6684 0 1 2 0 [0,1,2,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3029 2 0 1 0 [6,7,8,1,2,4]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DL 6))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 39 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (SB (SW 1774 1 0 0 0 [7,7,5,3,0,6,2])) (DF 5) (DF 6) (DF 5) (DF 6)) (SB (SW 39 2 0 0 0 [5,7])) (DF 4) (DF 4) (DF 4) (SB (SW 131 2 0 0 0 [5,4,7])) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9879 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [6,9,8,4])) (DG 5 1)) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DL 6))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 1649 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 88 0 0 0 0 [3,0,2])) (DF 4) (DF 4) (DF 4) (SB (SW 869 0 2 0 0 [3,0,4,5,7])) (DF 4) (DF 4) (DF 4))
]
private theorem sl166_ok : checkNarSlice certNarTbl 10438 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9882 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2699 0 1 2 0 [0,2,4,5,7,9]))) (BP 2 (DN (SW 9880 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4826 0 1 2 0 [0,1,2,4,5,6,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10040 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 9 0)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 1651 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (SB (SW 1774 1 0 0 0 [7,7,5,3,0,6,2])) (DF 6) (DF 6) (DF 5)) (SB (SW 88 0 0 0 0 [3,0,2])) (DF 4) (DF 4) (DF 4) (SB (SW 1895 0 2 0 0 [3,0,2,1,4,5,7,8])) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3648 0 1 2 0 [0,2,4,5,6,7,9]))) (BP 2 (DG 5 1) (DN (SW 9881 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 3620 0 1 2 0 [0,1,2,4,5,6,8]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 6901 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 688 0 1 0 0 [0,1,2,4]))))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1774 1 0 0 0 [7,7,5,3,0,6,2])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 8) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4))
]
private theorem sl167_ok : checkNarSlice certNarTbl 10440 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9883 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 179 2 0 0 0 [4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 51 2 0 0 0 [4,8])) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9884 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 607 0 1 0 0 [0,1,4,5]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9885 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 597 0 1 0 0 [0,1,2,4]))) (DG 6 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 131 1 0 0 0 [4,8,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 9)) (SB (SW 78 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 10442 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9886 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 6 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 163 2 0 0 0 [4,5,7])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 183 2 0 0 0 [1,5,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4871 0 1 2 0 [0,2,3,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2309 0 1 2 0 [0,1,2,5,7])) (DG 3 1)) (DG 6 0))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (SB (SW 869 0 2 0 0 [4,0,5,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 82 0 0 0 0 [4,0,1])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 78 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9888 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 607 0 1 0 0 [0,1,4,5])) (DG 9 0)))) (DL 4))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 6) (DF 7) (DF 3)) (DF 4) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [5,5,6,8])) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 10445 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9889 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 9897 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DN (SW 597 0 1 0 0 [0,1,2,4]))))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 169 2 0 0 0 [4,5,7])) (DR 4))) (DG 2 0)) (DL 0)))) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 6) (DF 7) (DF 3)) (SB (SW 172 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9890 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 9 0)))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DG 2 0)) (DL 0)))) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 6) (SB (SW 131 1 0 0 0 [4,8,6])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 9) (DF 3)) (SB (SW 1157 1 2 0 0 [0,2,4,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 10448 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9891 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4954 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 9 0)))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (DF 6) (DF 6) (DF 7) (DF 3)) (SB (SW 1698 0 2 0 0 [4,2,1,3,5,7,8])) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [5,5,6,8])) (DF 2) (DF 5) (DF 2) (DF 5)) (SB (SW 78 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9897 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1677 0 1 0 0 [0,7,1,2,8,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 597 0 1 0 0 [0,1,2,4]))) (DL 4))) (DL 0)))) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9892 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 607 0 1 0 0 [0,1,4,5]))))) (DL 4))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 10450 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9893 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 597 0 1 0 0 [0,1,2,4]))))) (DL 4))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9894 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 597 0 1 0 0 [0,1,2,4]))))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9895 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2773 0 1 2 0 [0,1,2,5,7,8]))))) (BP 1 (DG 2 1) (DG 5 0)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5)) (SB (SW 78 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 10453 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9896 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 203 2 0 0 0 [5,5,4,7])) (DG 3 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 170 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9898 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 1 0 0 [0,1,3,4]))) (DG 5 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 3)) (SB (SW 39 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9899 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 607 0 1 0 0 [0,1,3,4])) (DG 9 0)))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 2) (DF 3) (DF 2) (DF 3)) (SB (SW 39 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl173_ok : checkNarSlice certNarTbl 10456 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 9900 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 607 0 1 0 0 [0,1,3,4]))))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4267 2 0 1 0 [6,9,7,8,1,3,4])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (SB (SW 869 0 2 0 0 [3,0,4,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 82 0 0 0 0 [3,0,1])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 4) (DF 2) (DF 4)) (SB (SW 78 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9901 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4955 0 1 2 0 [0,1,2,4,5,6,7,9])) (DG 9 0)))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (SB (SW 78 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 1895 0 2 0 0 [3,0,2,1,4,5,7,8])) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 2) (DF 4) (DF 2) (DF 4))
]
private theorem sl174_ok : checkNarSlice certNarTbl 10459 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 9902 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2773 0 1 2 0 [0,1,2,4,6,8]))))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9905 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3747 0 2 1 0 [0,1,3,7,9,8,4])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 84 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9906 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4957 0 2 1 0 [0,1,3,2,7,9,8,5])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (SB (SW 84 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl175_ok : checkNarSlice certNarTbl 10462 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9914 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 9907 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3749 0 2 1 0 [0,1,3,7,9,4,5])) (DG 9 0))) (DG 2 1)) (DL 4))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 163 1 0 0 0 [7,4,6])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 183 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9915 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2689 0 2 1 0 [0,1,3,8,9,4]))) (BP 2 (DN (SW 9908 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4821 0 1 2 0 [0,1,2,3,4,5,6,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4959 0 1 2 0 [0,1,2,4,5,6,7,9])) (DN (SW 3748 0 1 2 0 [0,1,2,4,5,6,9])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 172 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 10465 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9916 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 4875 0 1 2 0 [0,2,3,4,5,6,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5005 0 1 2 0 [0,1,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DL 4))) (DL 0))) (DF 9) (SB (SW 869 0 1 0 0 [7,0,8,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 6) (DF 9) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 84 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9917 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 6793 0 1 2 0 [0,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6902 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 905 0 1 0 0 [0,3,2,7,5])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 1175 1 2 0 0 [0,3,4,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 10467 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2689 0 2 1 0 [0,1,3,8,9,4])) (DG 3 1)) (BP 2 (DN (SW 4821 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3748 0 1 2 0 [0,1,2,4,5,6,9])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 84 1 0 0 0 [8,4,5])) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2679 0 1 2 0 [0,1,2,3,4,9]))) (BP 2 (DG 3 1) (DN (SW 9909 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2779 0 2 1 0 [0,1,3,4,5,6])))) (DG 2 1)) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 163 1 0 0 0 [7,4,6])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 183 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 888 0 2 0 0 [0,1,3,7,8]))) (BP 2 (DG 3 1) (DN (SW 954 1 2 0 0 [4,4,5,6,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 954 1 2 0 0 [4,4,5,6,9])))) (DG 2 1)) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl178_ok : checkNarSlice certNarTbl 10469 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2679 0 1 2 0 [0,1,2,3,4,9]))) (BP 2 (DG 3 1) (DN (SW 954 1 2 0 0 [4,4,5,6,8])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 954 1 2 0 0 [4,4,5,6,8])))) (DG 2 1)) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [7,0,1])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3617 0 1 2 0 [0,1,2,3,5,7,9]))) (BP 2 (DG 3 1) (DN (SW 3655 0 1 2 0 [0,2,3,4,5,6,8])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2525 2 1 0 0 [7,8,5,4,1])))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 905 0 1 0 0 [0,3,2,7,5])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 538 1 2 0 0 [0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9918 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl179_ok : checkNarSlice certNarTbl 10472 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9919 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 9910 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2775 0 1 2 0 [0,1,2,4,5,6])) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 170 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9920 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9921 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl180_ok : checkNarSlice certNarTbl 10475 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9923 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0)) (DG 2 1)) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 39 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9924 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 183 1 0 0 0 [0,1,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9926 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4825 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DN (SW 9925 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4289 1 0 2 0 [3,4,5,1,6,7,9])) (DG 9 0))) (DG 2 1)) (DL 3))) (DL 0))) (DF 6) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 183 1 0 0 0 [0,1,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl181_ok : checkNarSlice certNarTbl 10478 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4824 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DG 5 1) (DN (SW 6711 0 1 2 0 [0,1,2,3,4,5,6,7,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 3139 1 0 2 0 [3,4,5,1,8,7])))) (DG 2 1)) (DL 3))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9927 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 179 2 0 0 0 [4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9929 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 537 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl182_ok : checkNarSlice certNarTbl 10481 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9930 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2703 0 1 2 0 [0,2,4,5,7,9]))) (BP 2 (DN (SW 6804 0 1 2 0 [0,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 3327 2 1 0 0 [9,8,7,4,3,1])) (DG 9 0))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (SB (SW 1416 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3660 0 1 2 0 [0,2,4,5,6,7,9]))) (BP 2 (DG 5 1) (DN (SW 3659 0 1 2 0 [0,2,3,4,5,7,8])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 3312 2 1 0 0 [9,8,7,4,3,1])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9931 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 179 2 0 0 0 [4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl183_ok : checkNarSlice certNarTbl 10484 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9996 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (BP 2 (DN (SW 3622 0 2 1 0 [0,1,3,2,7,9,8])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 2707 0 2 1 0 [0,3,2,7,9,8])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 9944 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 9937 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 9943 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10042 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 10043 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0)))))) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 169 1 0 0 0 [7,4,6])) (DG 6 0))) (DG 3 0)) (DL 0)))) (DF 6) (DF 7) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [5,5,6,8])) (DF 4) (DF 4) (DF 2)) (SB (SW 172 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 10487 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9997 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (BP 2 (DN (SW 4608 0 2 1 0 [1,3,2,9,8,6,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 574 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3697 0 2 1 0 [0,3,9,8,4,6,5])) (DN (SW 574 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 9938 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6904 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0))) (DG 5 0)))) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DG 2 0)) (DL 0)))) (DF 4) (DF 4) (DF 2)) (DF 6) (SB (SW 1698 0 1 0 0 [7,3,1,2,8,6,5])) (DF 3) (DF 3) (SB (SW 201 1 0 0 0 [8,8,4,5])) (DF 6) (DF 9) (DF 3)) (SB (SW 1823 1 2 0 0 [0,2,3,4,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl185_ok : checkNarSlice certNarTbl 10488 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 3 1)) (BP 2 (DG 6 1) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 6 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2707 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1)) (BP 2 (DN (SW 9943 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10043 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (BP 1 (DN (SW 1698 0 1 0 0 [0,1,3,2,4,5,6])) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1301 0 1 0 0 [0,7,1,4,8,6])) (DG 5 0)))) (DL 0)))) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 6) (DF 4) (DF 4) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3623 0 1 2 0 [0,1,2,3,4,6,9]))) (BP 2 (DG 3 1) (DN (SW 9939 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9958 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6905 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2778 0 2 1 0 [0,1,3,2,7,8]))))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 169 1 0 0 0 [7,4,6])) (DG 6 0))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 6) (DF 4) (DF 4) (DF 2)) (SB (SW 172 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl186_ok : checkNarSlice certNarTbl 10489 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 1 2 0 0 [4,5,6,9]))) (BP 2 (DG 3 1) (DN (SW 9940 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6906 0 1 2 0 [0,1,2,3,4,5,6,7,9])))) (DG 5 0)))) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 6) (DF 4) (DF 4) (DF 2)) (SB (SW 201 1 0 0 0 [8,8,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2705 0 1 2 0 [0,2,3,5,6,9]))) (BP 2 (DG 3 1) (DN (SW 9941 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6907 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,5])) (DG 5 0))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 8) (DF 2) (DF 2) (DF 6) (DF 5) (DF 5) (DF 2)) (SB (SW 1829 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl187_ok : checkNarSlice certNarTbl 10491 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9998 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 9945 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1)))))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,8])) (DF 4) (DF 4) (DF 2)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9999 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 9964 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 574 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 1 2 0 0 [4,5,6,9])) (DG 3 1)) (BP 2 (DN (SW 9942 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6908 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 203 2 0 0 0 [5,5,4,7])) (DG 3 1))) (DG 2 0)) (DL 0)))) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 170 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl188_ok : checkNarSlice certNarTbl 10493 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10000 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 1 2 0 0 [4,5,6,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10001 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3667 0 1 2 0 [0,2,3,5,6,7,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,8])) (DF 5) (DF 5) (DF 2)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl189_ok : checkNarSlice certNarTbl 10495 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DL 6))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9948 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 9976 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DL 6))))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 5 0))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 5) (DF 3) (DF 3) (DF 2)) (SB (SW 39 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10002 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 2689 0 1 2 0 [0,1,2,4,5,6])) (DG 5 1)) (DL 6))) (BP 1 (BS 2 (BP 2 (DN (SW 9949 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 4851 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 5 1)) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DL 6))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 82 0 0 0 0 [3,0,1])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 3) (DF 3) (DF 2)) (SB (SW 172 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl190_ok : checkNarSlice certNarTbl 10497 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10004 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 3696 0 1 2 0 [0,2,3,5,6,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2741 0 1 2 0 [0,2,5,6,8,9])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 9952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4832 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DN (SW 9950 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9977 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10044 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10045 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 5 0))) (DR 6)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 3) (DF 3) (DF 2)) (SB (SW 172 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl191_ok : checkNarSlice certNarTbl 10499 sl191 = true := rfl

theorem nar_part20_ok : ∀ i, 10000 ≤ i → i < 10500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 10261
  · 
    by_cases h1 : i < 10128
    · 
      by_cases h2 : i < 10071
      · 
        by_cases h3 : i < 10035
        · 
          by_cases h4 : i < 10020
          · 
            by_cases h5 : i < 10011
            · 
              by_cases h6 : i < 10004
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 10004; omega)
              · 
                by_cases h7 : i < 10008
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 10008; omega)
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 10011; omega)
            · 
              by_cases h8 : i < 10014
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 10014; omega)
              · 
                by_cases h9 : i < 10017
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 10017; omega)
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 10020; omega)
          · 
            by_cases h10 : i < 10028
            · 
              by_cases h11 : i < 10023
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 10023; omega)
              · 
                by_cases h12 : i < 10026
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 10026; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 10028; omega)
            · 
              by_cases h13 : i < 10029
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 10029; omega)
              · 
                by_cases h14 : i < 10031
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 10031; omega)
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 10035; omega)
        · 
          by_cases h15 : i < 10053
          · 
            by_cases h16 : i < 10044
            · 
              by_cases h17 : i < 10038
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 10038; omega)
              · 
                by_cases h18 : i < 10041
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 10041; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 10044; omega)
            · 
              by_cases h19 : i < 10047
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 10047; omega)
              · 
                by_cases h20 : i < 10051
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 10051; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 10053; omega)
          · 
            by_cases h21 : i < 10062
            · 
              by_cases h22 : i < 10056
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 10056; omega)
              · 
                by_cases h23 : i < 10059
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 10059; omega)
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 10062; omega)
            · 
              by_cases h24 : i < 10065
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 10065; omega)
              · 
                by_cases h25 : i < 10068
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 10068; omega)
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 10071; omega)
      · 
        by_cases h26 : i < 10103
        · 
          by_cases h27 : i < 10089
          · 
            by_cases h28 : i < 10080
            · 
              by_cases h29 : i < 10074
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 10074; omega)
              · 
                by_cases h30 : i < 10077
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 10077; omega)
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 10080; omega)
            · 
              by_cases h31 : i < 10083
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 10083; omega)
              · 
                by_cases h32 : i < 10086
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 10086; omega)
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 10089; omega)
          · 
            by_cases h33 : i < 10099
            · 
              by_cases h34 : i < 10092
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 10092; omega)
              · 
                by_cases h35 : i < 10095
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 10095; omega)
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 10099; omega)
            · 
              by_cases h36 : i < 10101
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 10101; omega)
              · 
                by_cases h37 : i < 10102
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 10102; omega)
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 10103; omega)
        · 
          by_cases h38 : i < 10114
          · 
            by_cases h39 : i < 10108
            · 
              by_cases h40 : i < 10104
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 10104; omega)
              · 
                by_cases h41 : i < 10106
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 10106; omega)
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 10108; omega)
            · 
              by_cases h42 : i < 10110
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 10110; omega)
              · 
                by_cases h43 : i < 10112
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 10112; omega)
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 10114; omega)
          · 
            by_cases h44 : i < 10121
            · 
              by_cases h45 : i < 10116
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 10116; omega)
              · 
                by_cases h46 : i < 10118
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 10118; omega)
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 10121; omega)
            · 
              by_cases h47 : i < 10123
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 10123; omega)
              · 
                by_cases h48 : i < 10126
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 10126; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 10128; omega)
    · 
      by_cases h49 : i < 10210
      · 
        by_cases h50 : i < 10170
        · 
          by_cases h51 : i < 10148
          · 
            by_cases h52 : i < 10136
            · 
              by_cases h53 : i < 10130
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 10130; omega)
              · 
                by_cases h54 : i < 10133
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 10133; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 10136; omega)
            · 
              by_cases h55 : i < 10139
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 10139; omega)
              · 
                by_cases h56 : i < 10143
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 10143; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 10148; omega)
          · 
            by_cases h57 : i < 10160
            · 
              by_cases h58 : i < 10152
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 10152; omega)
              · 
                by_cases h59 : i < 10156
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 10156; omega)
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 10160; omega)
            · 
              by_cases h60 : i < 10164
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 10164; omega)
              · 
                by_cases h61 : i < 10167
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 10167; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 10170; omega)
        · 
          by_cases h62 : i < 10193
          · 
            by_cases h63 : i < 10181
            · 
              by_cases h64 : i < 10174
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 10174; omega)
              · 
                by_cases h65 : i < 10177
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 10177; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 10181; omega)
            · 
              by_cases h66 : i < 10185
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 10185; omega)
              · 
                by_cases h67 : i < 10189
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 10189; omega)
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 10193; omega)
          · 
            by_cases h68 : i < 10200
            · 
              by_cases h69 : i < 10195
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 10195; omega)
              · 
                by_cases h70 : i < 10197
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 10197; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 10200; omega)
            · 
              by_cases h71 : i < 10203
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 10203; omega)
              · 
                by_cases h72 : i < 10206
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 10206; omega)
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 10210; omega)
      · 
        by_cases h73 : i < 10236
        · 
          by_cases h74 : i < 10222
          · 
            by_cases h75 : i < 10216
            · 
              by_cases h76 : i < 10212
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 10212; omega)
              · 
                by_cases h77 : i < 10214
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 10214; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 10216; omega)
            · 
              by_cases h78 : i < 10218
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 10218; omega)
              · 
                by_cases h79 : i < 10220
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 10220; omega)
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 10222; omega)
          · 
            by_cases h80 : i < 10229
            · 
              by_cases h81 : i < 10224
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 10224; omega)
              · 
                by_cases h82 : i < 10227
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 10227; omega)
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 10229; omega)
            · 
              by_cases h83 : i < 10232
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 10232; omega)
              · 
                by_cases h84 : i < 10234
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 10234; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 10236; omega)
        · 
          by_cases h85 : i < 10251
          · 
            by_cases h86 : i < 10242
            · 
              by_cases h87 : i < 10238
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 10238; omega)
              · 
                by_cases h88 : i < 10240
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 10240; omega)
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 10242; omega)
            · 
              by_cases h89 : i < 10244
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 10244; omega)
              · 
                by_cases h90 : i < 10248
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 10248; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 10251; omega)
          · 
            by_cases h91 : i < 10255
            · 
              by_cases h92 : i < 10253
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 10253; omega)
              · 
                by_cases h93 : i < 10254
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 10254; omega)
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 10255; omega)
            · 
              by_cases h94 : i < 10257
              · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 10257; omega)
              · 
                by_cases h95 : i < 10259
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 10259; omega)
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 10261; omega)
  · 
    by_cases h96 : i < 10389
    · 
      by_cases h97 : i < 10313
      · 
        by_cases h98 : i < 10281
        · 
          by_cases h99 : i < 10268
          · 
            by_cases h100 : i < 10265
            · 
              by_cases h101 : i < 10263
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 10263; omega)
              · 
                by_cases h102 : i < 10264
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 10264; omega)
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 10265; omega)
            · 
              by_cases h103 : i < 10266
              · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 10266; omega)
              · 
                by_cases h104 : i < 10267
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 10267; omega)
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 10268; omega)
          · 
            by_cases h105 : i < 10274
            · 
              by_cases h106 : i < 10270
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 10270; omega)
              · 
                by_cases h107 : i < 10272
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 10272; omega)
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 10274; omega)
            · 
              by_cases h108 : i < 10276
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 10276; omega)
              · 
                by_cases h109 : i < 10279
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 10279; omega)
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 10281; omega)
        · 
          by_cases h110 : i < 10296
          · 
            by_cases h111 : i < 10287
            · 
              by_cases h112 : i < 10282
              · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 10282; omega)
              · 
                by_cases h113 : i < 10285
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 10285; omega)
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 10287; omega)
            · 
              by_cases h114 : i < 10290
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 10290; omega)
              · 
                by_cases h115 : i < 10293
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 10293; omega)
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 10296; omega)
          · 
            by_cases h116 : i < 10304
            · 
              by_cases h117 : i < 10298
              · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 10298; omega)
              · 
                by_cases h118 : i < 10301
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 10301; omega)
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 10304; omega)
            · 
              by_cases h119 : i < 10307
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 10307; omega)
              · 
                by_cases h120 : i < 10310
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 10310; omega)
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 10313; omega)
      · 
        by_cases h121 : i < 10351
        · 
          by_cases h122 : i < 10331
          · 
            by_cases h123 : i < 10320
            · 
              by_cases h124 : i < 10316
              · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 10316; omega)
              · 
                by_cases h125 : i < 10318
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 10318; omega)
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 10320; omega)
            · 
              by_cases h126 : i < 10323
              · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 10323; omega)
              · 
                by_cases h127 : i < 10327
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 10327; omega)
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 10331; omega)
          · 
            by_cases h128 : i < 10343
            · 
              by_cases h129 : i < 10335
              · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 10335; omega)
              · 
                by_cases h130 : i < 10339
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 10339; omega)
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 10343; omega)
            · 
              by_cases h131 : i < 10345
              · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 10345; omega)
              · 
                by_cases h132 : i < 10348
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 10348; omega)
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 10351; omega)
        · 
          by_cases h133 : i < 10369
          · 
            by_cases h134 : i < 10361
            · 
              by_cases h135 : i < 10354
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 10354; omega)
              · 
                by_cases h136 : i < 10357
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 10357; omega)
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 10361; omega)
            · 
              by_cases h137 : i < 10364
              · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 10364; omega)
              · 
                by_cases h138 : i < 10367
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 10367; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 10369; omega)
          · 
            by_cases h139 : i < 10378
            · 
              by_cases h140 : i < 10372
              · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 10372; omega)
              · 
                by_cases h141 : i < 10375
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 10375; omega)
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 10378; omega)
            · 
              by_cases h142 : i < 10381
              · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 10381; omega)
              · 
                by_cases h143 : i < 10385
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 10385; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 10389; omega)
    · 
      by_cases h144 : i < 10442
      · 
        by_cases h145 : i < 10421
        · 
          by_cases h146 : i < 10410
          · 
            by_cases h147 : i < 10399
            · 
              by_cases h148 : i < 10393
              · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 10393; omega)
              · 
                by_cases h149 : i < 10396
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 10396; omega)
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 10399; omega)
            · 
              by_cases h150 : i < 10403
              · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 10403; omega)
              · 
                by_cases h151 : i < 10408
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 10408; omega)
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 10410; omega)
          · 
            by_cases h152 : i < 10416
            · 
              by_cases h153 : i < 10412
              · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 10412; omega)
              · 
                by_cases h154 : i < 10414
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 10414; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 10416; omega)
            · 
              by_cases h155 : i < 10418
              · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 10418; omega)
              · 
                by_cases h156 : i < 10420
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 10420; omega)
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 10421; omega)
        · 
          by_cases h157 : i < 10429
          · 
            by_cases h158 : i < 10424
            · 
              by_cases h159 : i < 10422
              · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 10422; omega)
              · 
                by_cases h160 : i < 10423
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 10423; omega)
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 10424; omega)
            · 
              by_cases h161 : i < 10425
              · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 10425; omega)
              · 
                by_cases h162 : i < 10427
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 10427; omega)
                · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 10429; omega)
          · 
            by_cases h163 : i < 10436
            · 
              by_cases h164 : i < 10432
              · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 10432; omega)
              · 
                by_cases h165 : i < 10434
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 10434; omega)
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 10436; omega)
            · 
              by_cases h166 : i < 10438
              · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 10438; omega)
              · 
                by_cases h167 : i < 10440
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 10440; omega)
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 10442; omega)
      · 
        by_cases h168 : i < 10475
        · 
          by_cases h169 : i < 10459
          · 
            by_cases h170 : i < 10450
            · 
              by_cases h171 : i < 10445
              · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 10445; omega)
              · 
                by_cases h172 : i < 10448
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 10448; omega)
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 10450; omega)
            · 
              by_cases h173 : i < 10453
              · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 10453; omega)
              · 
                by_cases h174 : i < 10456
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 10456; omega)
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 10459; omega)
          · 
            by_cases h175 : i < 10467
            · 
              by_cases h176 : i < 10462
              · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 10462; omega)
              · 
                by_cases h177 : i < 10465
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 10465; omega)
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 10467; omega)
            · 
              by_cases h178 : i < 10469
              · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 10469; omega)
              · 
                by_cases h179 : i < 10472
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 10472; omega)
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 10475; omega)
        · 
          by_cases h180 : i < 10489
          · 
            by_cases h181 : i < 10484
            · 
              by_cases h182 : i < 10478
              · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 10478; omega)
              · 
                by_cases h183 : i < 10481
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 10481; omega)
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 10484; omega)
            · 
              by_cases h184 : i < 10487
              · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 10487; omega)
              · 
                by_cases h185 : i < 10488
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 10488; omega)
                · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 10489; omega)
          · 
            by_cases h186 : i < 10495
            · 
              by_cases h187 : i < 10491
              · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 10491; omega)
              · 
                by_cases h188 : i < 10493
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 10493; omega)
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 10495; omega)
            · 
              by_cases h189 : i < 10497
              · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 10497; omega)
              · 
                by_cases h190 : i < 10499
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 10499; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 10500; omega)

end NarP20

end XYXAvoid
