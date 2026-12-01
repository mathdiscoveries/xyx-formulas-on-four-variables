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
# Shared Narayana Library Verification Part 11 (states 5500..5999)
-/

@[expose] public section

namespace XYXAvoid

section NarP11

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4716 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,3])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4719 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 837 0 1 0 0 [0,3,2,4,5])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4715 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,6])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4717 0 2 1 0 [0,1,3,2,6,7,5,4])) (DG 3 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,3])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 5500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4723 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,3])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4726 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 537 0 1 0 0 [0,3,2,5])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 483 2 0 0 0 [7,5,1])) (DG 6 0)) (DG 3 0)) (DR 4)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4710 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 5 0))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 3 0 0 0 0 [0,6]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 5504 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4711 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1)) (DG 4 0))) (DL 3)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 3 0 0 0 0 [0,5]))) (DL 3)) (DR 0)) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4721 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DL 6)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 3 2 0 0 0 [4,3])) (DR 3)) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4727 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 54 1 0 0 0 [3,5])))) (DR 0)) (DL 0)))) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7])))))) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1778 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1))
]
private theorem sl2_ok : checkNarSlice certNarTbl 5508 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 336 2 0 0 0 [5,7,6]))) (DG 4 0))) (DL 2)) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 462 1 0 0 0 [3,2,1])) (DN (SW 462 1 0 0 0 [3,2,1]))))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 858 1 2 0 0 [0,2,4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4754 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (BP 2 (DG 7 0) (DG 5 1))) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 84 0 0 0 0 [0,2,1])) (DR 3)) (BP 2 (DG 4 0) (DR 3))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 7) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4753 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (BP 2 (DG 7 0) (DG 5 1))) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 7) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [2,6])) (DG 1 1)) (DL 2)) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 84 0 0 0 0 [0,2,1])) (DR 3)) (BP 2 (DG 4 0) (DR 3))) (DR 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 5512 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4755 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DL 6)) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [2,6])) (DG 1 1)) (DL 2)) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,3])) (DR 3)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 336 2 0 0 0 [5,7,6]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 336 2 0 0 0 [5,7,6]))) (DL 5)))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 169 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 2) (SB (SW 131 2 0 0 0 [3,4,6])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,6,5]))) (DF 0) (DF 0) (SB (SW 1389 1 2 0 0 [0,2,3,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [4,3,5])))
]
private theorem sl4_ok : checkNarSlice certNarTbl 5516 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DL 5) (BP 2 (DN (SW 1090 1 2 0 0 [2,3,4,5,6])) (DR 5)))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 1780 1 2 0 0 [0,1,3,4,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 4) (DF 5) (DF 4) (SB (SW 105 1 0 0 0 [2,5,4])) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 201 2 0 0 0 [3,3,2,4]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4653 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 2619 0 1 2 0 [0,1,2,3,5,6]))) (DG 2 0)) (BS 2 (DG 3 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 597 0 2 0 0 [0,1,3,6]))) (DG 5 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,4]))) (DL 6))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 131 2 0 0 0 [5,4,6])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4961 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 5519 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,7,6,0,1])) (DN (SW 688 2 0 0 0 [5,7,6,1]))) (DL 5)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (SB (SW 38 1 0 0 0 [3,4])) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 2777 0 1 2 0 [0,1,2,5,6,7])))) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 597 0 1 0 0 [0,1,2,4]))) (DG 5 0))) (DL 4)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 131 1 0 0 0 [4,6,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 7 0)))) (DL 4)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (SB (SW 131 1 0 0 0 [4,6,5])) (DF 3) (DF 3) (DF 3) (DF 5) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 922 0 1 0 0 [0,1,2,3,4])) (DG 7 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 5523 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3747 0 1 2 0 [0,1,2,4,5,6,7])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4957 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3748 0 1 2 0 [0,1,2,4,5,6,7])) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 1 0 0 0 [7,4,5])) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4958 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2775 0 1 2 0 [0,1,2,4,5,6])) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 3139 1 0 2 0 [3,4,5,1,7,6])))) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 5528 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2778 0 2 1 0 [0,1,3,2,6,7])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 55 2 0 0 0 [5,6])))) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 2310 0 2 1 0 [0,1,5,6,7])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 55 2 0 0 0 [4,6])))) (DR 0)) (DL 0)))) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4963 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4597 1 0 2 0 [4,3,5,2,1,7,6])))))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,7,6,0,1])) (DN (SW 688 2 0 0 0 [5,7,6,1]))) (DG 4 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 5534 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 4965 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2767 0 1 2 0 [0,1,2,3,5,7]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 30 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 30 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [3,5,1,2,7,6])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 13 0 0 0 0 [0,6])) (DG 4 0)) (DL 7)) (DR 0)) (DL 0)))) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 13 0 0 0 0 [0,3])) (DR 4)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4280 1 0 2 0 [3,5,4,1,2,6,7])) (DG 7 0))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 5539 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 267 0 2 0 0 [0,2,7])) (DN (SW 2171 1 2 0 0 [3,5,4,6]))) (DG 2 0)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (SB (SW 47 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 5) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2686 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2556 0 2 1 0 [1,3,2,7,4]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2556 2 1 0 0 [7,6,5,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2557 2 0 1 0 [7,5,6,1,4]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 0 0 0 0 [0,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 3620 0 1 2 0 [0,1,2,3,4,5,7])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 688 0 1 0 0 [0,1,2,3])))) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 574 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (SB (SW 54 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 5543 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 574 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 54 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3027 2 0 1 0 [5,6,7,1,2,3]))) (DG 4 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 607 0 2 0 0 [0,1,5,6]))) (DG 4 0)) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 82 0 0 0 0 [5,0,1])) (DG 2 1)) (DG 2 0)) (DR 5)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 39 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2319 0 1 2 0 [0,1,2,3,5])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 181 0 0 0 0 [6,6,0,1])) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 181 0 0 0 0 [4,4,0,1])) (DF 2) (DF 5) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 574 0 1 0 0 [0,1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (SB (SW 54 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 5547 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,2,6])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 469 1 0 0 0 [6,5,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 251 0 1 0 0 [0,2,5])) (DG 6 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 469 1 0 0 0 [5,4,1])) (DG 6 0))) (DG 2 1)))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,2,5])) (DG 6 0)) (DG 6 1)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 469 1 0 0 0 [5,4,1])) (DG 6 0)) (DG 6 1)) (DG 2 1)))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 5551 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2685 0 1 2 0 [0,1,2,3,4,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3625 0 2 1 0 [0,1,3,2,7,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 583 1 0 0 0 [4,5,0,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 926 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,3,5])) (DN (SW 885 0 1 0 0 [0,1,2,3,5]))) (DL 6)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,2,3,5])) (DN (SW 583 0 1 0 0 [0,2,3,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 583 1 0 0 0 [3,4,0,1])) (DN (SW 583 1 0 0 0 [3,4,0,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 583 2 0 0 0 [6,7,0,1])) (DN (SW 926 0 1 0 0 [0,1,2,3,4]))) (DL 6))) (DG 2 0))) (DL 0))) (SB (SW 1686 0 1 0 0 [6,0,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 5554 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2699 0 1 2 0 [0,1,2,3,5,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 3 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 7 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 3 1)))) (BP 1 (DG 2 0) (DG 2 0)))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [2,6])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 7) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4893 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2833 0 1 2 0 [0,1,2,3,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1223 2 0 0 0 [5,6,4,0,3,1]))) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5022 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0)) (DL 6)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (DL 6)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1332 0 2 0 0 [0,3,1,5,4,6])) (DG 6 0)) (DL 5)) (BS 2 (DG 6 1) (DL 5))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (DL 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl14_ok : checkNarSlice certNarTbl 5556 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5023 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DL 5)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1333 0 2 0 0 [0,3,1,4,5,6])) (DG 5 0)) (DL 4)) (BS 2 (DG 5 1) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (DL 0))))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 452 0 1 0 0 [1,2,4]))) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 5) (DF 7) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 1223 1 0 0 0 [6,3,5,0,2,1]))) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5027 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1721 0 2 0 0 [0,3,1,2,5,4,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (SB (SW 161 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 5560 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [4,0,4,1,2])) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5])) (DG 7 0))) (DR 3))) (DR 0)))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3))) (DR 0))))) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 209 0 0 0 0 [3,0,3,1,2])) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,1,0,3,2])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 724 2 0 0 0 [4,7,5,1])) (DR 4)) (DL 4)) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 701 1 0 0 0 [2,4,3,1]))) (DG 5 0))) (DL 2)) (DR 0)))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 0 1 0 0 0 [0,1])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1))
]
private theorem sl16_ok : checkNarSlice certNarTbl 5564 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 1091 1 2 0 0 [2,3,4,5,7])))))) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (DL 4) (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5])))))))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 1091 1 2 0 0 [2,3,4,5,7]))) (DG 4 0)))) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5]))) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DN (SW 49 1 0 0 0 [2,4])))) (DR 0)) (DL 5))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1091 1 2 0 0 [2,3,4,5,7])) (DR 5)) (DG 4 0)))) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4)) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DN (SW 49 1 0 0 0 [2,4])))) (DR 0)) (DL 5))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1))
]
private theorem sl17_ok : checkNarSlice certNarTbl 5568 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 2 0 0 [2,4,7])) (DG 4 1)) (DG 4 0)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 383 2 0 0 0 [5,7,6])) (DG 4 1)) (DG 4 0)) (DG 3 0))) (BS 1 (DG 3 1) (DG 3 1))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 2 0 0 [2,4,7])) (DG 4 1)) (DG 4 0)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 307 0 1 0 0 [0,2,3])) (DG 4 1)) (DG 4 0)) (DG 3 0))) (DG 1 0)))) (DF 3) (DF 6) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 168 2 0 0 0 [3,5,4])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 99 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 2 0 0 [3,4,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 392 1 2 0 0 [3,4,7])) (DG 4 1)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 2 0 0 0 [5,6,1])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 392 1 2 0 0 [3,4,7])) (DG 4 1)) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 5) (DF 5) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 4) (DF 5) (DF 4) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5471 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 6 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl18_ok : checkNarSlice certNarTbl 5571 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5472 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 6 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5471 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5472 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3381 0 2 1 0 [2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (SB (SW 286 2 0 0 0 [4,7,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl19_ok : checkNarSlice certNarTbl 5574 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3522 0 2 1 0 [0,2,1,5,7,6,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 694 1 2 0 0 [2,3,4,7])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 694 1 2 0 0 [2,3,4,7])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 461 2 1 0 0 [7,6,3]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 461 2 1 0 0 [7,6,3]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 7) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 4139 2 0 1 0 [4,7,5,6,0,1,2]))) (DG 3 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 4) (DN (SW 4131 2 0 1 0 [4,7,5,6,0,1,2]))) (DG 3 0)))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))
]
private theorem sl20_ok : checkNarSlice certNarTbl 5579 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5471 1 0 2 0 [1,3,2,4,0,5,7,6]))))) (DL 1)) (BS 1 (BP 1 (DR 1) (BS 2 (DG 4 0) (DG 6 1))) (DL 1))) (BP 0 (BS 1 (BP 1 (DR 1) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (DR 1) (DG 2 0)) (DL 1))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1428 0 1 0 0 [0,1,2,4,5,6]))))))))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1428 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1428 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (SB (SW 1804 0 2 0 0 [0,2,1,3,4,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1428 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 4143 2 0 1 0 [5,6,7,1,2,3,4]))) (DG 4 0))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 5584 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2431 0 2 1 0 [0,2,6,7,3])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 954 1 0 0 0 [3,3,5,4,1])) (DG 7 0))) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 201 2 0 0 0 [1,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3213 1 2 0 0 [3,5,4,6,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3432 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1))) (DG 1 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,3,4,1])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 356 0 1 0 0 [0,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 356 0 2 0 0 [0,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 2574 2 0 1 0 [7,5,6,1,4]))) (DG 5 1))))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (SB (SW 163 0 0 0 0 [0,5,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 5589 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 714 0 1 0 0 [0,1,2,3])) (DG 7 0)))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 5) (SB (SW 91 1 0 0 0 [3,6,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (SB (SW 163 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 858 0 2 0 0 [0,2,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 3083 0 1 2 0 [0,1,2,3,4,5])) (DR 5))) (DG 3 0)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))))) (DF 4) (SB (SW 163 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (SB (SW 49 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (SB (SW 49 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 3084 0 1 2 0 [0,1,2,3,4,5])))) (DG 3 0)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 3 0)))))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4197 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 2 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 5592 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5554 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 2 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 695 0 1 0 0 [0,1,2,4]))) (DL 6)) (DG 2 1)))) (DL 0))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 163 2 0 0 0 [3,4,5])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3558 1 0 2 0 [4,5,6,0,2,1,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 701 0 1 0 0 [0,1,2,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (SB (SW 198 0 0 0 0 [4,0,0,1])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 22 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3559 1 0 2 0 [4,5,6,0,2,1,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 701 0 1 0 0 [0,1,2,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (SB (SW 198 0 0 0 0 [4,0,0,1])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 22 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 5596 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4773 1 0 2 0 [4,5,0,2,1,3,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 701 0 1 0 0 [0,1,2,5]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (SB (SW 198 0 0 0 0 [4,0,0,1])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 22 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4774 1 0 2 0 [4,5,0,2,1,3,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 701 0 1 0 0 [0,1,2,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (SB (SW 198 0 0 0 0 [4,0,0,1])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 22 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4768 1 0 2 0 [4,5,0,2,1,3,6,7]))) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 1075 0 2 0 0 [0,2,1,3,4])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4136 0 2 1 0 [0,1,3,2,6,7,5])))) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 57 2 0 0 0 [4,5])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 5600 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5472 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 6 1)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5471 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5472 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4134 0 2 1 0 [0,1,3,2,6,7,5])) (DG 5 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (SB (SW 30 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4134 0 2 1 0 [0,1,3,2,6,7,5]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (SB (SW 22 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 5604 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4133 0 2 1 0 [0,1,3,2,5,7,6]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 1075 0 2 0 0 [0,2,1,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 700 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 22 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 700 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 22 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5472 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 336 0 2 0 0 [0,1,3])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (SB (SW 91 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 5609 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1036 2 0 0 0 [6,7,0,3,1])) (DN (SW 3005 0 1 2 0 [0,1,2,3,4,5])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DN (SW 336 0 1 0 0 [0,1,2]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 71 2 0 0 0 [5,4,6])) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 49 2 0 0 0 [4,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1042 0 2 0 0 [0,1,5,6,7])) (DN (SW 703 0 2 0 0 [0,1,5,6])))) (BS 2 (DG 4 0) (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DN (SW 336 0 1 0 0 [0,1,2]))))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 71 2 0 0 0 [4,3,6])) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 49 2 0 0 0 [3,6]))) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 703 0 2 0 0 [0,1,5,6])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 4 1)))) (DG 2 0))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 91 0 0 0 0 [5,0,1])) (DF 4)) (DF 7) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 5614 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 408 2 1 0 0 [5,7,4])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1036 2 0 0 0 [6,7,0,3,1])) (DN (SW 3006 0 1 2 0 [0,1,2,3,4,5]))))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5469 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (SB (SW 131 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 1042 0 2 0 0 [0,1,5,6,7])) (DN (SW 703 0 2 0 0 [0,1,5,6]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 5617 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1036 1 0 0 0 [4,5,0,2,1])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2410 0 1 2 0 [0,1,2,6,7]))))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1036 1 0 0 0 [4,5,0,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 2166 0 2 1 0 [0,1,3,7])) (DG 3 1)))))) (DL 0))) (DF 3) (SB (SW 131 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 782 1 0 0 0 [4,3,2,1])) (DN (SW 782 1 0 0 0 [4,3,2,1])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 463 0 1 0 0 [1,2,3])) (DN (SW 463 0 1 0 0 [1,2,3]))))))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 7) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 782 1 0 0 0 [4,3,2,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 463 0 1 0 0 [1,2,3])) (DG 5 1)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 91 0 0 0 0 [6,0,1])) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 5622 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 4137 0 1 2 0 [0,1,2,4,5,6,7])) (DN (SW 2166 0 1 2 0 [0,1,2,4])))) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 131 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3552 1 0 2 0 [3,5,4,6,0,2,7]))) (DG 2 0)) (DG 5 0)))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 5) (DF 1) (DF 1) (DF 3) (DF 3) (SB (SW 22 0 0 0 0 [3,0])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [3,5,1,2,7,6]))))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3381 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 22 0 0 0 0 [3,0])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4144 0 2 1 0 [0,2,1,6,7,4,5]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 22 0 0 0 0 [3,0])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl31_ok : checkNarSlice certNarTbl 5626 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5488 0 2 1 0 [0,2,1,6,7,3,5,4]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (SB (SW 22 0 0 0 0 [3,0])) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4143 0 2 1 0 [0,2,1,7,6,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3416 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 782 2 1 0 0 [7,6,4,3])) (DN (SW 463 1 2 0 0 [3,4,6]))))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5486 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 797 0 1 0 0 [0,6,2,1,7]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 5631 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5505 0 1 2 0 [0,1,2,3,4,5,6,7]))))) (DG 2 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4592 0 1 2 0 [1,2,3,4,5,6,7])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 5510 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2267 1 2 0 0 [3,5,7,0,1]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 1468 0 1 0 0 [0,6,2,1,3,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 630 0 2 0 0 [3,0,2,4])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2267 1 2 0 0 [3,5,7,0,1]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 1472 0 1 0 0 [0,6,2,1,3,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 970 0 2 0 0 [3,0,2,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 5636 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 7 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 3 1)))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 2) (DF 1) (DF 6) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5512 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 163 1 0 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5513 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 858 1 2 0 0 [0,2,4,6,5])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5517 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 3044 0 1 2 0 [0,1,4,5,6,7])) (DG 4 1)) (DL 5))))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 5641 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4158 0 1 2 0 [0,1,3,4,5,6,7])) (DG 4 1)) (DG 4 0)) (DG 3 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 3 1)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 131 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3122 2 0 1 0 [5,7,6,1,2,3])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 203 1 0 0 0 [1,1,0,2])) (DG 3 1)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4160 0 2 1 0 [0,1,3,2,6,7,4]))))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3])) (DG 5 0)) (DL 4)) (DG 3 0)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5))
]
private theorem sl35_ok : checkNarSlice certNarTbl 5645 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3]))) (DL 4)) (DG 3 0)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 5571 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3])) (DG 5 0)) (DL 4))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DR 4) (DN (SW 5492 0 2 1 0 [0,1,4,5,7,6,2,3]))) (DL 4))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (BP 2 (DR 4) (DN (SW 5493 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DL 4))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4618 0 2 1 0 [1,3,2,7,6,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 5650 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4219 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1084 0 1 0 0 [5,0,1,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4220 0 2 1 0 [0,1,3,2,5,7,4])) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 732 0 2 0 0 [0,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1476 0 1 0 0 [5,0,1,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5573 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1469 0 2 0 0 [4,0,1,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4221 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1470 0 2 0 0 [4,0,1,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4222 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1471 0 2 0 0 [4,0,1,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 5656 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5576 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1082 0 2 0 0 [4,0,1,3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4223 0 1 2 0 [0,1,2,3,4,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1081 0 2 0 0 [4,0,1,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4224 0 1 2 0 [0,1,2,3,4,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1082 0 2 0 0 [4,0,1,3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4234 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5577 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 5661 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4230 0 2 1 0 [0,1,3,2,7,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4230 0 2 1 0 [0,1,3,2,6,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3637 0 2 1 0 [0,1,3,2,4,6,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3637 0 2 1 0 [0,1,3,2,4,6,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3689 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 46 2 0 0 0 [4,7]))) (DG 2 0))) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl39_ok : checkNarSlice certNarTbl 5666 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5578 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 286 2 0 0 0 [4,7,3])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 5583 0 1 2 0 [0,1,2,3,4,5,6,7])) (DR 4)) (DG 3 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1448 2 0 0 0 [2,3,6,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5581 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1)) (DG 5 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4275 2 0 1 0 [4,7,5,6,1,2,3])) (DG 3 1)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5580 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl40_ok : checkNarSlice certNarTbl 5671 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DG 7 0))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 5582 2 0 1 0 [6,7,0,1,2,5,3,4])))) (DR 2)) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 5584 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1))) (DR 1)) (DL 1))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1))))) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 4) (SB (SW 1447 1 0 0 0 [6,1,3,2,5,0])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 3148 0 2 1 0 [0,3,2,7,4,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (SB (SW 733 0 1 0 0 [0,1,4,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1784 2 0 0 0 [6,5,0,4,3,2,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 3151 0 1 2 0 [0,2,3,4,6,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1481 0 2 0 0 [0,4,1,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 5676 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 3152 0 1 2 0 [0,2,3,4,6,7])) (DG 3 1)) (BP 2 (DN (SW 3149 0 1 2 0 [0,2,3,4,6,7])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1808 0 2 0 0 [0,4,2,1,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 3153 0 1 2 0 [0,2,3,4,6,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1482 0 2 0 0 [0,4,1,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5596 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,6])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,1])) (DR 1)) (DL 4)) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 4257 0 1 2 0 [0,1,2,3,4,5,6])) (DR 6)) (BP 2 (DG 7 0) (DR 6))) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DR 6))))) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (SB (SW 1058 0 2 0 0 [3,0,1,5,6])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 5680 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5607 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 2 2 0 0 0 [4,5])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2457 0 1 2 0 [0,1,2,4,6]))) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 22 0 0 0 0 [4,0]))) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4263 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 22 0 0 0 0 [4,0]))) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 5608 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 22 2 0 0 0 [4,5])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 5684 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 5609 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1075 0 2 0 0 [0,2,1,3,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5610 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 22 0 0 0 0 [4,0])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5611 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 22 0 0 0 0 [4,0])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4265 0 1 2 0 [0,1,2,3,4,6,7])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 57 2 0 0 0 [5,6])) (DG 3 1))) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 5688 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 4245 1 0 2 0 [4,0,2,1,3,5,7])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (SB (SW 1460 0 1 0 0 [5,0,1,2,4,6])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 4258 0 2 1 0 [0,1,3,2,7,4,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (SB (SW 686 1 0 0 0 [4,6,5,0])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1411 2 0 0 0 [6,5,4,0,3,1])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5604 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1346 0 2 0 0 [4,0,1,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4259 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1449 0 2 0 0 [4,0,1,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 5605 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1450 0 2 0 0 [4,0,1,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 5692 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 5606 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1057 0 2 0 0 [4,0,1,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 4260 0 1 2 0 [0,1,2,3,4,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1059 0 2 0 0 [4,0,1,3,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 4261 0 1 2 0 [0,1,2,3,4,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1057 0 2 0 0 [4,0,1,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5618 0 2 1 0 [0,1,3,2,7,4,5,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4275 0 2 1 0 [0,1,3,2,6,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 5697 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4271 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 688 0 2 0 0 [0,2,3,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 91 0 0 0 0 [4,0,1])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4274 0 1 2 0 [0,1,2,4,5,6,7])) (DG 7 0)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1301 0 2 0 0 [3,0,2,4,5,6])) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 4173 2 0 1 0 [5,7,6,0,1,2,3]))) (BP 2 (DG 4 1) (DN (SW 4277 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [5,0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 3 1)) (BP 2 (DG 6 1) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 6 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 724 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 5) (SB (SW 55 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 5702 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 728 1 2 0 0 [3,4,5,7])) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1225 2 0 0 0 [5,5,7,6,0,1])) (DN (SW 842 2 0 0 0 [5,5,6,0,1])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4243 2 1 0 0 [6,7,5,4,0,2,1]))) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 2 2 0 0 0 [4,5])) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 5630 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 22 0 0 0 0 [3,0])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5628 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl48_ok : checkNarSlice certNarTbl 5706 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1537 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1537 0 1 0 0 [0,1,2,3,4,5])))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 0)) (DF 6) (SB (SW 1811 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 6)) (DF 2) (DF 2) (SB (SW 172 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1537 0 1 0 0 [0,1,2,3,4,5])) (DG 7 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DG 4 0))) (DG 2 0)) (DL 0)))) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 6)) (DF 2) (DF 2) (SB (SW 172 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1537 0 1 0 0 [0,1,2,3,4,5])) (DG 7 0)) (DL 6)) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DG 4 0)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 0)) (DF 7) (DF 6) (SB (SW 172 0 0 0 0 [0,6,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 2) (DF 2) (SB (SW 172 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl49_ok : checkNarSlice certNarTbl 5710 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5863 1 0 2 0 [2,4,3,5,0,1,6,7])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5866 1 2 0 0 [2,4,5,3,6,7,0,1])) (DG 5 1))) (DG 1 1)))))) (DF 5) (SB (SW 51 1 0 0 0 [2,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [1,2])) (DF 0)) (DF 1) (SB (SW 51 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 3646 1 2 0 0 [3,4,5,7,6,2,1]))) (DL 5))) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 125 1 0 0 0 [0,1,2])) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 1132 2 1 0 0 [5,7,6,4,3]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1291 1 2 0 0 [2,0,4,5,1,6])) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 4127 0 2 1 0 [0,2,1,5,6,7,3])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1320 1 2 0 0 [0,2,3,4,1,6])) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl50_ok : checkNarSlice certNarTbl 5713 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5840 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 5 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1127 0 2 0 0 [3,1,2,4,5])) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5843 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (SB (SW 1127 0 1 0 0 [4,2,1,5,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5846 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DG 1 1)))))) (DF 5) (SB (SW 51 1 0 0 0 [2,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (SB (SW 51 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 4) (DN (SW 3302 2 1 0 0 [4,7,6,5,2,1]))) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 125 2 0 0 0 [1,3,6])) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 3296 2 0 1 0 [6,7,1,2,3,4]))) (DG 5 0))) (DG 1 0))))) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 125 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl51_ok : checkNarSlice certNarTbl 5718 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 4565 1 2 0 0 [2,4,5,3,7,6,1]))) (DG 5 0))) (DG 1 0))))) (DF 7) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 125 1 0 0 0 [0,1,3])) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3226 0 1 2 0 [0,1,2,3,5,7]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 6) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 3205 2 0 1 0 [5,6,0,1,2,3]))) (DG 4 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (SB (SW 1281 1 2 0 0 [0,1,2,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 999 2 0 0 0 [5,5,7,6,0]))) (DG 4 0)) (DG 3 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 2) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 3) (DF 3)) (SB (SW 169 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5)) (DF 0) (SB (SW 905 1 2 0 0 [0,1,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 3228 0 1 2 0 [0,1,2,3,4,7])))) (DG 4 0))) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 203 2 0 0 0 [1,1,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 5723 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 756 0 2 0 0 [0,1,3,6])) (DR 6)) (DG 3 0)) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 1245 2 1 0 0 [1,4,5,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 3236 0 1 2 0 [0,1,2,3,4,7])))))) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DG 3 1) (DN (SW 3236 0 1 2 0 [0,1,2,3,4,7])))))) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 3237 0 1 2 0 [0,1,2,3,5,7])))))) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 756 0 1 0 0 [0,1,2,4])) (DG 7 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (SB (SW 1246 1 2 0 0 [0,2,3,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 5728 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 4423 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 977 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 4428 0 1 2 0 [0,1,2,3,5,6,7])) (DG 7 0))) (DG 3 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 7) (DF 4) (DF 4) (DF 5) (DF 5) (SB (SW 170 0 0 0 0 [0,5,1])) (DF 4)) (DF 0) (SB (SW 1454 1 2 0 0 [0,1,2,3,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5865 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 4 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 1128 0 1 0 0 [6,1,2,5,4])) (DG 4 0))) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 54 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5863 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 5866 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1))))) (DR 0)))) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 51 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 5733 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 5853 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 4 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 170 0 0 0 0 [0,5,1])) (DF 5)) (DF 0) (SB (SW 172 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5869 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 356 0 1 0 0 [7,2,6])) (DG 2 1))) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 1564 0 2 0 0 [4,2,1,3,5,6])) (DG 3 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5868 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (SB (SW 54 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1092 0 2 0 0 [0,1,3,5,6])) (DF 2)) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 5737 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5866 0 2 1 0 [0,1,3,2,6,7,4,5])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 443 0 2 0 0 [4,1,3])) (DG 3 1))) (DR 0))))) (DF 2)) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5867 0 2 1 0 [0,1,3,2,7,6,4,5])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 443 0 2 0 0 [4,1,3])) (DG 3 1))) (DR 0))))) (DF 2)) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5849 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (SB (SW 51 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 51 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 3498 0 2 1 0 [0,2,1,5,6,7,4]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 5740 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3230 2 0 1 0 [4,7,5,6,0,3])) (DR 4)) (DG 2 0)) (DG 3 0))) (DR 0)))) (DF 1) (SB (SW 49 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 99 2 0 0 0 [1,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 756 2 0 0 0 [5,7,6,0])) (DR 5)) (DG 4 0)) (DG 3 0))) (DR 0)))) (DF 0) (SB (SW 1510 1 2 0 0 [0,1,2,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (SB (SW 49 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3230 1 0 2 0 [3,5,4,6,0,7])) (DG 7 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (SB (SW 99 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 756 2 0 0 0 [5,7,6,0])) (DR 5)) (DG 4 0)) (DG 3 0)) (DG 1 0)) (DR 0)))) (DF 0) (SB (SW 1576 1 2 0 0 [0,1,2,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 3504 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 126 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 5744 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 5850 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 5 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4684 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 4 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 5855 1 0 2 0 [3,5,4,6,0,1,2,7])) (DG 2 1))) (DG 5 0))) (DR 0)))) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 172 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 51 0 0 0 0 [0,1])) (DF 1))
]
private theorem sl58_ok : checkNarSlice certNarTbl 5749 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5872 1 0 2 0 [4,5,6,0,2,1,3,7])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1550 0 1 0 0 [7,3,1,2,5,6])) (DG 2 1))) (DG 1 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 1549 0 2 0 0 [4,2,1,3,5,6])) (DG 3 1))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 564 0 2 0 0 [0,1,3,7])))) (DG 2 1))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 149 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 564 0 2 0 0 [0,1,3,7])))) (DG 2 1))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 149 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 2601 2 1 0 0 [7,6,4,2,1])) (DR 5))) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 5752 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 7 0)))))))) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 49 0 0 0 0 [0,3])))))))) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 7 0)))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 69 0 0 0 0 [0,4,1])) (DF 4)) (DF 7) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (SB (SW 199 0 0 0 0 [6,0,0,3])) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 7 0)) (DG 3 0))))))) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 49 0 0 0 0 [0,3])))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 7 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 69 0 0 0 0 [0,6,1])) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 5756 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DR 6)))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1779 0 1 0 0 [6,0,1,2,3,4,5])) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 7 0)) (BP 2 (DG 6 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))))))) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))) (DL 6))))))) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 1779 0 1 0 0 [6,0,1,2,3,4,5]))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 7 0)))))))) (DF 7) (DF 7) (DF 7) (DF 6) (DF 7) (DF 6) (SB (SW 1779 0 1 0 0 [6,0,1,2,3,4,5])) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 7 0)) (DL 6))))))) (DF 6) (DF 6) (SB (SW 1779 0 1 0 0 [6,0,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 5760 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 1091 0 1 0 0 [0,1,2,3,4]))))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 1091 0 1 0 0 [0,1,2,3,4])) (DR 6)))))))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 6) (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,5])))))))) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 2 0 0 [0,1,3,6,7]))) (DG 3 0)) (DG 5 0)))))) (DF 6) (DF 3) (SB (SW 69 0 0 0 0 [0,6,1])) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [6,0,0,3]))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2])) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 2 0 0 [0,1,3,5,6]))) (DG 3 0)) (DG 4 0)))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 0 0 0 0 [0,2]))) (DG 3 0)))))) (DF 4)) (DF 5) (DF 3) (DF 7) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [5,0,0,3]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 5765 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1090 0 2 0 0 [0,1,3,6,7])) (DR 6)) (DG 3 0)) (DG 5 0)))))) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [6,0,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2])) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 455 1 2 0 0 [4,5,7]))) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 4 0) (DG 4 0)))))) (SB (SW 830 1 0 0 0 [6,4,0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1091 2 0 0 0 [5,7,6,0,1])) (DR 5))) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 2 (DL 4) (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4))))))) (DF 3)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 5) (BS 1 (DL 3) (BP 1 (DN (SW 49 1 0 0 0 [3,4])) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 4) (DF 3))) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 728 2 0 0 0 [5,6,0,1])) (DG 4 1)) (BP 2 (DG 7 0) (DG 4 1))) (DG 3 0)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 7 0) (DG 4 1))) (DG 3 0)) (BP 1 (DG 3 0) (DG 3 0)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 5769 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 463 1 2 0 0 [5,6,7])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 463 1 0 0 0 [5,4,2])) (DG 3 1)))) (BP 1 (DG 2 1) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 38 1 0 0 0 [7,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 38 1 0 0 0 [7,5]))) (BP 1 (DG 2 1) (DG 5 0))))))) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 460 0 1 0 0 [1,2,5])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 487 1 0 0 0 [5,4,2])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [6,5])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [6,5])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 5773 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 5749 2 0 1 0 [5,6,7,0,3,1,2,4])) (DG 3 1))) (BS 2 (DL 5) (BP 2 (DN (SW 5751 2 0 1 0 [5,6,7,0,3,1,2,4])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 2 1 0 [0,1,3,2,5,6,4])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 172 0 0 0 0 [0,5,1])) (DN (SW 172 0 0 0 0 [0,5,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 396 0 2 0 0 [0,1,3]))) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 49 0 0 0 0 [5,1])) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 396 0 2 0 0 [0,1,3]))) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (SB (SW 49 0 0 0 0 [6,1])) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 5775 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 396 0 2 0 0 [0,1,3]))) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 49 0 0 0 0 [5,1])) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 469 0 2 0 0 [1,3,7]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (SB (SW 1847 0 1 0 0 [0,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 469 0 2 0 0 [1,3,7]))) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (SB (SW 169 1 0 0 0 [6,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 469 0 2 0 0 [1,3,7]))) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (SB (SW 49 0 0 0 0 [5,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 5778 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 469 0 2 0 0 [1,3,7]))) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 49 0 0 0 0 [5,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 374 2 0 0 0 [5,6,1])) (DG 3 1)) (BP 2 (DN (SW 399 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DG 7 1) (DG 7 1)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5751 1 0 2 0 [4,5,6,0,2,1,3,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 51 1 0 0 0 [4,6])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1))))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 5782 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 5752 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5738 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3222 0 2 1 0 [0,1,3,2,5,7])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 151 0 0 0 0 [5,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 160 0 0 0 0 [6,0,1])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 160 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4366 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 151 0 0 0 0 [6,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 160 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 5785 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5753 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 151 0 0 0 0 [7,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5754 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 151 0 0 0 0 [6,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 7 0)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 49 0 0 0 0 [0,3]))) (DG 2 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 2 0 0 [0,1,3,6,7])) (DR 6)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [6,0,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 5789 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DG 7 0)) (BP 2 (DG 6 1) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))) (DG 2 0))))) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DR 6)))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1405 1 0 0 0 [6,3,5,4,0,2])) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 1091 0 1 0 0 [0,1,2,3,4])) (DR 6)))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,5]))) (DG 2 0)))))) (DF 6)) (DF 3) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 2 (DL 4) (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DG 7 0)) (DG 3 0)) (DR 4)) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [6,0,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 5793 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1091 2 0 0 0 [5,7,6,0,1])) (DR 5))) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 2 (DL 4) (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 5) (BS 1 (BP 1 (DN (SW 49 1 0 0 0 [3,4])) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 396 0 1 0 0 [0,1,2])) (DG 6 1)) (BP 2 (DN (SW 396 0 1 0 0 [0,1,2])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1421 1 0 0 0 [7,5,4,0,2,1])) (DF 3) (DF 6) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [5,6,1])) (DN (SW 738 1 2 0 0 [2,3,4,7]))) (BP 2 (DN (SW 743 2 0 0 0 [5,7,6,1])) (DG 7 0))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DL 2) (BP 1 (BS 2 (DG 6 1) (DG 6 1)) (BS 2 (DG 4 0) (DG 4 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 4) (DF 5) (DF 4))
]
private theorem sl71_ok : checkNarSlice certNarTbl 5797 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [4,5,1])) (DN (SW 990 2 1 0 0 [4,7,6,2,3]))) (BP 2 (DN (SW 743 2 0 0 0 [4,7,5,1])) (DG 7 0))) (BS 2 (DG 6 1) (DG 6 1)))) (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 5 1) (DG 5 1))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 71 0 0 0 0 [0,4,1])) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 0 0 0 [2,3,1])) (DG 5 1)) (BP 2 (DN (SW 287 1 0 0 0 [2,3,1])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [6,7,1])) (DG 5 1)) (BP 2 (DN (SW 307 2 1 0 0 [6,2,5])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 3 1) (DG 3 1))))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 71 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1090 1 0 0 0 [2,4,3,0,1])) (DG 7 0))) (DR 2)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 181 1 0 0 0 [1,1,0,2])) (DF 0)) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (SB (SW 201 1 0 0 0 [2,2,6,5])) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (SB (SW 199 0 0 0 0 [2,0,0,1])) (DF 2))
]
private theorem sl72_ok : checkNarSlice certNarTbl 5800 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 1091 1 2 0 0 [2,3,4,5,7]))) (DG 4 0)) (DR 2)))))) (DF 5) (DF 4) (DF 7) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (DR 5) (BS 1 (DL 2) (BP 1 (DN (SW 49 1 0 0 0 [2,4])) (DR 2)))))))) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 2 (BP 2 (DR 2) (DN (SW 49 0 0 0 0 [0,1]))) (DL 2))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 1091 1 2 0 0 [2,3,4,5,7])) (DR 5)) (DG 4 0)) (DR 2)))))) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (DR 5) (BS 1 (DL 2) (BP 1 (DN (SW 49 1 0 0 0 [2,4])) (DR 2))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [0,1])) (DR 3)) (DL 2))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 466 1 2 0 0 [3,4,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 180 0 0 0 0 [0,5,0,2])) (DF 2) (DF 2) (SB (SW 49 1 0 0 0 [6,3])) (DF 7) (DF 2) (DF 2) (DF 2))
]
private theorem sl73_ok : checkNarSlice certNarTbl 5803 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 374 2 1 0 0 [5,7,3])) (DG 2 1)) (BP 2 (DN (SW 2591 0 1 2 0 [1,2,4,6,7])) (DG 2 1))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5736 1 0 2 0 [2,4,3,5,0,1,6,7])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5742 1 0 2 0 [2,4,3,5,0,1,6,7])) (DG 5 1))) (DG 1 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 51 1 0 0 0 [2,5])) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DN (SW 51 1 0 0 0 [2,5])) (DG 1 1))))))) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 51 2 0 0 0 [4,5])) (DR 3))) (BS 2 (DL 3) (BP 2 (DN (SW 51 0 0 0 0 [0,1])) (DR 3)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 383 1 2 0 0 [3,4,5]))) (BP 2 (DG 2 1) (DN (SW 736 1 2 0 0 [3,4,5,7])))) (BS 2 (DG 5 0) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 169 0 0 0 0 [6,0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 5806 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [5,6,4])) (DN (SW 990 2 1 0 0 [5,7,6,3,4]))) (BP 2 (DN (SW 743 2 1 0 0 [5,7,6,4])) (DG 7 0))) (BS 2 (DG 6 1) (DG 6 1))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 99 1 0 0 0 [3,5,4])) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,6,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [4,3,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5755 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2228 1 0 2 0 [3,5,1,2])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2610 0 2 1 0 [2,1,7,3,5]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 307 0 2 0 0 [3,4,5])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 433 0 2 0 0 [3,1,2])) (DF 1))
]
private theorem sl75_ok : checkNarSlice certNarTbl 5809 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5716 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1346 1 2 0 0 [0,2,4,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5717 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0)) (DG 3 0)) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1357 1 2 0 0 [0,2,3,1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 5719 0 2 1 0 [0,2,1,7,3,4,6,5])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1127 0 2 0 0 [3,1,2,4,5])) (DG 2 1))) (DR 0))))) (DF 1)) (DF 2) (SB (SW 55 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 55 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5720 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DG 1 1))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 51 1 0 0 0 [2,5])) (DG 1 1))) (DR 0))))) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 51 2 0 0 0 [4,5])) (DR 3))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1)) (DF 0) (SB (SW 55 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 5813 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DN (SW 4367 1 0 2 0 [2,4,3,5,0,6,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 7) (DF 5)) (DF 0) (SB (SW 206 1 0 0 0 [1,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DN (SW 4366 1 0 2 0 [2,4,3,5,0,6,7])) (DG 5 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 171 1 0 0 0 [6,2,4])) (DF 5)) (DF 0) (SB (SW 206 1 0 0 0 [1,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4417 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 171 0 0 0 0 [6,0,1])) (DF 3)) (DF 2) (SB (SW 1099 0 2 0 0 [4,2,1,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 206 0 0 0 0 [0,4,2,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 171 0 0 0 0 [6,0,1])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 171 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 5817 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3221 0 2 1 0 [0,1,3,2,7,4])))) (DG 2 1)))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 171 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5740 1 2 0 0 [2,4,5,3,6,7,0,1])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 51 1 0 0 0 [1,2])))) (DR 0))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 54 2 0 0 0 [4,5])))) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))) (DF 1)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4686 2 0 1 0 [6,7,0,1,2,3,5,4])) (DG 5 1))) (DG 4 0))) (DG 1 0)))) (DF 5) (SB (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 1106 0 2 0 0 [0,1,2,4,3])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 4684 2 0 1 0 [5,6,7,0,1,2,3,4])) (DR 5))) (DG 4 0))) (DG 1 0)))) (DF 5) (SB (SW 1850 0 1 0 0 [0,5,1,2,3,6,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 53 2 0 0 0 [3,5])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 5821 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 3 1)) (BP 2 (DN (SW 5874 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 53 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3365 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 178 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 746 1 2 0 0 [0,2,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 5) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3368 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 2591 0 1 2 0 [1,2,5,6,7])) (DG 2 1))) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)))))) (DF 2) (SB (SW 178 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1121 1 2 0 0 [0,2,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 5) (DF 1))
]
private theorem sl79_ok : checkNarSlice certNarTbl 5825 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5863 1 0 2 0 [2,4,3,5,0,1,6,7])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5866 1 2 0 0 [2,4,5,3,6,7,0,1])) (DG 5 1))) (DG 1 1)))))) (DF 5) (SB (SW 53 1 0 0 0 [2,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0)) (DF 1) (SB (SW 53 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 4432 0 1 2 0 [0,1,3,4,5,6,7])) (DR 5))) (DR 3))) (DR 0)))) (DF 2) (SB (SW 1022 2 0 0 0 [4,3,5,0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (SB (SW 1022 0 1 0 0 [0,5,2,3,4])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (SB (SW 1022 1 2 0 0 [1,0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 4432 0 2 1 0 [0,1,6,7,3,4,5])) (DR 6))) (DR 3))) (DR 0)))) (DF 6) (SB (SW 1334 1 0 0 0 [6,3,5,4,0,2])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 0) (SB (SW 71 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 0 0 0 0 [3,0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 4433 0 1 2 0 [0,1,3,4,5,6,7])) (DG 7 0))) (DR 3))) (DR 0)))) (DF 6) (SB (SW 1334 1 0 0 0 [6,3,5,4,0,2])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6)) (DF 0) (SB (SW 71 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 0 0 0 0 [3,0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2))
]
private theorem sl80_ok : checkNarSlice certNarTbl 5828 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 3246 0 1 2 0 [0,1,2,3,5,7])) (DG 7 0))) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 1545 1 2 0 0 [0,3,2,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1114 0 2 0 0 [0,1,3,6,7])) (DG 3 1))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1114 0 1 0 0 [0,1,2,3,4])) (DG 5 1))) (DG 2 1))) (DR 0)))) (DF 5) (SB (SW 53 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1114 0 1 0 0 [0,1,2,3,4])) (DR 5))) (DG 2 1))) (DR 0)))) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (BS 2 (DL 3) (BP 2 (DG 4 0) (DR 3))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1092 0 1 0 0 [5,1,2,6,4])) (DF 5)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl81_ok : checkNarSlice certNarTbl 5832 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 4434 0 1 2 0 [0,1,2,3,4,5,7])) (DG 7 0))) (DR 2))) (DR 0)))) (DF 0) (SB (SW 71 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 71 1 0 0 0 [6,2,5])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 7) (DF 5)) (DF 1) (SB (SW 71 0 0 0 0 [2,0,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 3 1)) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 178 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 3 1)) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DG 6 1) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 178 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 5836 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3411 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 3405 2 1 0 0 [7,6,5,3,2,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3405 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,3,5,7])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 43 1 0 0 0 [7,4])) (DG 1 1))) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 43 1 0 0 0 [0,3])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5934 1 0 2 0 [3,5,4,6,0,1,2,7])) (DG 2 1))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 206 1 0 0 0 [3,7,6,5])) (DG 5 0))) (DG 2 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 206 1 0 0 0 [2,0,3,4])) (DR 1))) (DG 4 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 1) (SB (SW 1120 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl83_ok : checkNarSlice certNarTbl 5839 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4460 1 2 0 0 [3,5,6,4,7,0,2])))) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 206 1 0 0 0 [2,0,3,4])))) (DG 4 0))))) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5786 2 1 0 0 [4,7,6,5,3,0,2,1])))) (DG 3 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 2 0 0 0 [1,1,3,6])) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4443 2 0 1 0 [4,7,5,6,0,2,1])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 202 2 0 0 0 [3,3,4,7])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 2 0 0 0 [1,1,3,6])) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5889 1 2 0 0 [3,5,6,4,7,0,1,2])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 1 0 0 0 [0,0,2,4])) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl84_ok : checkNarSlice certNarTbl 5841 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4438 1 2 0 0 [2,4,5,3,7,6,0])) (DG 7 0))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 1 0 0 0 [0,0,1,3])) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5788 1 2 0 0 [2,4,5,3,6,7,0,1])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 1 0 0 0 [0,0,1,3])) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5888 1 2 0 0 [2,4,5,3,7,6,0,1])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 202 1 0 0 0 [0,0,1,3])) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl85_ok : checkNarSlice certNarTbl 5845 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4404 2 1 0 0 [5,7,6,4,3,2,1])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5885 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 5789 0 2 1 0 [0,1,3,2,5,6,7,4])) (DG 3 1)))))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,5,4])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 356 0 2 0 0 [4,3,7])) (DF 2)) (DF 3) (SB (SW 1555 1 0 0 0 [6,4,5,2,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5787 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 288 0 1 0 0 [0,1,5])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4401 1 2 0 0 [3,5,6,4,7,0,1])) (DG 7 0))) (DG 5 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (SB (SW 175 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 5848 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3414 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 3369 2 1 0 0 [7,6,5,3,2,1])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3369 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 5812 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3211 0 1 2 0 [0,1,2,3,5,7])) (DG 2 1)))) (DG 1 0)) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 728 0 1 0 0 [6,1,7,5])) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1093 1 0 0 0 [7,3,6,1,2])) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 728 2 1 0 0 [1,6,0,2])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (BS 2 (DG 4 0) (BP 2 (DG 5 0) (DR 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1093 1 2 0 0 [0,4,1,6,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (SB (SW 1162 0 2 0 0 [0,3,1,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1097 0 2 0 0 [3,2,4,5,6])))
]
private theorem sl87_ok : checkNarSlice certNarTbl 5851 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 1 2 0 0 [3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 661 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DG 2 1)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 1 2 0 0 [3,5,6,7])) (DG 6 1)) (BP 2 (DN (SW 5466 1 0 2 0 [3,5,4,6,0,1,2,7])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DN (SW 764 1 2 0 0 [3,5,6,7]))) (BP 2 (DN (SW 5917 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 2520 0 1 2 0 [0,1,2,5,6])))) (DG 5 0))) (DR 0)))) (DF 0) (SB (SW 1547 1 2 0 0 [0,3,4,5,1,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 132 1 0 0 0 [0,0,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 2 0 0 0 [4,3,2,1])) (DR 4))) (DR 0)))) (DF 0) (TR (D (BS 2 (DL 1) (BP 2 (DN (SW 169 2 0 0 0 [1,0,2])) (DR 1))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 5) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 175 1 0 0 0 [7,3,5])) (DF 2) (SB (SW 1550 1 0 0 0 [7,6,5,4,1,2])) (DF 2))
]
private theorem sl88_ok : checkNarSlice certNarTbl 5852 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 401 2 0 0 0 [5,7,6])) (DG 6 0))) (DG 2 1)))) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1117 0 2 0 0 [0,1,5,6,7])) (DG 7 0))) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 6) (SB (SW 202 0 0 0 0 [5,5,0,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 7) (DF 5)) (SB (SW 175 1 0 0 0 [0,1,2])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 0)) (BP 2 (DG 3 1) (DG 6 0))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 401 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 3214 0 1 2 0 [0,1,2,3,4,7])))) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (SB (SW 175 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4402 0 1 2 0 [0,1,2,3,4,5,7])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DG 3 1) (DG 6 0)))) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DG 3 1) (DN (SW 4402 0 1 2 0 [0,1,2,3,4,5,7])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 5853 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 3215 0 1 2 0 [0,1,2,3,5,7])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (BP 2 (DN (SW 401 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (BP 2 (DN (SW 4403 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))))) (DG 1 0)))) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1125 0 1 0 0 [5,3,1,2,4])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5774 2 1 0 0 [4,7,6,5,3,2,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5822 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 5857 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 288 0 2 0 0 [0,3,7])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5881 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4438 0 2 1 0 [0,1,3,2,7,6,4])) (DG 7 0)))))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 2 0 0 0 [1,5])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1128 0 2 0 0 [4,1,3,5,6])) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5882 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5889 0 2 1 0 [0,1,3,2,7,4,5,6]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 443 0 2 0 0 [4,1,3])) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5883 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5887 0 2 1 0 [0,1,3,2,6,7,4,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 443 0 2 0 0 [4,1,3])) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 5861 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5884 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5888 0 2 1 0 [0,1,3,2,7,6,4,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 443 0 2 0 0 [4,1,3])) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 288 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4436 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (DG 4 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (SB (SW 1128 0 1 0 0 [6,1,2,5,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4440 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)))))))) (DF 3) (SB (SW 443 0 1 0 0 [6,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4441 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)))))))) (DF 3) (SB (SW 443 0 1 0 0 [6,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 5864 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4442 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 443 0 1 0 0 [5,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2611 0 1 2 0 [2,3,5,6,7])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5890 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,3,4,1])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (SB (SW 356 0 1 0 0 [7,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1564 0 2 0 0 [4,2,1,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (DG 3 0)))) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (DR 2) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 5893 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl93_ok : checkNarSlice certNarTbl 5868 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 1 2 0 0 [3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 661 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DG 2 1)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 662 1 2 0 0 [3,5,6,7])) (DG 6 1)) (BP 2 (DN (SW 5466 1 0 2 0 [3,5,4,6,0,1,2,7])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DN (SW 764 1 2 0 0 [3,5,6,7]))) (BP 2 (DN (SW 5917 0 1 2 0 [0,1,2,3,4,5,6,7])) (DN (SW 2520 0 1 2 0 [0,1,2,5,6])))) (DG 5 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 50 1 0 0 0 [7,5])) (DG 5 0))) (DR 0))))) (DF 2) (SB (SW 1550 1 0 0 0 [7,6,5,4,1,2])) (DF 2)) (DF 0) (SB (SW 1547 1 2 0 0 [0,3,4,5,1,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 132 1 0 0 0 [0,0,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 740 2 0 0 0 [4,3,2,1])) (DR 4))) (DR 0)))) (DF 0) (TR (D (BS 2 (DL 1) (BP 2 (DN (SW 169 2 0 0 0 [1,0,2])) (DR 1))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 0 0 0 0 [3,2])) (DF 2))) (DF 1) (DF 5) (DF 1))
]
private theorem sl94_ok : checkNarSlice certNarTbl 5871 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 661 1 0 0 0 [3,5,4,1])) (DG 2 1)) (BP 2 (DN (SW 661 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 651 0 1 0 0 [0,1,4,5])) (DG 2 1)) (BP 2 (DN (SW 651 0 1 0 0 [0,1,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 661 1 2 0 0 [3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 5465 1 0 2 0 [3,5,4,6,0,1,2,7])) (DG 2 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 763 1 2 0 0 [3,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 2519 0 1 2 0 [0,1,2,5,7])) (DG 2 1))) (DG 5 0))) (DR 0)))) (DF 2) (SB (SW 1550 1 0 0 0 [7,6,5,4,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 132 1 0 0 0 [3,7,5])) (DG 1 1)) (DL 7)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1549 1 2 0 0 [0,3,4,5,1,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 132 1 0 0 0 [0,0,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 773 0 2 0 0 [3,1,2,4])) (DG 2 1))) (DR 0)))) (DF 0) (TR (D (BS 2 (DL 1) (BP 2 (DN (SW 203 2 0 0 0 [0,0,1,2])) (DR 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 53 0 0 0 0 [3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 5) (DF 1))
]
private theorem sl95_ok : checkNarSlice certNarTbl 5872 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 0)) (BP 2 (DG 3 1) (DG 6 0))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 425 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 3256 0 1 2 0 [0,1,2,3,4,7])))) (DG 4 0))) (DG 1 0)))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 50 0 0 0 0 [5,1])) (DG 4 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4457 0 1 2 0 [0,1,2,3,4,5,7])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DG 3 1) (DG 6 0)))) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DG 3 1) (DN (SW 4457 0 1 2 0 [0,1,2,3,4,5,7])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 3258 0 1 2 0 [0,1,2,3,5,7])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 5873 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 7 1) (BP 2 (DN (SW 425 0 1 0 0 [0,1,2])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 7 1) (BP 2 (DN (SW 4458 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))))) (DG 1 0)))) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 3 1)) (BP 2 (DN (SW 50 0 0 0 0 [4,1])) (DG 3 1))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1125 0 1 0 0 [5,3,1,2,4])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2517 1 2 0 0 [3,5,6,2,1]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))))) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (SB (SW 49 0 0 0 0 [6,1])) (DF 7) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2517 1 2 0 0 [3,5,6,2,1])) (DN (SW 469 1 2 0 0 [4,5,7]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))))) (SB (SW 49 0 0 0 0 [6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 5877 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 5837 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 5838 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5837 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 5880 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4417 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3223 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 178 0 0 0 0 [0,6,3])) (DN (SW 178 0 0 0 0 [0,6,3])))) (DG 3 0))))) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 704 0 2 0 0 [4,2,3,6])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5838 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2514 2 1 0 0 [5,7,6,2,1])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3220 0 2 1 0 [0,1,3,2,5,7])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 337 0 2 0 0 [4,2,3])) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 5883 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3222 0 2 1 0 [0,1,3,2,6,7])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 1117 0 1 0 0 [0,1,6,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4420 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 704 0 1 0 0 [6,3,2,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1115 0 2 0 0 [0,4,1,3,5])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4421 0 2 1 0 [0,1,3,2,6,5,4])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 188 0 0 0 0 [0,6,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3222 0 2 1 0 [0,1,3,2,5,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 188 0 0 0 0 [0,5,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2515 1 2 0 0 [4,6,5,7,1])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 5886 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 2516 1 0 2 0 [4,5,1,3,6])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 337 0 1 0 0 [6,3,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2517 1 2 0 0 [3,5,6,2,1])) (DN (SW 469 1 2 0 0 [4,5,7]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0))))) (SB (SW 49 0 0 0 0 [6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 4 1)) (BP 2 (DN (SW 402 2 0 0 0 [5,7,6])) (DG 4 1))) (DG 3 0))) (BS 1 (DL 2) (DG 3 1))))) (DF 2) (SB (SW 1671 0 2 0 0 [0,2,1,4,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3401 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl101_ok : checkNarSlice certNarTbl 5891 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,5,1,3]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 7 0)) (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 7) (DF 7) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 7)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 5895 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 207 0 0 0 0 [0,5,1,3])) (DN (SW 207 0 0 0 0 [0,5,1,3]))))))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 7 0)) (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 0) (BP 2 (DG 6 1) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 7) (DF 7) (DF 6) (DF 6) (DF 7) (DF 7) (DF 7) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3))
]
private theorem sl103_ok : checkNarSlice certNarTbl 5900 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))))))) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 7 0)) (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 7) (DF 7) (DF 6) (DF 6) (DF 7) (DF 7) (DF 7) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3))
]
private theorem sl104_ok : checkNarSlice certNarTbl 5903 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 1) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,5,1,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DG 7 0)) (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5))
]
private theorem sl105_ok : checkNarSlice certNarTbl 5907 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))) (DG 2 0))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 7) (DF 7) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 7)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 207 0 0 0 0 [0,3,1,2]))))))))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 5911 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 7 0)) (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])))) (BS 2 (DG 6 0) (BP 2 (DG 6 1) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 207 0 0 0 0 [0,3,1,2]))))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2514 0 2 1 0 [0,2,1,6,5])) (DN (SW 3220 1 0 2 0 [3,5,4,6,0,2]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 6 0))))))) (DF 2)) (SB (SW 1862 1 2 0 0 [0,0,3,5,1,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl107_ok : checkNarSlice certNarTbl 5915 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [4,6,5,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [4,5,1])) (DN (SW 404 1 0 0 0 [4,5,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 407 0 1 0 0 [0,2,4])) (DN (SW 407 0 1 0 0 [0,2,4]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2446 1 2 0 0 [4,5,7,6,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [7,6,1])) (DN (SW 280 0 1 0 0 [0,2,4]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [7,6,1])) (DN (SW 407 0 1 0 0 [0,2,4]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 5918 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [3,5,4,2])) (DG 7 0)) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [3,4,1])) (DN (SW 404 1 0 0 0 [3,4,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 407 0 1 0 0 [0,2,3]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [3,5,4,2])) (DG 6 0)) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [3,4,1])) (DN (SW 404 1 0 0 0 [3,4,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [7,6,1])) (DN (SW 407 0 1 0 0 [0,2,3]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 5920 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 754 1 0 0 0 [3,5,4,1]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1107 1 0 0 0 [3,5,4,0,1]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [3,5,4,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1107 1 0 0 0 [3,5,4,0,1])) (DN (SW 408 0 2 0 0 [0,2,7]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 46 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 754 2 0 0 0 [5,7,6,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1107 2 0 0 0 [5,7,6,0,2])) (DN (SW 407 0 2 0 0 [0,2,5]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 30 2 0 0 0 [1,4])) (DF 0) (DF 0) (SB (SW 30 2 0 0 0 [1,4])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl110_ok : checkNarSlice certNarTbl 5922 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [3,5,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1107 1 0 0 0 [3,5,4,0,1])) (DN (SW 408 0 2 0 0 [0,2,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 407 0 1 0 0 [0,1,3])) (DN (SW 407 0 1 0 0 [0,1,3]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 5837 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 1118 0 2 0 0 [0,1,3,5,6])) (DF 2) (DF 2) (SB (SW 1118 0 2 0 0 [0,1,3,5,6])) (DF 2) (SB (SW 1118 0 2 0 0 [0,1,3,5,6])) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 5838 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7]))))))))) (DF 2) (SB (SW 1098 0 2 0 0 [4,2,1,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 5925 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5837 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 160 2 0 0 0 [5,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 1117 2 0 0 0 [5,6,0,3,1])) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5838 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 1 2 0 [0,1,2,3,4,7])) (DG 3 1)))))))) (DF 2) (SB (SW 1100 0 2 0 0 [4,2,1,3,6])) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4418 0 2 1 0 [0,1,3,2,6,5,4]))))))))) (TR (D (BS 0 (DL 6) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 4421 0 2 1 0 [0,1,3,2,6,5,4])) (DG 3 1)))))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 6)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 5928 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3221 0 2 1 0 [0,1,3,2,7,4])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 178 0 0 0 0 [0,4,2])))))))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4420 0 2 1 0 [0,1,3,2,7,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1485 0 2 0 0 [4,0,1,3,5,6])) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4419 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (DG 2 1)))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (DL 4)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 4571 1 2 0 0 [3,5,6,4,7,1,2]))) (DG 6 0))) (DL 3)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 30 1 0 0 0 [0,2]))) (DG 5 0))) (DL 2)))) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl113_ok : checkNarSlice certNarTbl 5932 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4127 0 1 2 0 [0,1,2,3,4,5,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4410 1 2 0 0 [3,5,6,4,7,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1291 1 2 0 0 [2,0,4,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 2 0 0 [0,1,3,6,7]))) (DG 3 0)) (DG 5 0))) (DR 0)))) (DF 6) (DF 3) (SB (SW 181 0 0 0 0 [0,0,6,3])) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [0,0,6,3]))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 201 0 0 0 0 [0,0,4,2])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1091 0 1 0 0 [0,1,2,3,4])) (DR 6))) (DR 3))) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 49 1 0 0 0 [3,5])) (DR 3))) (DR 0))))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 1) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4))) (DR 1)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 5936 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 1091 0 1 0 0 [0,1,2,3,4])) (DR 6)) (DG 5 0)) (DR 3))) (DR 0)))) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 49 1 0 0 0 [3,5])) (DR 3))) (DR 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4)) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4)) (DG 3 0)) (DR 1)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4413 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))) (DR 0))))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 179 2 0 0 0 [1,5,4])) (DR 1))) (BS 2 (DL 1) (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DR 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2))
]
private theorem sl115_ok : checkNarSlice certNarTbl 5939 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5735 0 1 2 0 [0,1,2,3,4,5,6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5741 0 2 1 0 [0,1,3,2,6,7,5,4])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 54 2 0 0 0 [4,5])))) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 54 2 0 0 0 [4,5])))))))) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1))) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 51 1 0 0 0 [2,3])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 5941 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1))) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 51 1 0 0 0 [2,3])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1))) (DR 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 5943 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5741 0 2 1 0 [0,1,3,2,6,7,5,4])))) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2])))) (DR 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 54 2 0 0 0 [4,5])))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5739 0 2 1 0 [0,1,3,2,5,6,7,4])))) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [4,6])))) (DR 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 54 2 0 0 0 [3,4])))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5738 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 54 1 0 0 0 [2,3])))))))) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl118_ok : checkNarSlice certNarTbl 5945 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 7 0)) (DG 6 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,6]))) (DG 2 0)) (DR 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))) (DG 6 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,6]))) (DG 2 0)) (DR 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DR 6)))) (DG 2 0)) (DR 0)))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1780 1 0 0 0 [6,3,4,0,0,2,1])) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,3,2])))
]
private theorem sl119_ok : checkNarSlice certNarTbl 5948 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1091 0 1 0 0 [0,1,2,3,4])) (DR 6)) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,5]))) (DG 2 0)) (DR 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4)) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 1091 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [3,5]))) (DG 2 0)) (DR 0)))))) (DF 3) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 49 0 0 0 0 [0,2]))) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 5951 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1091 0 1 0 0 [0,1,2,3,4])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 49 1 0 0 0 [3,5])) (DR 3)) (DG 2 0)) (DR 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 49 0 0 0 0 [0,2])) (DR 4)) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4)) (DG 3 0)) (DR 1)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1091 0 1 0 0 [0,1,2,3,4]))) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 49 1 0 0 0 [3,5])) (DR 3)) (DG 2 0)) (DR 0)))))) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 49 0 0 0 0 [0,2]))) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 5953 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 7 0) (DG 4 1))) (DG 3 0)) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 0)) (BP 1 (DG 2 0) (DG 1 0))))) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2605 1 0 2 0 [4,5,1,2,7])) (DG 5 1))) (DR 3))) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1412 1 2 0 0 [2,0,3,4,1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DG 5 1))) (DR 3))) (DR 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1412 1 2 0 0 [2,0,3,4,1,5])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 105 1 0 0 0 [3,6,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1389 1 2 0 0 [0,2,3,4,5,6])) (DF 0)) (DF 3) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [4,3,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 728 1 0 0 0 [4,5,0,1])) (DG 6 1)) (BP 2 (DG 7 0) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 4354 0 1 2 0 [0,1,2,3,4,6,7])) (DG 6 1)) (BP 2 (DG 7 0) (DG 6 1))) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 6 1))) (DR 4)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 5955 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 728 1 0 0 0 [4,5,0,1])) (DG 6 0)) (BP 2 (DG 7 0) (DG 6 0))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 3184 0 1 2 0 [0,1,2,3,4,6])) (DG 6 0)) (BP 2 (DG 7 0) (DG 6 0))) (DR 4))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 6 0))) (DR 4)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 383 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 735 0 2 0 0 [0,1,3,6])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 383 0 2 0 0 [0,1,3]))) (BP 2 (DG 3 1) (DN (SW 735 0 2 0 0 [0,1,3,5])))) (BS 2 (DG 6 1) (DG 6 1)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 5960 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [6,7,1])) (DN (SW 737 0 2 0 0 [0,1,3,7]))) (BP 2 (DN (SW 735 0 2 0 0 [0,1,3,7])) (DN (SW 752 0 2 0 0 [0,1,3,7])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DN (SW 737 0 2 0 0 [0,1,3,6]))) (BP 2 (DN (SW 735 0 2 0 0 [0,1,3,6])) (DG 7 0))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [5,6,1])) (DN (SW 737 0 2 0 0 [0,1,3,6]))) (BP 2 (DN (SW 735 0 2 0 0 [0,1,3,6])) (DN (SW 752 0 2 0 0 [0,1,3,6])))) (BS 2 (DG 7 1) (DG 7 1)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 5963 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DN (SW 737 0 2 0 0 [0,1,3,5]))) (BP 2 (DN (SW 735 0 2 0 0 [0,1,3,5])) (DG 7 0))) (BS 2 (DG 6 1) (DG 6 1)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [5,6,1])) (DN (SW 990 2 0 0 0 [5,7,6,0,1]))) (BP 2 (DN (SW 743 2 0 0 0 [5,7,6,1])) (DG 7 0))) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 6 1)) (BS 2 (DG 4 0) (DG 4 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 0 0 0 [4,5,1])) (DG 6 1)) (BP 2 (DN (SW 287 1 0 0 0 [4,5,1])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DG 6 1)) (BP 2 (DN (SW 735 0 1 0 0 [0,1,2,5])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,7,1])) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 71 0 0 0 0 [0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 5966 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 0 0 0 [4,5,1])) (DG 7 0)) (BP 2 (DN (SW 287 1 0 0 0 [4,5,1])) (DG 7 0))) (BS 2 (DG 7 1) (DG 7 1))) (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DG 7 0)) (BP 2 (DN (SW 735 0 1 0 0 [0,1,2,5])) (DG 7 0))) (BS 2 (DG 7 1) (DG 7 1)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 71 0 0 0 0 [0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 0 1 0 0 [0,1,2])) (DG 6 1)) (BP 2 (DN (SW 383 0 1 0 0 [0,1,2])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DG 6 1)) (BP 2 (DN (SW 735 0 2 0 0 [0,1,3,7])) (DG 6 1))) (DG 5 0))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 168 0 0 0 0 [0,1,2])) (DR 4)) (DL 4)) (DG 2 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,7,1])) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 5969 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 0 1 0 0 [0,1,2])) (DG 6 1)) (BP 2 (DN (SW 383 0 1 0 0 [0,1,2])) (DG 6 1))) (BS 2 (DG 6 0) (DG 6 0))) (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DG 6 1)) (BP 2 (DN (SW 735 0 1 0 0 [0,1,2,4])) (DG 6 1))) (DG 5 0))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,7,1])) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 71 0 0 0 0 [0,4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [6,7,1])) (DG 5 1)) (BP 2 (DN (SW 383 0 1 0 0 [0,1,2])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [6,7,1])) (DG 5 1)) (BP 2 (DN (SW 307 2 1 0 0 [6,3,5])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 168 0 0 0 0 [0,1,2])) (DR 3)) (BP 2 (DN (SW 168 0 0 0 0 [0,1,2])) (DR 3))) (DG 2 0))))) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 5971 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [5,6,1])) (DG 7 0)) (BP 2 (DN (SW 383 0 1 0 0 [0,1,2])) (DG 7 0))) (BS 2 (DG 7 1) (DG 7 1))) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [5,6,1])) (DG 7 0)) (BP 2 (DN (SW 307 1 2 0 0 [3,5,7])) (DG 7 0))) (DG 4 0))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 168 0 0 0 0 [0,1,2])) (DG 5 0)) (BP 2 (DG 5 0) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4296 1 0 2 0 [3,4,6,0,1,2,7])) (DG 6 1)) (BP 2 (DG 7 0) (DG 6 1))) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DR 3)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1432 1 2 0 0 [0,2,4,5,1,6])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4297 1 0 2 0 [2,3,5,0,1,6,7])) (DG 5 1)) (BP 2 (DN (SW 4294 1 0 2 0 [2,3,5,0,1,6,7])) (DG 5 1))) (DR 2)) (BP 1 (DG 4 0) (DR 2))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DR 2)))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1808 1 2 0 0 [1,0,2,3,4,5,6])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1))
]
private theorem sl128_ok : checkNarSlice certNarTbl 5973 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4298 1 0 2 0 [2,3,5,0,1,6,7])) (DG 5 1)) (BP 2 (DG 7 0) (DG 5 1))) (DR 2)) (BP 1 (DG 4 0) (DR 2))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DR 2)))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1482 1 2 0 0 [1,0,3,4,5,6])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5815 0 2 1 0 [0,2,1,4,5,7,6,3])))) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 55 2 0 0 0 [4,6])))) (DR 0))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 55 2 0 0 0 [3,4])))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5816 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 55 1 0 0 0 [1,2])))))))) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl129_ok : checkNarSlice certNarTbl 5976 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 746 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 1505 0 2 0 0 [4,0,1,3,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DG 3 1) (DG 7 0)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3074 2 0 1 0 [5,6,7,0,1,4]))) (BP 2 (DG 3 1) (DN (SW 5775 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 4) (DF 2)) (SB (SW 201 0 0 0 0 [5,5,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 5784 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 5979 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2593 1 2 0 0 [6,4,7,2,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 594 1 2 0 0 [0,3,4,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 6 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 990 0 1 0 0 [0,1,2,3,4])) (DG 6 0))) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 6 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 5982 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 2 0 0 [3,4,7])) (DG 4 1)) (DG 4 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 383 2 0 0 0 [5,7,6])) (DG 4 1)) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 2 0 0 [3,4,7])) (DG 4 1)) (DG 4 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 1 0 0 0 [3,0,2])) (DG 4 1)) (DG 4 0)) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 168 2 0 0 0 [3,5,4])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 99 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5807 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5816 0 1 2 0 [0,1,2,3,4,5,6,7]))))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl132_ok : checkNarSlice certNarTbl 5984 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [5,7,3])) (DG 2 1)) (BP 2 (DN (SW 307 0 2 0 0 [0,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,2])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 42 1 0 0 0 [6,3])) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 3202 2 0 1 0 [5,7,6,1,2,4]))) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4393 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 4 0)) (BS 2 (BP 2 (DR 5) (DN (SW 3206 0 1 2 0 [0,1,2,3,4,7]))) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 1) (SB (SW 105 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl133_ok : checkNarSlice certNarTbl 5986 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3202 2 0 1 0 [5,7,6,1,2,4])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4393 0 1 2 0 [0,1,2,3,4,5,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 3206 0 1 2 0 [0,1,2,3,4,7])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 159 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1])) (DN (SW 1530 0 2 0 0 [0,1,3,5,6,7]))))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 5988 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1])) (DN (SW 1530 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,5,1,3])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 5991 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1])) (DN (SW 1530 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1])) (DN (SW 1530 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 207 0 0 0 0 [0,5,1,3])) (DN (SW 207 0 0 0 0 [0,5,1,3])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DG 6 0) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6)) (BS 2 (BP 2 (DG 6 0) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl136_ok : checkNarSlice certNarTbl 5993 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1])) (DN (SW 1526 1 0 0 0 [4,6,5,0,2,1]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,4,5,6]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 2 0 0 [0,1,3,5,6,7])) (DN (SW 1526 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1526 2 0 0 0 [5,7,6,0,3,1])) (DN (SW 1530 0 2 0 0 [0,1,3,5,6,7]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,5,1,3]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DG 6 0))) (DG 2 0))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5))
]
private theorem sl137_ok : checkNarSlice certNarTbl 5995 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 1) (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))))) (DG 2 0))))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 5998 sl138 = true := rfl

theorem nar_part11_ok : ∀ i, 5500 ≤ i → i < 6000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 5789
  · 
    by_cases h1 : i < 5641
    · 
      by_cases h2 : i < 5568
      · 
        by_cases h3 : i < 5534
        · 
          by_cases h4 : i < 5516
          · 
            by_cases h5 : i < 5508
            · 
              by_cases h6 : i < 5504
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 5504; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 5508; omega)
            · 
              by_cases h7 : i < 5512
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 5512; omega)
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 5516; omega)
          · 
            by_cases h8 : i < 5523
            · 
              by_cases h9 : i < 5519
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 5519; omega)
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 5523; omega)
            · 
              by_cases h10 : i < 5528
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 5528; omega)
              · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 5534; omega)
        · 
          by_cases h11 : i < 5551
          · 
            by_cases h12 : i < 5543
            · 
              by_cases h13 : i < 5539
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 5539; omega)
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 5543; omega)
            · 
              by_cases h14 : i < 5547
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 5547; omega)
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 5551; omega)
          · 
            by_cases h15 : i < 5556
            · 
              by_cases h16 : i < 5554
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 5554; omega)
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 5556; omega)
            · 
              by_cases h17 : i < 5560
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 5560; omega)
              · 
                by_cases h18 : i < 5564
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 5564; omega)
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 5568; omega)
      · 
        by_cases h19 : i < 5600
        · 
          by_cases h20 : i < 5584
          · 
            by_cases h21 : i < 5574
            · 
              by_cases h22 : i < 5571
              · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 5571; omega)
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 5574; omega)
            · 
              by_cases h23 : i < 5579
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 5579; omega)
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 5584; omega)
          · 
            by_cases h24 : i < 5592
            · 
              by_cases h25 : i < 5589
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 5589; omega)
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 5592; omega)
            · 
              by_cases h26 : i < 5596
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 5596; omega)
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 5600; omega)
        · 
          by_cases h27 : i < 5617
          · 
            by_cases h28 : i < 5609
            · 
              by_cases h29 : i < 5604
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 5604; omega)
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 5609; omega)
            · 
              by_cases h30 : i < 5614
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 5614; omega)
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 5617; omega)
          · 
            by_cases h31 : i < 5626
            · 
              by_cases h32 : i < 5622
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 5622; omega)
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 5626; omega)
            · 
              by_cases h33 : i < 5631
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 5631; omega)
              · 
                by_cases h34 : i < 5636
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 5636; omega)
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 5641; omega)
    · 
      by_cases h35 : i < 5718
      · 
        by_cases h36 : i < 5680
        · 
          by_cases h37 : i < 5661
          · 
            by_cases h38 : i < 5650
            · 
              by_cases h39 : i < 5645
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 5645; omega)
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 5650; omega)
            · 
              by_cases h40 : i < 5656
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 5656; omega)
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 5661; omega)
          · 
            by_cases h41 : i < 5671
            · 
              by_cases h42 : i < 5666
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 5666; omega)
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 5671; omega)
            · 
              by_cases h43 : i < 5676
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 5676; omega)
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 5680; omega)
        · 
          by_cases h44 : i < 5697
          · 
            by_cases h45 : i < 5688
            · 
              by_cases h46 : i < 5684
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 5684; omega)
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 5688; omega)
            · 
              by_cases h47 : i < 5692
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 5692; omega)
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 5697; omega)
          · 
            by_cases h48 : i < 5706
            · 
              by_cases h49 : i < 5702
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 5702; omega)
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 5706; omega)
            · 
              by_cases h50 : i < 5710
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 5710; omega)
              · 
                by_cases h51 : i < 5713
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 5713; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 5718; omega)
      · 
        by_cases h52 : i < 5756
        · 
          by_cases h53 : i < 5737
          · 
            by_cases h54 : i < 5728
            · 
              by_cases h55 : i < 5723
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 5723; omega)
              · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 5728; omega)
            · 
              by_cases h56 : i < 5733
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 5733; omega)
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 5737; omega)
          · 
            by_cases h57 : i < 5744
            · 
              by_cases h58 : i < 5740
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 5740; omega)
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 5744; omega)
            · 
              by_cases h59 : i < 5749
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 5749; omega)
              · 
                by_cases h60 : i < 5752
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 5752; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 5756; omega)
        · 
          by_cases h61 : i < 5773
          · 
            by_cases h62 : i < 5765
            · 
              by_cases h63 : i < 5760
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 5760; omega)
              · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 5765; omega)
            · 
              by_cases h64 : i < 5769
              · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 5769; omega)
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 5773; omega)
          · 
            by_cases h65 : i < 5778
            · 
              by_cases h66 : i < 5775
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 5775; omega)
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 5778; omega)
            · 
              by_cases h67 : i < 5782
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 5782; omega)
              · 
                by_cases h68 : i < 5785
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 5785; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 5789; omega)
  · 
    by_cases h69 : i < 5903
    · 
      by_cases h70 : i < 5848
      · 
        by_cases h71 : i < 5817
        · 
          by_cases h72 : i < 5803
          · 
            by_cases h73 : i < 5797
            · 
              by_cases h74 : i < 5793
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 5793; omega)
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 5797; omega)
            · 
              by_cases h75 : i < 5800
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 5800; omega)
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 5803; omega)
          · 
            by_cases h76 : i < 5809
            · 
              by_cases h77 : i < 5806
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 5806; omega)
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 5809; omega)
            · 
              by_cases h78 : i < 5813
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 5813; omega)
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 5817; omega)
        · 
          by_cases h79 : i < 5832
          · 
            by_cases h80 : i < 5825
            · 
              by_cases h81 : i < 5821
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 5821; omega)
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 5825; omega)
            · 
              by_cases h82 : i < 5828
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 5828; omega)
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 5832; omega)
          · 
            by_cases h83 : i < 5839
            · 
              by_cases h84 : i < 5836
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 5836; omega)
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 5839; omega)
            · 
              by_cases h85 : i < 5841
              · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 5841; omega)
              · 
                by_cases h86 : i < 5845
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 5845; omega)
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 5848; omega)
      · 
        by_cases h87 : i < 5872
        · 
          by_cases h88 : i < 5857
          · 
            by_cases h89 : i < 5852
            · 
              by_cases h90 : i < 5851
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 5851; omega)
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 5852; omega)
            · 
              by_cases h91 : i < 5853
              · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 5853; omega)
              · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 5857; omega)
          · 
            by_cases h92 : i < 5864
            · 
              by_cases h93 : i < 5861
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 5861; omega)
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 5864; omega)
            · 
              by_cases h94 : i < 5868
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 5868; omega)
              · 
                by_cases h95 : i < 5871
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 5871; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 5872; omega)
        · 
          by_cases h96 : i < 5883
          · 
            by_cases h97 : i < 5877
            · 
              by_cases h98 : i < 5873
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 5873; omega)
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 5877; omega)
            · 
              by_cases h99 : i < 5880
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 5880; omega)
              · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 5883; omega)
          · 
            by_cases h100 : i < 5891
            · 
              by_cases h101 : i < 5886
              · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 5886; omega)
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 5891; omega)
            · 
              by_cases h102 : i < 5895
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 5895; omega)
              · 
                by_cases h103 : i < 5900
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 5900; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 5903; omega)
    · 
      by_cases h104 : i < 5953
      · 
        by_cases h105 : i < 5928
        · 
          by_cases h106 : i < 5918
          · 
            by_cases h107 : i < 5911
            · 
              by_cases h108 : i < 5907
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 5907; omega)
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 5911; omega)
            · 
              by_cases h109 : i < 5915
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 5915; omega)
              · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 5918; omega)
          · 
            by_cases h110 : i < 5922
            · 
              by_cases h111 : i < 5920
              · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 5920; omega)
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 5922; omega)
            · 
              by_cases h112 : i < 5925
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 5925; omega)
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 5928; omega)
        · 
          by_cases h113 : i < 5941
          · 
            by_cases h114 : i < 5936
            · 
              by_cases h115 : i < 5932
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 5932; omega)
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 5936; omega)
            · 
              by_cases h116 : i < 5939
              · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 5939; omega)
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 5941; omega)
          · 
            by_cases h117 : i < 5945
            · 
              by_cases h118 : i < 5943
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 5943; omega)
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 5945; omega)
            · 
              by_cases h119 : i < 5948
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 5948; omega)
              · 
                by_cases h120 : i < 5951
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 5951; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 5953; omega)
      · 
        by_cases h121 : i < 5979
        · 
          by_cases h122 : i < 5966
          · 
            by_cases h123 : i < 5960
            · 
              by_cases h124 : i < 5955
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 5955; omega)
              · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 5960; omega)
            · 
              by_cases h125 : i < 5963
              · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 5963; omega)
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 5966; omega)
          · 
            by_cases h126 : i < 5971
            · 
              by_cases h127 : i < 5969
              · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 5969; omega)
              · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 5971; omega)
            · 
              by_cases h128 : i < 5973
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 5973; omega)
              · 
                by_cases h129 : i < 5976
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 5976; omega)
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 5979; omega)
        · 
          by_cases h130 : i < 5988
          · 
            by_cases h131 : i < 5984
            · 
              by_cases h132 : i < 5982
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 5982; omega)
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 5984; omega)
            · 
              by_cases h133 : i < 5986
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 5986; omega)
              · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 5988; omega)
          · 
            by_cases h134 : i < 5993
            · 
              by_cases h135 : i < 5991
              · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 5991; omega)
              · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 5993; omega)
            · 
              by_cases h136 : i < 5995
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 5995; omega)
              · 
                by_cases h137 : i < 5998
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 5998; omega)
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 6000; omega)

end NarP11

end XYXAvoid
