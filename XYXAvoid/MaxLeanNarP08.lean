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
# Shared Narayana Library Verification Part 8 (states 4000..4499)
-/

@[expose] public section

namespace XYXAvoid

section NarP08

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 2848 0 1 2 0 [0,1,2,4,5,6])) (DG 5 0))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 3825 0 1 2 0 [0,1,2,3,4,5,6])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 3822 0 1 2 0 [0,1,2,3,4,5,6])) (DG 4 1))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 2334 0 1 2 0 [0,1,2,3,5]))) (BP 2 (DG 6 0) (DG 6 0)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 38 0 0 0 0 [0,3])) (DF 6) (DF 3) (DF 3) (DF 6) (DF 6) (DF 6) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 5) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 0) (SB (SW 44 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2334 0 1 2 0 [0,1,2,3,5])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 5) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl0_ok : checkNarSlice certNarTbl 4000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2845 0 1 2 0 [0,1,2,4,5,6])) (DG 6 0)) (DL 5))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 38 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2847 0 1 2 0 [0,1,2,4,5,6])) (DG 5 0)) (BP 2 (DG 6 0) (DG 5 0)))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (SB (SW 38 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 4) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2845 0 1 2 0 [0,1,2,4,5,6])) (DG 6 0)) (DL 5)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 2847 0 1 2 0 [0,1,2,4,5,6]))) (BP 2 (DG 6 0) (DG 6 0))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 1142 0 1 0 0 [5,0,1,2,3,4])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2336 0 1 2 0 [0,1,2,5,6])) (DN (SW 2335 0 1 2 0 [0,1,2,4,5]))) (DL 5)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 82 0 0 0 0 [5,0,1])) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl1_ok : checkNarSlice certNarTbl 4005 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2847 0 1 2 0 [0,1,2,4,5,6])) (DG 5 0)) (BP 2 (DG 6 0) (DG 5 0))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2335 0 1 2 0 [0,1,2,4,5])) (DG 5 0)) (DL 5)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 5 0)) (DG 5 1)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 452 0 1 0 0 [1,2,3]))) (DG 5 1)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 236 1 0 0 0 [4,0,2]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 61 0 0 0 0 [1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 5) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl2_ok : checkNarSlice certNarTbl 4010 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 621 0 1 0 0 [0,1,2,4]))) (DL 6)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 38 1 0 0 0 [3,5])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (SB (SW 31 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 621 0 1 0 0 [0,1,2,3]))) (DL 4)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 31 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 6 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 5 0)) (DG 5 1)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [5,0,1])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl3_ok : checkNarSlice certNarTbl 4015 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 6 0)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 6 0)) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 4) (DF 0) (SB (SW 8 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8 2 0 0 0 [1,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 308 1 0 0 0 [3,4,0]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 140 1 0 0 0 [5,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 140 1 0 0 0 [0,2,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 308 1 2 0 0 [3,4,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 140 1 0 0 0 [5,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 140 1 0 0 0 [0,2,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 334 2 1 0 0 [5,4,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 198 0 0 0 0 [0,5,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl4_ok : checkNarSlice certNarTbl 4020 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 308 1 0 0 0 [2,3,0]))) (DG 4 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 140 1 0 0 0 [0,1,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 140 1 0 0 0 [5,2,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 283 2 0 0 0 [4,5,0])) (DR 4)) (DL 4))) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 405 0 1 0 0 [4,1,5])) (DF 4) (DF 4) (DF 4)) (SB (SW 198 0 0 0 0 [0,2,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 198 1 0 0 0 [1,0,0,2])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 334 0 2 0 0 [0,4,6])) (DG 4 0)) (DG 4 1))) (DG 1 0))) (DL 0))) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 70 1 0 0 0 [0,1,2])) (DG 3 0)) (DG 4 1))) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 198 0 0 0 0 [0,2,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 4) (DF 4) (DF 6) (DF 4) (SB (SW 405 0 1 0 0 [4,1,5])) (DF 4) (DF 4) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 2126 2 0 1 0 [4,6,5,3])) (DG 3 1)) (DL 4))) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 82 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (SB (SW 31 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))
]
private theorem sl5_ok : checkNarSlice certNarTbl 4024 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2126 2 0 1 0 [4,6,5,3])) (DG 3 1)) (DL 4)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 31 0 0 0 0 [0,1])) (DF 1) (DF 2) (DF 1) (SB (SW 82 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 952 1 2 0 0 [1,3,4,5,6])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 616 2 0 0 0 [5,6,0,2])) (DG 2 1)) (DL 5))) (DL 3))) (DL 0))) (SB (SW 35 0 0 0 0 [0,1])) (DF 3) (DF 3) (SB (SW 31 2 0 0 0 [4,3])) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 82 2 0 0 0 [1,4,5])) (DF 0) (DF 0) (SB (SW 31 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 626 1 0 0 0 [2,4,3,1]))) (DL 6)) (DG 1 1)) (DL 2))) (DL 0))) (SB (SW 38 1 0 0 0 [2,5])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (SB (SW 38 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 4) (DF 1) (SB (SW 69 0 0 0 0 [2,0,1])) (DF 1) (DF 2) (DF 4))
]
private theorem sl6_ok : checkNarSlice certNarTbl 4028 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3840 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (DL 0))) (SB (SW 1773 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 1269 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 41 0 0 0 0 [0,3])) (DF 4) (DF 4) (DF 1)) (SB (SW 728 2 1 0 0 [1,5,0,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1093 1 2 0 0 [0,3,1,5,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2029 2 0 1 0 [5,6,1]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 1009 0 1 0 0 [0,5,1,6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 69 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 34 0 0 0 0 [0,3])) (DF 1) (DF 4) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 516 1 2 0 0 [3,4,5,6]))) (DG 2 0))))) (DL 0))) (SB (SW 1158 1 2 0 0 [0,0,3,4,1,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 516 1 2 0 0 [0,3,4,5]))) (DL 1))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl7_ok : checkNarSlice certNarTbl 4032 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1988 1 2 0 0 [4,3,5])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2603 0 2 1 0 [2,1,5,6,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 69 0 0 0 0 [3,0,1])) (DF 1) (DF 4) (DF 1) (SB (SW 584 0 2 0 0 [3,2,4,6])) (DF 1) (DF 1) (DF 4)) (SB (SW 582 1 2 0 0 [0,3,1,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2029 2 0 1 0 [5,6,1]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 675 0 1 0 0 [0,5,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2603 0 2 1 0 [2,1,5,6,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3805 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 380 0 2 0 0 [3,2,4]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 225 0 2 0 0 [3,4,5]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl8_ok : checkNarSlice certNarTbl 4035 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3828 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [5,2,1,6,4]))) (DG 1 0))) (DL 0)))) (DF 2)) (SB (SW 954 0 2 0 0 [3,3,1,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3839 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1772 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1594 0 1 0 0 [5,5,2,1,6,3,4]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1594 0 2 0 0 [3,3,1,2,4,5,6]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1585 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 626 1 2 0 0 [1,3,4,6])) (DG 4 1)) (DL 5)) (DG 2 0)) (DL 1))) (DL 0))) (DF 3) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (DL 1) (DL 0)))) (DF 1) (DF 1) (DF 3)) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 143 1 0 0 0 [1,5,3])) (DF 4) (DF 5) (DF 4))
]
private theorem sl9_ok : checkNarSlice certNarTbl 4039 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 1 2 0 0 [1,3,4,6])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 2 0)) (DL 1))) (DL 0))) (DF 3) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (DL 1) (DL 0)))) (DF 1) (DF 1) (DF 3)) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 143 1 0 0 0 [1,5,3])) (DF 4) (DF 6) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 625 1 2 0 0 [1,3,4,6])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DG 2 0)) (DL 1))) (DL 0))) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 309 0 1 0 0 [0,1,3]))) (BP 2 (DG 2 1) (DG 6 0))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 36 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (SB (SW 140 0 0 0 0 [5,0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 278 0 2 0 0 [0,2,6])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 278 0 2 0 0 [0,2,6])) (DG 6 0)) (DG 2 0)) (DR 3))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 140 0 0 0 0 [3,0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 4042 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2129 0 2 1 0 [0,2,1,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3817 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3865 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3865 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3816 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (SB (SW 1783 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1)) (DL 6)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 627 0 1 0 0 [0,1,2,5]))) (DG 3 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 143 0 0 0 0 [0,4,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl11_ok : checkNarSlice certNarTbl 4046 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 627 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 143 0 0 0 0 [0,4,1])) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2259 2 0 1 0 [6,0,3,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 0 2 0 0 0 [4,1])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 2339 0 2 1 0 [0,2,1,6,5]))) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0)))) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (DL 2))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 2339 0 2 1 0 [0,2,1,6,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0)))) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl12_ok : checkNarSlice certNarTbl 4049 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2339 0 2 1 0 [0,2,1,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0)))) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (DL 2))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2339 0 2 1 0 [0,2,1,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0)))) (DF 1) (DF 4) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2342 0 2 1 0 [0,2,1,6,3])) (DG 2 1)) (BP 2 (DN (SW 2341 0 2 1 0 [0,2,1,6,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3847 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3846 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1562 1 0 0 0 [6,4,3,5,1,2])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1758 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 510 0 2 0 0 [1,2,6])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1))
]
private theorem sl13_ok : checkNarSlice certNarTbl 4053 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 3866 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 792 0 1 0 0 [2,1,3,4])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 792 0 2 0 0 [1,2,5,6])) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 704 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3867 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3865 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3865 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3863 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1783 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl14_ok : checkNarSlice certNarTbl 4056 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2327 1 2 0 0 [1,3,4,5,6])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (SB (SW 141 1 0 0 0 [0,2,1])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 4) (DF 5) (DF 2)) (DF 3) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 146 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 4) (DF 6) (DF 6) (SB (SW 578 0 1 0 0 [4,1,2,5])) (DF 4) (DF 4) (DF 6)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3840 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (DL 0))) (DF 4) (SB (SW 1269 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 4) (DF 4) (DF 1)) (SB (SW 1773 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 728 2 1 0 0 [1,5,0,2])) (DF 0) (DF 2) (DF 1) (DF 2) (DF 0) (DF 0) (SB (SW 1093 1 2 0 0 [0,3,1,5,4])))
]
private theorem sl15_ok : checkNarSlice certNarTbl 4058 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3834 0 2 1 0 [0,2,1,5,6,3,4]))))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 2) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3841 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 1193 0 2 0 0 [3,3,1,2,4,5]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1)) (SB (SW 1562 1 0 0 0 [6,4,3,5,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 2) (DF 1) (DF 2) (DF 0) (DF 0) (SB (SW 1490 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 2132 0 2 1 0 [0,2,1,6])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 3845 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 1012 0 2 0 0 [3,3,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 1) (DF 3) (DF 0) (DF 0) (DF 2))
]
private theorem sl16_ok : checkNarSlice certNarTbl 4062 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3835 0 2 1 0 [0,2,1,5,6,3,4])))) (DG 1 1)))) (DL 0))) (DF 1) (SB (SW 642 0 2 0 0 [3,2,5,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2342 0 2 1 0 [0,2,1,6,3])) (DG 2 1)) (BP 2 (DN (SW 2341 0 2 1 0 [0,2,1,6,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3847 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3846 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1562 1 0 0 0 [6,4,3,5,1,2])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1758 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 510 0 2 0 0 [1,2,6])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3828 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [5,2,1,6,4]))) (DG 1 0))) (DL 0)))) (DF 2)) (SB (SW 954 0 2 0 0 [3,3,1,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl17_ok : checkNarSlice certNarTbl 4065 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3827 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)))) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1770 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 5) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3830 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 405 0 1 0 0 [5,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1071 2 0 0 0 [4,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 1071 2 1 0 0 [1,4,0,3,2])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3829 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 614 0 1 0 0 [5,5,1,6]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 724 0 2 0 0 [3,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 724 1 2 0 0 [0,2,3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3831 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1730 0 1 0 0 [5,5,2,1,6,3,4])) (DG 4 0)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1466 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 745 1 2 0 0 [0,2,3,5])) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl18_ok : checkNarSlice certNarTbl 4068 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3838 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 472 0 1 0 0 [2,1,4])) (DG 1 1)))) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 472 0 2 0 0 [1,2,6])) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (SB (SW 1120 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3837 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 1375 0 2 0 0 [3,3,1,2,4,5])) (DG 2 1)))) (DL 0)))) (DF 1)) (DF 2) (SB (SW 373 0 1 0 0 [5,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3832 0 1 2 0 [0,1,2,3,4,5,6]))))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3833 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 1596 0 1 0 0 [5,5,2,1,6,3,4]))))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl19_ok : checkNarSlice certNarTbl 4072 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3836 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 3) (DF 0) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 773 1 2 0 0 [0,2,3,1])) (DR 1))) (DR 0))))) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 792 0 1 0 0 [2,1,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 0 2 0 0 [1,2,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3839 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1594 0 1 0 0 [5,5,2,1,6,3,4]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1594 0 2 0 0 [3,3,1,2,4,5,6]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1585 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3849 0 1 2 3 [0,1,2,3,4,5,6])) (DG 4 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (SB (SW 1776 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 1776 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1355 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl20_ok : checkNarSlice certNarTbl 4076 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3850 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1776 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1743 0 1 0 0 [0,5,2,1,6,3,4])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 1777 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1354 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3852 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1777 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1744 0 1 0 0 [0,5,2,1,6,3,4]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1777 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1744 0 2 0 0 [0,3,1,2,4,5,6]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1474 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl21_ok : checkNarSlice certNarTbl 4079 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3856 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3854 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 409 0 1 0 0 [5,1,6])) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1770 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1459 2 0 0 0 [4,6,5,3,2,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1459 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3855 0 1 2 0 [0,1,2,3,4,5,6]))) (BP 2 (DG 2 1) (DN (SW 3853 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1074 0 1 0 0 [5,2,1,6,3])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1782 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl22_ok : checkNarSlice certNarTbl 4081 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3858 0 1 2 0 [0,1,2,3,4,5,6]))) (BP 2 (DG 2 1) (DN (SW 3857 0 1 2 0 [0,1,2,3,4,5,6])))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 3862 0 2 1 0 [0,2,1,5,6,3,4])))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 1336 0 1 0 0 [5,5,2,1,6,3])) (DG 4 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 6) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1782 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1552 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 3866 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 792 0 1 0 0 [2,1,3,4])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 792 0 2 0 0 [1,2,5,6])) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 704 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 3862 0 2 1 0 [0,2,1,5,6,3,4])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 373 0 2 0 0 [3,2,6])))) (DG 1 0)) (DL 0)))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 337 1 2 0 0 [0,2,3])) (DF 0) (DF 0) (DF 1))
]
private theorem sl23_ok : checkNarSlice certNarTbl 4083 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DN (SW 3860 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1127 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 3864 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 3861 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1337 0 2 0 0 [3,3,1,2,4,5])) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1782 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 356 1 2 0 0 [0,3,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl24_ok : checkNarSlice certNarTbl 4086 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3867 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3865 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3865 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 2 (DN (SW 3863 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1783 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1772 0 1 0 0 [5,5,2,1,6,3,4])) (DG 1 1)) (DL 6)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,5,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1772 0 2 0 0 [3,3,1,2,4,5,6])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2100 1 0 2 0 [4,5,6,3])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 2 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 395 1 0 0 0 [3,2,1])) (DR 5)) (DG 4 0)) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 45 2 0 0 0 [3,4])) (DF 1) (DF 1) (DF 0) (DF 6) (DF 0) (DF 1) (DF 1))
]
private theorem sl25_ok : checkNarSlice certNarTbl 4088 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 2968 0 1 2 0 [0,1,3,4,5,6]))) (DG 4 0))))) (DL 2))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 4114 0 2 1 0 [0,2,1,4,6,5,3]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DN (SW 1412 0 1 0 0 [0,4,2,1,5,3])))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (BP 2 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2020 2 1 0 0 [6,5,3])) (DG 2 1)) (BP 2 (DN (SW 3363 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2590 1 2 0 0 [4,3,5,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1421 0 1 0 0 [0,2,1,6,3,4])) (DF 2) (DF 2) (SB (SW 721 0 1 0 0 [5,6,6,3])) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1421 0 2 0 0 [0,1,2,4,5,6])) (DF 1) (DF 1) (SB (SW 721 0 2 0 0 [3,4,4,5])) (DF 1) (DF 1) (DF 1)) (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (DF 1) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1) (DF 1))
]
private theorem sl26_ok : checkNarSlice certNarTbl 4091 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2840 1 0 2 0 [4,5,2,1,3,6])) (DG 3 1)) (DG 6 1)) (BS 2 (DG 6 1) (DG 6 1))) (DL 4))) (DL 1))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 6) (DL 4))) (DL 1)))) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2836 1 0 2 0 [2,4,3,1,6,5])) (DG 5 0)) (DG 6 1)) (BS 2 (DG 6 1) (DG 6 1))) (DL 2))) (DL 1))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 82 1 0 0 0 [6,2,4])) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 5)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 6 1)) (BS 2 (DG 3 0) (BP 2 (DR 4) (DN (SW 4089 0 2 1 0 [0,1,3,2,4,5,6]))))))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 396 1 0 0 0 [3,5,4])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 71 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,4])) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 2517 1 0 2 0 [3,4,2,5,6])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 180 1 0 0 0 [2,0,2,3])) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,5])) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl27_ok : checkNarSlice certNarTbl 4094 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 615 1 2 0 0 [2,3,4,6])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DL 2))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2))))) (SB (SW 82 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 383 2 0 0 0 [4,6,5])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 735 2 0 0 0 [4,6,5,2])) (DG 2 1))) (DG 1 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 71 2 0 0 0 [3,1,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2628 1 0 2 0 [3,4,5,1,2,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2327 1 2 0 0 [1,3,4,5,6])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1))))) (SB (SW 1008 2 1 0 0 [4,0,3,2,1])) (DF 0) (DF 0) (SB (SW 141 1 0 0 0 [0,2,1])) (DF 0) (DF 2) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl28_ok : checkNarSlice certNarTbl 4099 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [6,3])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 523 0 1 0 0 [0,1,2,4])) (DR 5)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DN (SW 66 0 0 0 0 [1,2])) (DR 4)) (DG 3 0)) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 497 0 1 0 0 [1,2,3])) (DG 4 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 230 2 0 0 0 [5,6,0])) (DG 4 1))) (DG 3 0))) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 218 0 2 0 0 [1,5]))) (BP 2 (DG 5 0) (DG 6 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 466 2 0 0 0 [6,4,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl29_ok : checkNarSlice certNarTbl 4103 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 466 2 0 0 0 [6,5,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (BP 2 (DG 4 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 3 0))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 686 2 0 0 0 [3,5,4,0])) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 466 2 0 0 0 [6,4,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 3 0))) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 336 1 0 0 0 [2,4,3])) (DG 5 0)) (DG 5 1)) (BS 2 (BP 2 (DN (SW 313 0 1 0 0 [0,2,3])) (DG 5 0)) (DG 5 1))) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (SB (SW 584 1 0 0 0 [6,3,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl30_ok : checkNarSlice certNarTbl 4107 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 211 0 1 0 0 [0,1])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 234 0 2 0 0 [0,2,5])) (DG 2 1))))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (SB (SW 1120 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 466 1 0 0 0 [4,3,1])) (DG 5 0)) (DG 6 1)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 71 1 0 0 0 [2,6,4])) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2605 0 1 2 0 [1,2,3,5,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 1504 1 2 0 0 [0,3,2,1,1,5])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (SB (SW 1412 0 2 0 0 [0,3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl31_ok : checkNarSlice certNarTbl 4111 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3401 0 1 2 0 [1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 683 0 2 0 0 [0,3,2,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3491 1 2 0 0 [2,4,5,3,6,0,1])) (DG 6 0)) (DG 5 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 3505 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 3450 0 2 1 0 [2,1,5,6,3,4])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1127 0 2 0 0 [3,1,2,4,6])) (DG 2 1))) (DR 0))))) (DF 1)) (DF 2) (SB (SW 473 1 0 0 0 [4,3,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 473 1 2 0 0 [2,3,4])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 4 0)) (DG 4 1)) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (DG 4 1)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl32_ok : checkNarSlice certNarTbl 4115 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [3,5])) (DG 6 0)) (BP 2 (DN (SW 2631 1 0 2 0 [1,3,2,4,0,6])) (DG 6 0))) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 99 1 0 0 0 [5,1,4])) (DF 4) (DF 4) (SB (SW 12 1 0 0 0 [1,5])) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 218 1 2 0 0 [3,5]))) (BP 2 (DG 5 0) (DG 6 0))) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 70 1 0 0 0 [2,0,4])) (DF 1) (DF 1) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1)) (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 148 1 0 0 0 [0,2,4])) (DF 1) (DF 1) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 1))
]
private theorem sl33_ok : checkNarSlice certNarTbl 4119 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 328 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 71 1 0 0 0 [6,3,4])) (DG 1 1)) (DL 6))) (DL 5))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 821 1 2 0 0 [0,2,3,1,5])) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 5 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 70 1 0 0 0 [2,0,4])) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 1 2 0 0 [5,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 317 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 530 1 2 0 0 [0,2,4,1])) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 4123 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 466 1 0 0 0 [4,3,2])) (DG 6 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 469 1 0 0 0 [4,3,1])) (DG 6 0))) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 550 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 552 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 563 1 0 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 245 0 1 0 0 [0,1,5])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 1) (DF 1) (SB (SW 70 1 0 0 0 [2,0,4])) (DF 1) (SB (SW 70 1 0 0 0 [2,0,4])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 4 0))) (DR 0)))) (SB (SW 38 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 38 0 0 0 0 [6,1])) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 4126 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 317 0 2 0 0 [0,3,5])) (DR 5)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 317 0 2 0 0 [0,3,5])) (DR 5)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 317 0 2 0 0 [0,3,5])) (DR 5)) (DG 3 0)) (DG 4 0))) (DR 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,3,6])) (DG 5 1)) (BP 2 (DN (SW 322 0 2 0 0 [0,3,6])) (DG 5 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,3,6])) (DR 6)) (BP 2 (DN (SW 322 0 2 0 0 [0,3,6])) (DR 6))) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,3,6])) (DR 6)) (BP 2 (DN (SW 322 0 2 0 0 [0,3,6])) (DR 6))) (DG 4 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 4129 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DR 4))) (DR 0)))) (SB (SW 12 1 0 0 0 [6,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 0)) (BP 2 (DG 3 1) (DG 6 0))) (DR 4))) (DR 0)))) (DF 5) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DG 5 0) (DG 6 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 38 0 0 0 0 [4,1])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 4133 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 317 0 2 0 0 [0,3,5])) (DR 5)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 1 0 0 [0,2,4])) (DG 5 1)) (BP 2 (DN (SW 322 0 2 0 0 [0,3,6])) (DG 5 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 322 0 1 0 0 [0,2,4])) (DG 5 1)) (BP 2 (DN (SW 322 0 1 0 0 [0,2,4])) (DG 5 1))) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 0 1 0 0 [0,2,3])) (DG 4 1)) (DG 4 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 322 0 1 0 0 [0,2,3])) (DG 4 1)) (DG 4 0)) (DR 3))) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3933 0 1 2 0 [0,1,2,3,4,5,6])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DL 3)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 746 2 0 0 0 [4,6,5,1])) (DG 5 0))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 4138 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2147 0 1 2 0 [0,1,2,4])) (DG 2 1)) (BP 2 (DN (SW 2227 0 1 2 0 [1,2,4,6])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 323 0 2 0 0 [0,2,5])) (DR 5)) (BP 2 (DN (SW 322 0 2 0 0 [0,2,5])) (DR 5))) (DG 3 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2008 2 0 1 0 [5,6,1]))) (BP 2 (DG 2 1) (DN (SW 2214 2 0 1 0 [5,6,2,1])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (SB (SW 12 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 328 2 0 0 0 [4,5,0])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 328 2 0 0 0 [4,5,0])) (DG 2 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl39_ok : checkNarSlice certNarTbl 4143 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 297 0 2 0 0 [0,2,4]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 3 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 12 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 5 0) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 4 1))) (DG 3 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 0))))) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 4 1))) (DG 3 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 0))))) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1970 1 2 0 0 [3,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 4146 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,1,3])) (DG 5 0)) (BP 2 (DN (SW 287 0 1 0 0 [0,1,3])) (DG 5 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [4,6,3])) (DG 5 0)) (BP 2 (DN (SW 307 0 2 0 0 [0,4,5])) (DG 5 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 42 1 0 0 0 [5,3])) (DG 1 1))) (DR 4)) (DL 4)))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,2])) (DG 4 0)) (BP 2 (DG 4 0) (DG 4 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 0) (DF 5) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 753 1 0 0 0 [3,5,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 751 1 0 0 0 [3,5,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 752 1 0 0 0 [3,5,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [2,0,4])) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl41_ok : checkNarSlice certNarTbl 4150 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,1,3])) (DG 5 0)) (BP 2 (DN (SW 287 0 1 0 0 [0,1,3])) (DG 5 0))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [4,6,3])) (DG 5 0)) (BP 2 (DN (SW 307 0 2 0 0 [0,4,5])) (DG 5 0))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,2])) (DG 4 0)) (BP 2 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0)))) (DF 0) (DF 2) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 595 1 0 0 0 [5,3,2,4])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 0 0 0 [4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 2 0 0 0 [4,6,5]))) (DL 4))) (BP 1 (DG 2 0) (DG 2 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 4 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 701 1 0 0 0 [3,5,4,1]))) (DG 6 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (SB (SW 0 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 690 0 2 0 0 [0,2,5,6])) (DG 6 0)) (DG 2 0))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 4152 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 462 1 0 0 0 [3,2,1])) (DG 4 1)))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 944 0 1 0 0 [0,5,1,6,3])) (DF 4)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 460 2 1 0 0 [6,5,2])) (DN (SW 329 0 1 0 0 [0,1,2])))) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 782 1 2 0 0 [2,3,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 463 2 1 0 0 [6,5,3]))) (DL 4)))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 2) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 514 0 2 0 0 [0,1,5,6])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl43_ok : checkNarSlice certNarTbl 4156 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2013 2 0 1 0 [6,2,5])) (DG 5 1)) (BP 2 (DN (SW 2025 1 0 2 0 [4,5,3])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1043 0 2 0 0 [4,0,1,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2013 2 0 1 0 [6,2,5]))) (BP 2 (DG 3 1) (DN (SW 2025 1 0 2 0 [4,5,3])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 856 2 0 0 0 [5,4,0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3478 0 1 2 0 [0,1,2,3,4,5,6])) (DN (SW 2619 0 1 2 0 [0,1,2,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 873 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3478 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 921 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (SB (SW 873 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl44_ok : checkNarSlice certNarTbl 4160 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2776 0 1 2 0 [0,1,2,4,5,6])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2774 0 2 1 0 [0,1,3,2,5,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 6 0))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 5) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,3])) (DG 6 0))) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 5) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 5 0))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 5 0))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 4164 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DN (SW 597 0 1 0 0 [0,1,2,4]))))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 5) (DF 6) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3745 0 1 2 0 [0,1,2,3,4,5,6]))))) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 3746 0 1 2 0 [0,1,2,3,4,5,6]))))) (BP 1 (DG 2 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 922 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2779 0 2 1 0 [0,1,3,4,5,6])))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3750 0 1 2 0 [0,1,2,3,4,5,6])))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 4170 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 469 1 0 0 0 [5,4,1])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 4 1) (DN (SW 3751 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2767 0 1 2 0 [0,1,2,3,4,6]))) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 0 0 0 0 [0,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 3303 1 2 0 0 [2,4,3,5,6,1]))) (DG 4 0))) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1987 2 0 1 0 [4,5,1])) (DN (SW 2089 2 0 1 0 [4,5,1]))) (DG 2 0)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 83 0 0 0 0 [4,0,0])) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 954 1 2 0 0 [3,3,4,5,6])))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 4176 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2171 1 2 0 0 [3,5,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3123 1 2 0 0 [2,4,5,3,6,1])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3124 1 2 0 0 [2,4,5,3,6,1])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 273 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 4 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 273 0 1 0 0 [0,1,3]))) (DG 4 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3754 0 1 2 0 [0,1,2,3,4,5,6])) (DR 5)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 4182 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2780 0 1 2 0 [0,1,2,3,4,6]))) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 30 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 483 2 1 0 0 [6,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2319 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 181 0 0 0 0 [5,5,0,1])) (DF 3) (DF 6) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 3 1)) (BP 2 (DG 5 1) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 574 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 6 0) (DG 3 1)))))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 6) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 5) (DF 4) (DF 4) (DF 2)) (SB (SW 54 2 0 0 0 [1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 4188 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 3 1)) (BP 2 (DG 5 1) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 574 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 0) (DG 3 1))) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 6) (DF 3)) (DF 4) (SB (SW 55 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 5) (DF 4) (DF 4) (DF 2)) (SB (SW 54 2 0 0 0 [1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 574 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 491 0 1 0 0 [3,2,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 569 1 0 0 0 [4,6,0,2])) (DR 6)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 4192 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,3,4])) (DG 5 0)) (DG 5 1)) (BS 2 (DG 6 1) (DG 5 1))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 5 1) (DG 5 1))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1781 0 1 0 0 [5,0,1,2,6,3,4])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2685 0 1 2 0 [0,1,2,3,4,6])) (DN (SW 2280 0 1 2 0 [0,2,3,4,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3625 0 2 1 0 [0,1,3,2,6,4,5])) (DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 583 1 0 0 0 [4,5,0,1])) (DN (SW 583 1 0 0 0 [4,5,0,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 926 0 1 0 0 [0,1,2,4,5])) (DN (SW 926 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2703 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3))
]
private theorem sl51_ok : checkNarSlice certNarTbl 4196 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 251 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 686 1 0 0 0 [6,4,3,5])) (DF 2) (DF 2) (SB (SW 686 1 0 0 0 [6,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 273 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 4 0)) (DG 1 1)))) (DL 0))) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 71 1 0 0 0 [2,6,3])) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl52_ok : checkNarSlice certNarTbl 4199 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,2])) (DG 5 0)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,2])) (DG 5 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 966 0 1 0 0 [0,4,1,5,2])) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2709 0 1 2 0 [0,1,2,3,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 358 0 1 0 0 [5,1,4])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2833 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (SB (SW 1223 2 0 0 0 [5,6,4,0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1223 2 0 0 0 [5,6,4,0,3,1]))) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2834 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1331 0 2 0 0 [0,4,1,3,5,6])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (DL 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl53_ok : checkNarSlice certNarTbl 4203 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 5 0)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (SB (SW 1223 1 0 0 0 [6,3,5,0,2,1])) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1223 1 0 0 0 [6,3,5,0,2,1]))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3806 0 1 2 0 [0,1,2,3,4,5,6])) (DG 5 0)) (DG 5 1)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 949 0 2 0 0 [0,2,3,4,5])) (DG 4 0)) (DG 4 1)) (BS 2 (DG 4 1) (DG 4 1))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 2) (DL 0))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DG 5 0) (DG 5 0))) (DR 3))) (DR 0)))) (DF 5) (SB (SW 38 0 0 0 0 [5,1])) (DF 5) (DF 5) (SB (SW 38 0 0 0 0 [5,1])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 5 0) (DG 5 0))) (DR 3))) (DR 0)))) (DF 5) (SB (SW 38 0 0 0 0 [5,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 4207 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2460 2 1 0 0 [5,6,4,3,1])) (DR 5)) (DL 5)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 55 0 0 0 0 [3,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DL 3)) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 701 1 0 0 0 [3,5,4,1]))) (DG 6 0))) (DL 3)) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 0 1 0 0 0 [0,2])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 701 1 0 0 0 [2,4,3,1]))) (DG 5 0))) (DL 2)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 0 1 0 0 0 [0,1])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (DG 5 0))) (DR 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (DG 5 0))) (DR 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 4211 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2011 0 2 1 0 [2,1,6])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2007 0 2 1 0 [2,1,6])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4139 0 1 2 0 [0,1,2,3,4,5,6])) (DG 5 1))) (BS 2 (DG 3 0) (DG 5 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4139 0 1 2 0 [0,1,2,3,4,5,6])))) (BS 2 (DG 3 0) (DG 5 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4139 0 2 1 0 [0,1,3,2,5,6,4])))) (BS 2 (DG 3 0) (DG 6 1)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4139 0 1 2 0 [0,1,2,3,4,5,6])))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl56_ok : checkNarSlice certNarTbl 4216 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4131 0 2 1 0 [0,1,3,2,5,6,4])) (DG 6 0)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4132 0 2 1 0 [0,1,3,2,6,5,4])) (DG 5 0)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4131 0 2 1 0 [0,1,3,2,5,6,4]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4132 0 2 1 0 [0,1,3,2,6,5,4]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4134 0 2 1 0 [0,1,3,2,5,6,4])) (DG 4 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 30 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl57_ok : checkNarSlice certNarTbl 4221 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4133 0 2 1 0 [0,1,3,2,4,6,5])) (DG 5 0)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 1461 0 2 0 0 [0,2,1,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4134 0 2 1 0 [0,1,3,2,5,6,4]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 22 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4133 0 2 1 0 [0,1,3,2,4,6,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 1072 0 2 0 0 [0,2,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 4133 2 0 1 0 [3,6,4,5,0,1,2]))) (DL 3)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 1072 0 2 0 0 [0,2,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl58_ok : checkNarSlice certNarTbl 4226 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 486 2 0 0 0 [6,5,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [5,6,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 486 2 0 0 0 [6,5,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl59_ok : checkNarSlice certNarTbl 4230 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [1,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 486 2 0 0 0 [6,5,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 1 2 0 0 [2,4,6])) (DG 4 1)) (DG 5 1)) (DR 2)) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 1 0 0 0 [2,3,1])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1))) (DR 2)) (DL 2))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 2 0 0 [2,4,6])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 392 1 2 0 0 [2,4,6])) (DG 4 1)) (DG 5 1))) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [2,3,1])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 392 1 0 0 0 [2,3,1])) (DG 4 1)) (BP 2 (DG 6 0) (DG 4 1)))) (DL 2))) (DL 0))) (DF 6) (DF 6) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 4) (DF 6) (DF 4) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 2089 2 0 1 0 [5,6,1]))) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl60_ok : checkNarSlice certNarTbl 4234 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4144 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 22 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [2,3,6])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [2,3,6])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 422 1 2 0 0 [3,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 2 1 0 0 [5,6,4])) (DN (SW 410 2 1 0 0 [5,6,2]))) (DL 5)) (DG 3 0)) (DL 2)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 2 1 0 0 [5,6,4])) (DN (SW 486 1 0 0 0 [4,3,1]))) (DL 5)) (DG 3 0)) (DL 2))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))
]
private theorem sl61_ok : checkNarSlice certNarTbl 4238 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (BP 2 (DR 3) (DN (SW 4139 2 0 1 0 [3,6,4,5,0,1,2]))) (DL 3)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 4144 2 0 1 0 [4,5,6,0,1,3,2]))) (DG 3 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 22 2 0 0 0 [3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4144 2 0 1 0 [4,5,6,0,1,3,2])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 30 2 0 0 0 [3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (DR 1) (DG 2 0)) (DL 1))) (BP 0 (BS 1 (BP 1 (DR 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 4139 1 2 0 0 [1,3,4,2,5,6,0]))))) (DL 1)) (BS 1 (BP 1 (DR 1) (BS 2 (DG 4 0) (DG 6 1))) (DL 1))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 4135 0 2 1 0 [0,1,3,2,6,4,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 4242 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 6 0) (DG 3 1)))) (DG 1 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)) (DG 1 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DR 4)))) (BP 0 (DR 0) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DR 4)))))) (SB (SW 201 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 714 0 1 0 0 [0,1,2,4]))))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 4247 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 714 0 1 0 0 [0,1,2,3])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 163 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 562 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 4) (DN (SW 714 0 1 0 0 [0,1,2,3]))) (DG 5 1))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 1003 2 0 0 0 [3,5,4,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 163 0 0 0 0 [0,4,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 247 2 1 0 0 [2,3,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 3085 0 1 2 0 [0,1,2,4,5,6]))))))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1041 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 22 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1041 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 22 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 4252 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2670 1 2 0 0 [3,5,6,0,2,1]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (SB (SW 198 0 0 0 0 [3,0,0,1])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4139 0 2 1 0 [0,1,3,2,5,6,4]))))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4132 0 2 1 0 [0,1,3,2,6,5,4])) (DG 5 0)) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4131 0 2 1 0 [0,1,3,2,5,6,4]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4132 0 2 1 0 [0,1,3,2,6,5,4]))) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 4140 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 4 0))))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 4257 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 700 0 1 0 0 [0,1,2,4])) (DG 6 0)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 22 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 700 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 22 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3007 0 2 1 0 [0,1,3,2,5,6])))) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 57 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1041 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (SB (SW 22 0 0 0 0 [4,0])) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 336 0 2 0 0 [0,1,3])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (SB (SW 237 1 0 0 0 [5,4,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 4263 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,5])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3005 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 153 0 0 0 0 [0,1,3])) (DN (SW 153 0 0 0 0 [0,1,3]))) (DG 2 0))) (DL 0)))) (DF 3)) (DF 6) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 4268 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 336 0 1 0 0 [0,1,2])) (DN (SW 336 0 1 0 0 [0,1,2])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 5) (DF 6) (DF 4)) (DF 2) (DF 2) (SB (SW 49 2 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 694 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4128 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 91 0 0 0 0 [6,0,1])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 4272 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 703 0 2 0 0 [0,1,5,6])) (DG 4 1)))) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 91 0 0 0 0 [5,0,1])) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 694 0 1 0 0 [0,1,2,4])) (DN (SW 694 0 1 0 0 [0,1,2,4])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 694 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 153 0 0 0 0 [0,1,3])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 694 0 1 0 0 [0,1,2,3])) (DN (SW 694 0 1 0 0 [0,1,2,3])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 131 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 4277 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 694 0 1 0 0 [0,1,2,3])) (DR 4))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 91 0 0 0 0 [4,0,1])) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2166 0 2 1 0 [0,1,3,6])) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 153 0 0 0 0 [0,1,2])) (DG 3 1)))) (DL 0)))) (DF 2)) (DF 3) (SB (SW 55 1 0 0 0 [4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1042 0 2 0 0 [0,1,4,5,6])) (DN (SW 703 0 2 0 0 [0,1,4,5]))))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 2166 0 1 2 0 [0,1,2,3])) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 55 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 91 0 0 0 0 [4,0,1])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 4281 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 462 2 1 0 0 [6,5,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (SB (SW 247 2 0 0 0 [3,5,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 486 2 1 0 0 [6,5,3])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 694 1 2 0 0 [2,3,4,6])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 410 1 2 0 0 [2,4,5])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DL 3) (BP 2 (DN (SW 546 2 1 0 0 [3,6,5,2])) (DG 6 0)))) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 22 0 0 0 0 [3,0])) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 460 2 1 0 0 [6,5,3])) (DN (SW 2413 0 1 2 0 [0,1,2,3,5])))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2))
]
private theorem sl71_ok : checkNarSlice certNarTbl 4285 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 1 0 0 [6,5,2]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 784 2 1 0 0 [6,5,3,2]))) (DG 4 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 247 2 0 0 0 [2,5,0])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 339 2 1 0 0 [5,6,4]))) (DG 2 0)) (BS 2 (DG 6 1) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (SB (SW 71 1 0 0 0 [3,5,4])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3048 0 2 1 0 [0,2,1,6,3,4]))) (DG 2 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 1080 0 1 0 0 [0,5,2,1,3])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2408 1 2 0 0 [3,5,6,0,1])))) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 681 0 2 0 0 [3,0,1,4])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 4290 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2266 1 2 0 0 [3,5,6,0,1]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 969 0 2 0 0 [3,0,2,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2267 1 2 0 0 [3,5,6,0,1]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 631 0 2 0 0 [3,0,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2266 1 0 2 0 [3,4,0,5,6]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 971 0 2 0 0 [3,0,2,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2272 1 0 2 0 [3,0,1,2,5]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 972 0 2 0 0 [3,0,2,4,5])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [4,6,5,2])) (DG 3 1)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl73_ok : checkNarSlice certNarTbl 4295 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4157 0 1 2 0 [0,1,2,3,4,5,6])) (DG 6 0))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 4 1) (DN (SW 4156 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 6 0) (DG 3 1)))))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 339 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (SB (SW 71 1 0 0 0 [3,5,4])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 4300 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 339 0 1 0 0 [0,1,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (SB (SW 732 0 1 0 0 [5,6,3,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 42 1 0 0 0 [6,4])) (DG 1 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 42 1 0 0 0 [0,3]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 339 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,3])) (DR 1)) (DL 1)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 732 0 1 0 0 [5,6,3,4])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 339 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 4 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 339 0 1 0 0 [0,1,3]))) (DG 4 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl75_ok : checkNarSlice certNarTbl 4305 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3107 0 2 1 0 [0,2,4,6,5,3])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4216 2 0 1 0 [4,5,6,0,1,3,2]))))) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DL 4) (BP 2 (DN (SW 4150 0 1 2 0 [0,1,2,3,4,5,6])) (DG 5 0)))) (DG 1 0))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 4150 0 1 2 0 [0,1,2,3,4,5,6]))))) (DG 1 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl76_ok : checkNarSlice certNarTbl 4309 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 4150 0 1 2 0 [0,1,2,3,4,5,6])) (DG 5 0))) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 4150 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 4152 0 1 2 0 [0,1,2,3,4,5,6]))))) (DG 1 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4225 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 2 0 0 0 [4,5])) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4226 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1461 0 2 0 0 [0,2,1,3,4,5]))) (DG 3 0))) (DL 0)))) (DF 2)) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 4314 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4227 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 22 2 0 0 0 [4,5])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4228 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1072 0 2 0 0 [0,2,4,5,6])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4229 0 1 2 0 [0,1,2,3,4,5,6])) (DR 3)) (DL 3)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1072 0 2 0 0 [0,2,3,5,6])) (DR 3)) (DL 3))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4217 0 1 2 0 [0,1,2,3,4,5,6]))))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4218 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 4319 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4232 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4231 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4233 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4241 0 1 2 0 [0,1,2,3,4,5,6]))) (DL 5)) (DR 2)) (DL 2))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4238 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 22 2 0 0 0 [4,5])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 4324 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4244 0 1 2 0 [0,1,2,3,4,5,6]))) (DL 4)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 2 0 0 0 [3,4])) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3305 2 1 0 0 [3,6,5,4,2,1]))) (DL 3)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 2 0 0 0 [2,3])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3691 0 2 1 0 [0,2,1,6,5,4,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4239 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 3304 1 2 0 0 [1,3,4,2,6,5])) (DG 4 1)))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 2 1 0 0 0 [6,1])) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4246 0 1 2 0 [0,1,2,3,4,5,6])) (DR 6)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 4329 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 4255 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4264 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4264 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 22 0 0 0 0 [4,0])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2457 0 1 2 0 [0,1,2,3,5]))) (DL 6)) (DG 2 1))) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 2 2 0 0 0 [4,5])) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4212 1 0 2 0 [4,5,6,0,2,1,3])) (DG 3 1)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4242 1 2 0 0 [4,5,6,0,2,3,1])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 4335 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 722 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 722 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 722 0 1 0 0 [0,1,2,3])) (DG 6 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 5) (DF 5) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 3 1) (DN (SW 3121 0 1 2 0 [0,1,2,3,4,5]))))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 3 1)) (BP 2 (DG 5 1) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 724 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 6) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3133 0 1 2 0 [0,1,2,3,4,5])) (DR 4)) (BP 2 (DG 6 0) (DR 4))) (BS 2 (DG 3 0) (BP 2 (DG 6 0) (DR 4))))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1))
]
private theorem sl82_ok : checkNarSlice certNarTbl 4340 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 483 2 1 0 0 [6,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4286 0 2 1 0 [0,2,1,6,5,4,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4287 0 1 2 0 [0,1,2,3,4,5,6])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (BP 2 (DG 5 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 746 1 2 0 0 [3,4,5,6])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 746 2 1 0 0 [4,6,5,2])) (DG 3 1))) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 728 1 2 0 0 [2,4,5,6])) (DG 4 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl83_ok : checkNarSlice certNarTbl 4346 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 5 0)) (BP 2 (DN (SW 398 1 0 0 0 [1,3,2])) (DG 5 0))) (DG 2 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 546 0 1 0 0 [0,1,2,4]))) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 6) (DF 5) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 976 1 2 0 0 [0,2,3,1,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 1) (DN (SW 549 0 2 0 0 [0,1,3,6]))) (DG 3 0)))) (DG 1 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 549 0 1 0 0 [0,1,2,4]))) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 2987 0 1 2 0 [0,1,2,4,5,6]))))))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 2988 0 1 2 0 [0,1,2,4,5,6]))) (DG 4 0))))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl84_ok : checkNarSlice certNarTbl 4352 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 4) (DN (SW 999 2 0 0 0 [4,4,6,5,0]))) (DG 5 1))) (DG 2 0)) (DR 0)))) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 169 0 0 0 0 [0,4,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 247 2 1 0 0 [2,3,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 3235 0 1 2 0 [0,1,2,3,4,5])))) (DG 4 0))) (DR 0)))) (DF 2) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 0)) (BP 2 (DG 3 1) (DN (SW 3228 0 1 2 0 [0,1,2,3,4,6])))) (DG 4 0))) (DR 0)))) (DF 2) (SB (SW 49 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 3239 0 1 2 0 [0,1,2,3,5,6])))))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3238 0 1 2 0 [0,1,2,3,5,6])) (DG 6 0)) (DG 5 0)))) (DR 0)))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 203 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl85_ok : checkNarSlice certNarTbl 4358 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 2604 0 1 2 0 [1,2,4,5,6]))) (DG 2 0)))) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 643 2 1 0 0 [1,2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3232 1 2 0 0 [3,4,5,6,0,1])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (SB (SW 873 1 2 0 0 [0,2,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3086 1 2 0 0 [1,2,3,6,4,0]))))) (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))))) (DR 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 149 0 0 0 0 [5,0,1])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 5 1) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 4363 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 6 0)) (BP 2 (DG 3 1) (DN (SW 1090 0 1 0 0 [0,1,2,4,5]))))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 69 0 0 0 0 [0,4,1])) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 2 0 0 [0,1,3,5,6]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 5) (DF 3) (SB (SW 69 0 0 0 0 [0,5,1])) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [5,0,0,3]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 2 0 0 [0,1,3,5,6])) (DR 5)) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (SB (SW 199 0 0 0 0 [5,0,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 464 1 2 0 0 [3,4,6])) (DG 4 1)) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 1) (DG 4 0))) (BP 1 (DG 2 1) (DG 3 0)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 4368 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 741 0 2 0 0 [0,1,3,6]))) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (SB (SW 49 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 396 0 2 0 0 [0,1,3])) (DN (SW 741 0 2 0 0 [0,1,3,6]))) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (SB (SW 49 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 741 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 741 0 2 0 0 [0,1,3,6])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 4372 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 398 0 2 0 0 [0,1,3])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 398 0 2 0 0 [0,1,3])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 398 0 2 0 0 [0,1,3])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 398 0 2 0 0 [0,1,3])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 4376 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 287 2 0 0 0 [4,5,1]))) (BP 2 (DG 3 1) (DN (SW 743 2 0 0 0 [4,6,5,1])))) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 49 0 0 0 0 [4,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DL 4) (BP 2 (DG 5 0) (DN (SW 2985 2 0 1 0 [4,5,6,0,2,3]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 4) (BP 2 (DG 5 0) (DN (SW 2986 2 0 1 0 [4,5,6,0,2,3]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 396 0 1 0 0 [0,1,2]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 469 0 1 0 0 [1,2,3]))) (DG 5 1))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4) (DF 5)) (SB (SW 858 2 0 0 0 [3,5,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 4380 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 396 0 1 0 0 [0,1,2])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 469 0 1 0 0 [1,2,3])) (DG 4 1)))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (SB (SW 49 2 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 728 1 0 0 0 [2,3,0,1])) (DR 5)) (BP 2 (DG 6 0) (DR 5))) (DR 2)) (BP 1 (DG 4 0) (DR 2))) (BS 1 (DG 3 1) (BP 1 (DG 4 0) (DR 2)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 2 0 0 0 [4,6,5,0,2]))) (DG 2 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 199 0 0 0 0 [4,0,0,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (DG 1 0)) (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 6 0)) (BP 2 (DG 5 1) (DN (SW 1090 1 0 0 0 [2,4,3,0,1])))) (DR 2)))))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 181 1 0 0 0 [1,1,0,2])) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (SB (SW 199 0 0 0 0 [2,0,0,1])) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 2590 0 1 2 0 [1,2,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 4384 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2596 0 1 2 0 [1,2,4,5,6])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 1 2 0 0 [3,4,5])) (DN (SW 738 1 2 0 0 [3,4,5,6]))) (BP 2 (DN (SW 736 1 2 0 0 [3,4,5,6])) (DG 6 0))) (BS 2 (DG 5 0) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 168 1 0 0 0 [3,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2590 2 0 1 0 [4,5,1,3,2])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DL 4) (BP 2 (DN (SW 383 2 1 0 0 [4,6,5])) (DG 3 1)))) (BP 1 (DG 1 1) (BS 2 (DL 4) (BP 2 (DN (SW 735 2 1 0 0 [4,6,5,3])) (DG 3 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 71 2 0 0 0 [3,2,5])) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1))
]
private theorem sl92_ok : checkNarSlice certNarTbl 4389 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 287 1 2 0 0 [2,4,6])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 990 1 2 0 0 [2,3,4,5,6])) (DG 4 1)))) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 743 1 2 0 0 [2,3,4,6])) (DG 4 1))) (DG 3 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 71 2 0 0 0 [3,2,4])) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 383 2 1 0 0 [4,6,5])) (DG 5 0))) (BS 2 (DL 4) (BP 2 (DN (SW 738 2 1 0 0 [4,6,5,3])) (DG 5 0)))) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 736 2 1 0 0 [4,6,5,3])) (DG 5 0))) (DG 3 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 2) (BP 2 (DN (SW 168 2 0 0 0 [2,4,3])) (DG 3 0))) (DG 1 0))))) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 287 1 2 0 0 [2,3,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 737 2 1 0 0 [4,6,5,3])) (DG 3 1)))) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 735 2 1 0 0 [4,6,5,3])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 752 2 1 0 0 [4,6,5,3])) (DG 3 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 71 2 0 0 0 [3,2,5])) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))
]
private theorem sl93_ok : checkNarSlice certNarTbl 4393 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 383 2 1 0 0 [4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 737 2 1 0 0 [4,6,5,3])) (DG 3 1)))) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 735 2 1 0 0 [4,6,5,3])) (DG 3 1))) (DG 2 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 71 2 0 0 0 [3,2,5])) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 383 1 2 0 0 [1,2,3]))) (BP 2 (DG 3 1) (DN (SW 735 1 2 0 0 [1,2,3,5])))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (SB (SW 71 1 0 0 0 [1,5,2])) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 1 0 0 [4,6,2])) (DN (SW 737 1 2 0 0 [1,2,3,6]))) (BP 2 (DN (SW 735 1 2 0 0 [1,2,3,6])) (DN (SW 752 1 2 0 0 [1,2,3,6])))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 1 0 0 0 [1,5,2])) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl94_ok : checkNarSlice certNarTbl 4396 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 383 1 2 0 0 [1,2,3])) (DN (SW 737 1 2 0 0 [1,2,3,5]))) (BP 2 (DN (SW 735 1 2 0 0 [1,2,3,5])) (DG 6 0))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 1 0 0 0 [1,5,2])) (DF 3) (DF 6) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 2607 0 1 2 0 [1,2,3,4,5]))) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 773 0 1 0 0 [4,2,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 2 1 0 [0,1,3,2,5,4])) (DG 3 1)))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 171 0 0 0 0 [5,0,1])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 171 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3220 0 2 1 0 [0,1,3,2,5,6])))) (DG 2 1)))))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 171 0 0 0 0 [4,0,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 4399 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4422 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 3 0) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (SB (SW 24 1 0 0 0 [6,4])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0)))))) (DF 4) (DF 5) (DF 4) (DF 2) (DF 4) (DF 2) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (DG 1 0)))) (SB (SW 42 0 0 0 0 [6,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 547 0 2 0 0 [0,1,3,5])) (DN (SW 548 0 2 0 0 [0,1,3,5]))) (DG 3 0)) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2662 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1)) (DG 3 0)) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 4404 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DG 5 0) (DG 5 0)))) (DG 1 0)))) (SB (SW 18 0 0 0 0 [6,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 551 0 2 0 0 [0,1,3,5])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DG 4 0))) (DG 1 0)))) (SB (SW 18 0 0 0 0 [6,0])) (DF 5) (DF 5) (SB (SW 18 0 0 0 0 [6,0])) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 4430 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (DG 4 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 53 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 4409 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 3247 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1))) (DG 4 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 179 2 0 0 0 [1,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 4431 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 3248 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)))) (DF 3) (SB (SW 53 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 563 0 1 0 0 [0,1,2,5])))) (BS 2 (DL 6) (BP 2 (DG 3 1) (DN (SW 245 1 0 0 0 [4,5,1])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 178 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 4413 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DL 6) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 178 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 1 0))))) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 564 0 1 0 0 [0,1,2,5])))))) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 5) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 178 0 0 0 0 [0,5,3])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 5 1) (BP 2 (DN (SW 248 0 2 0 0 [0,1,3])) (DG 3 1))))) (DG 1 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 4417 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2601 0 2 1 0 [2,1,4,5,3])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 777 1 2 0 0 [0,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 4) (DN (SW 747 2 0 0 0 [4,6,5,0]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 0) (DN (SW 747 1 0 0 0 [3,5,4,0]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 747 1 2 0 0 [3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl100_ok : checkNarSlice certNarTbl 4422 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 3 1) (DG 4 1))) (DG 2 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 3 1) (DN (SW 1117 2 0 0 0 [5,6,0,3,1])))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 202 2 0 0 0 [4,4,5,6])) (DF 2)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 202 2 0 0 0 [1,1,3,4])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 476 0 1 0 0 [1,2,3])) (DG 5 0))) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 1117 0 2 0 0 [0,1,4,5,6])) (DG 6 0))) (DG 3 0)) (DG 2 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (BP 2 (DN (SW 44 1 0 0 0 [0,1])) (DG 3 0))) (DR 0)) (DL 0)))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (SB (SW 202 0 0 0 0 [4,4,0,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 3 1) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 6 0) (DG 5 1))) (DG 3 0)))) (BP 0 (DG 1 0) (BS 1 (DG 3 1) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1117 0 1 0 0 [0,1,2,3,4])) (DG 5 1))) (DG 4 0)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 202 0 0 0 0 [6,6,0,1])) (DF 5)) (DF 6) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (SB (SW 202 0 0 0 0 [2,2,0,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4435 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 4427 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4439 0 1 2 0 [0,1,2,3,4,5,6]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (DG 3 0) (BP 2 (DR 4) (DG 3 1)))) (BP 1 (DR 2) (BS 2 (DG 3 0) (BP 2 (DR 4) (DG 5 0)))))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (DG 3 0) (BP 2 (DR 4) (DG 3 1)))) (BP 1 (DR 2) (BS 2 (DG 3 0) (BP 2 (DR 4) (DN (SW 4446 0 1 2 0 [0,1,2,3,4,5,6]))))))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 1) (BP 1 (DR 2) (DG 3 0)))) (BP 0 (DR 0) (BS 1 (DG 3 1) (BP 1 (DR 2) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DN (SW 4447 0 1 2 0 [0,1,2,3,4,5,6]))))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 2) (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DN (SW 4449 0 1 2 0 [0,1,2,3,4,5,6]))))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 2 1 0 [0,1,3,2,5,4])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DN (SW 178 0 0 0 0 [0,5,3])))) (DG 3 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 4431 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4418 0 2 1 0 [0,1,3,2,6,5,4])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4416 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4420 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 160 0 0 0 0 [4,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 4421 0 2 1 0 [0,1,3,2,6,5,4])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 178 0 0 0 0 [0,4,2])) (DG 3 1))) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 4436 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3221 0 2 1 0 [0,1,3,2,6,4])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 178 0 0 0 0 [0,4,2])))) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4418 0 2 1 0 [0,1,3,2,6,5,4])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3220 0 2 1 0 [0,1,3,2,5,6])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4419 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 473 0 1 0 0 [3,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 4440 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 0 2 0 0 [1,3,5])) (DN (SW 469 0 2 0 0 [1,3,6]))) (DG 3 0)) (BS 2 (DG 4 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 49 0 0 0 0 [5,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2517 1 2 0 0 [3,5,6,2,1]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0))))) (SB (SW 71 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (SB (SW 49 0 0 0 0 [6,1])) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 402 2 0 0 0 [4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 402 2 0 0 0 [4,6,5])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 71 2 0 0 0 [3,2,5])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 5 0)) (BP 2 (DN (SW 402 1 0 0 0 [2,4,3])) (DG 5 0))) (DG 3 0))) (BS 1 (DG 3 1) (DG 3 1))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2))
]
private theorem sl105_ok : checkNarSlice certNarTbl 4444 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 0 1 2 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3363 0 1 2 0 [1,2,3,4,5,6])) (DN (SW 2590 0 1 2 0 [1,2,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 1034 1 0 0 0 [6,5,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 567 1 2 0 0 [0,0,3,1])) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 5 1)) (BP 2 (DN (SW 402 1 2 0 0 [2,4,5])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 5 1)) (BP 2 (DN (SW 402 1 0 0 0 [2,4,3])) (DG 5 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [1,0,3])) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 4448 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DR 6) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 5) (DF 2) (DF 5) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DR 6) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (DN (SW 207 0 0 0 0 [0,3,1,2]))))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 4451 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3219 0 2 1 0 [0,2,1,6,3,4]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 2 1 0 [0,1,3,2,5,4])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 5) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DN (SW 178 0 0 0 0 [0,5,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3222 0 2 1 0 [0,1,3,2,5,6])) (DG 3 1)))))))) (DF 3) (SB (SW 1118 0 1 0 0 [0,1,2,5,4])) (DF 3) (DF 3) (SB (SW 1118 0 1 0 0 [0,1,2,5,4])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3224 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 178 0 0 0 0 [0,4,2])) (DG 3 1))))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 4454 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3220 0 2 1 0 [0,1,3,2,5,6])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 178 0 0 0 0 [0,4,2])))))))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4418 0 2 1 0 [0,1,3,2,6,5,4])))) (DG 2 1)))))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3222 0 2 1 0 [0,1,3,2,5,6])) (DG 3 1))) (DG 2 1)))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 178 0 0 0 0 [0,4,2])) (DG 3 1)))))) (DF 3) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4421 0 2 1 0 [0,1,3,2,6,5,4])) (DG 3 1))) (DG 2 1)))))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (DG 3 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 4458 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 3 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 2590 0 1 2 0 [1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 3 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (SB (SW 762 0 2 0 0 [0,1,2,6])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (SB (SW 1105 1 2 0 0 [0,2,4,3,5])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 3 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2596 0 1 2 0 [1,2,3,4,5])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1126 1 2 0 0 [0,2,4,3,5])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4422 0 1 2 0 [0,1,2,3,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 3 0) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl110_ok : checkNarSlice certNarTbl 4462 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3376 0 2 1 0 [2,1,5,6,3,4])) (DN (SW 3525 0 2 1 0 [0,2,1,5,6,3,4]))) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1199 2 0 0 0 [4,4,6,5,0,1])) (DG 6 0)) (DG 2 0)) (DR 0))))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1199 2 1 0 0 [1,1,4,5,0,2])) (DG 4 0)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1542 0 1 0 0 [0,5,2,1,6,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3525 0 2 1 0 [0,2,1,5,6,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (SB (SW 1542 0 1 0 0 [0,5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 1559 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1560 0 2 0 0 [3,1,2,4,5,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3380 1 2 0 0 [4,3,6,5,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 1560 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (SB (SW 1560 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 4465 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2013 2 1 0 0 [6,3,2])) (DG 2 1)) (BP 2 (DN (SW 2025 0 1 2 0 [1,2,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 389 1 2 0 0 [0,3,4])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2258 0 2 1 0 [0,2,3,4,5])) (DG 2 1)) (BP 2 (DN (SW 1966 1 2 0 0 [5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2100 0 1 2 0 [0,1,2,5])) (DG 2 1)) (BP 2 (DN (SW 2074 1 2 0 0 [5,4,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 298 1 2 0 0 [0,4,1])) (DR 1)) (BP 2 (DN (SW 325 2 1 0 0 [1,5,4])) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 2 0 0 [0,1,3,5,6]))) (DG 3 0)))) (DR 0)))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 5) (DF 3) (SB (SW 181 0 0 0 0 [0,0,5,3])) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [0,0,5,3]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [3,1,4])) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 4469 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4414 0 2 1 0 [0,1,3,2,5,6,4])) (DG 3 1))))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))) (DR 0))))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 51 2 0 0 0 [3,4])) (DR 1))) (BS 2 (DL 1) (BP 2 (DN (SW 51 2 0 0 0 [3,4])) (DR 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 2 0 0 0 [4,6,5,0,2]))) (DG 2 0)))) (DR 0)))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,4,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [3,1,4])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1090 2 0 0 0 [4,6,5,0,2])) (DR 4)) (DG 2 0)))) (DR 0)))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [0,0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [3,1,4])) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 4472 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3193 0 1 2 0 [0,1,2,4,5,6])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 976 1 2 0 0 [0,3,4,1,5])) (DG 4 1)) (DG 4 0)) (DG 3 0)) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 559 0 2 0 0 [0,0,2,6]))) (DG 5 0)) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 46 2 0 0 0 [1,5]))) (DG 4 0)) (DG 3 0)) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 559 0 2 0 0 [0,0,2,6]))) (DG 5 1)) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 46 2 0 0 0 [1,5]))) (DG 4 1)) (DG 3 0)) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 395 0 2 0 0 [0,5,6]))) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (SB (SW 180 0 0 0 0 [0,5,0,2])) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 4475 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4355 0 1 2 0 [0,1,2,3,4,5,6])) (DG 5 1)) (BP 2 (DG 6 0) (DG 5 1))) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 384 0 2 0 0 [0,1,3])) (DG 3 1)) (BP 2 (DN (SW 399 0 2 0 0 [0,1,3])) (DG 3 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 384 0 2 0 0 [0,1,3])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 384 0 2 0 0 [0,1,3])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 5 1) (DG 5 1)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 4479 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [4,5,1])) (DN (SW 990 2 0 0 0 [4,6,5,0,1]))) (BP 2 (DN (SW 743 2 0 0 0 [4,6,5,1])) (DG 6 0))) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 71 0 0 0 0 [0,4,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 42 0 0 0 0 [4,1])) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 2 0 0 0 [1,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 70 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [0,3,5])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DR 4))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 6) (DF 2)) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 4483 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [0,3,6])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 4 0))) (DR 0)))) (DF 3) (SB (SW 70 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 3 1)) (BP 2 (DG 5 1) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 746 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (BS 2 (DG 5 1) (BP 2 (DG 5 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 746 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 4487 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 3 1)) (BP 2 (DG 5 1) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 746 0 2 0 0 [0,1,3,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 4 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (SB (SW 55 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 4490 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 3 1))))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (DN (SW 121 0 0 0 0 [0,6,3])) (DG 2 1))) (DG 3 0)) (DL 6)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,2])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl119_ok : checkNarSlice certNarTbl 4495 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 733 0 1 0 0 [5,3,6,4])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 42 1 0 0 0 [6,4])) (DG 2 1))) (DG 3 0)) (DL 5)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,2])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,3])) (DG 5 0)) (DL 4)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 738 2 0 0 0 [4,6,5,1])) (DG 5 0)) (DL 4)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,3])) (DG 5 0)) (DL 4)) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,1])) (DG 3 0)) (DL 2)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5))
]
private theorem sl120_ok : checkNarSlice certNarTbl 4497 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 990 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 4499 sl121 = true := rfl

theorem nar_part8_ok : ∀ i, 4000 ≤ i → i < 4500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 4238
  · 
    by_cases h1 : i < 4107
    · 
      by_cases h2 : i < 4058
      · 
        by_cases h3 : i < 4032
        · 
          by_cases h4 : i < 4015
          · 
            by_cases h5 : i < 4005
            · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 4005; omega)
            · 
              by_cases h6 : i < 4010
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 4010; omega)
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 4015; omega)
          · 
            by_cases h7 : i < 4024
            · 
              by_cases h8 : i < 4020
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 4020; omega)
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 4024; omega)
            · 
              by_cases h9 : i < 4028
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 4028; omega)
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 4032; omega)
        · 
          by_cases h10 : i < 4046
          · 
            by_cases h11 : i < 4039
            · 
              by_cases h12 : i < 4035
              · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 4035; omega)
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 4039; omega)
            · 
              by_cases h13 : i < 4042
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 4042; omega)
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 4046; omega)
          · 
            by_cases h14 : i < 4053
            · 
              by_cases h15 : i < 4049
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 4049; omega)
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 4053; omega)
            · 
              by_cases h16 : i < 4056
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 4056; omega)
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 4058; omega)
      · 
        by_cases h17 : i < 4081
        · 
          by_cases h18 : i < 4068
          · 
            by_cases h19 : i < 4062
            · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 4062; omega)
            · 
              by_cases h20 : i < 4065
              · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 4065; omega)
              · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 4068; omega)
          · 
            by_cases h21 : i < 4076
            · 
              by_cases h22 : i < 4072
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 4072; omega)
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 4076; omega)
            · 
              by_cases h23 : i < 4079
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 4079; omega)
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 4081; omega)
        · 
          by_cases h24 : i < 4091
          · 
            by_cases h25 : i < 4086
            · 
              by_cases h26 : i < 4083
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 4083; omega)
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 4086; omega)
            · 
              by_cases h27 : i < 4088
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 4088; omega)
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 4091; omega)
          · 
            by_cases h28 : i < 4099
            · 
              by_cases h29 : i < 4094
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 4094; omega)
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 4099; omega)
            · 
              by_cases h30 : i < 4103
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 4103; omega)
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 4107; omega)
    · 
      by_cases h31 : i < 4164
      · 
        by_cases h32 : i < 4133
        · 
          by_cases h33 : i < 4119
          · 
            by_cases h34 : i < 4111
            · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 4111; omega)
            · 
              by_cases h35 : i < 4115
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 4115; omega)
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 4119; omega)
          · 
            by_cases h36 : i < 4126
            · 
              by_cases h37 : i < 4123
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 4123; omega)
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 4126; omega)
            · 
              by_cases h38 : i < 4129
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 4129; omega)
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 4133; omega)
        · 
          by_cases h39 : i < 4150
          · 
            by_cases h40 : i < 4143
            · 
              by_cases h41 : i < 4138
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 4138; omega)
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 4143; omega)
            · 
              by_cases h42 : i < 4146
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 4146; omega)
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 4150; omega)
          · 
            by_cases h43 : i < 4156
            · 
              by_cases h44 : i < 4152
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 4152; omega)
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 4156; omega)
            · 
              by_cases h45 : i < 4160
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 4160; omega)
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 4164; omega)
      · 
        by_cases h46 : i < 4203
        · 
          by_cases h47 : i < 4188
          · 
            by_cases h48 : i < 4176
            · 
              by_cases h49 : i < 4170
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 4170; omega)
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 4176; omega)
            · 
              by_cases h50 : i < 4182
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 4182; omega)
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 4188; omega)
          · 
            by_cases h51 : i < 4196
            · 
              by_cases h52 : i < 4192
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 4192; omega)
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 4196; omega)
            · 
              by_cases h53 : i < 4199
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 4199; omega)
              · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 4203; omega)
        · 
          by_cases h54 : i < 4221
          · 
            by_cases h55 : i < 4211
            · 
              by_cases h56 : i < 4207
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 4207; omega)
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 4211; omega)
            · 
              by_cases h57 : i < 4216
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 4216; omega)
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 4221; omega)
          · 
            by_cases h58 : i < 4230
            · 
              by_cases h59 : i < 4226
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 4226; omega)
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 4230; omega)
            · 
              by_cases h60 : i < 4234
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 4234; omega)
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 4238; omega)
  · 
    by_cases h61 : i < 4384
    · 
      by_cases h62 : i < 4309
      · 
        by_cases h63 : i < 4272
        · 
          by_cases h64 : i < 4252
          · 
            by_cases h65 : i < 4242
            · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 4242; omega)
            · 
              by_cases h66 : i < 4247
              · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 4247; omega)
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 4252; omega)
          · 
            by_cases h67 : i < 4263
            · 
              by_cases h68 : i < 4257
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 4257; omega)
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 4263; omega)
            · 
              by_cases h69 : i < 4268
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 4268; omega)
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 4272; omega)
        · 
          by_cases h70 : i < 4290
          · 
            by_cases h71 : i < 4281
            · 
              by_cases h72 : i < 4277
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 4277; omega)
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 4281; omega)
            · 
              by_cases h73 : i < 4285
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 4285; omega)
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 4290; omega)
          · 
            by_cases h74 : i < 4300
            · 
              by_cases h75 : i < 4295
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 4295; omega)
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 4300; omega)
            · 
              by_cases h76 : i < 4305
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 4305; omega)
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 4309; omega)
      · 
        by_cases h77 : i < 4346
        · 
          by_cases h78 : i < 4324
          · 
            by_cases h79 : i < 4314
            · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 4314; omega)
            · 
              by_cases h80 : i < 4319
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 4319; omega)
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 4324; omega)
          · 
            by_cases h81 : i < 4335
            · 
              by_cases h82 : i < 4329
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 4329; omega)
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 4335; omega)
            · 
              by_cases h83 : i < 4340
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 4340; omega)
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 4346; omega)
        · 
          by_cases h84 : i < 4368
          · 
            by_cases h85 : i < 4358
            · 
              by_cases h86 : i < 4352
              · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 4352; omega)
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 4358; omega)
            · 
              by_cases h87 : i < 4363
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 4363; omega)
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 4368; omega)
          · 
            by_cases h88 : i < 4376
            · 
              by_cases h89 : i < 4372
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 4372; omega)
              · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 4376; omega)
            · 
              by_cases h90 : i < 4380
              · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 4380; omega)
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 4384; omega)
    · 
      by_cases h91 : i < 4448
      · 
        by_cases h92 : i < 4413
        · 
          by_cases h93 : i < 4396
          · 
            by_cases h94 : i < 4389
            · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 4389; omega)
            · 
              by_cases h95 : i < 4393
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 4393; omega)
              · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 4396; omega)
          · 
            by_cases h96 : i < 4404
            · 
              by_cases h97 : i < 4399
              · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 4399; omega)
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 4404; omega)
            · 
              by_cases h98 : i < 4409
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 4409; omega)
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 4413; omega)
        · 
          by_cases h99 : i < 4431
          · 
            by_cases h100 : i < 4422
            · 
              by_cases h101 : i < 4417
              · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 4417; omega)
              · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 4422; omega)
            · 
              by_cases h102 : i < 4427
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 4427; omega)
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 4431; omega)
          · 
            by_cases h103 : i < 4440
            · 
              by_cases h104 : i < 4436
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 4436; omega)
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 4440; omega)
            · 
              by_cases h105 : i < 4444
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 4444; omega)
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 4448; omega)
      · 
        by_cases h106 : i < 4475
        · 
          by_cases h107 : i < 4462
          · 
            by_cases h108 : i < 4454
            · 
              by_cases h109 : i < 4451
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 4451; omega)
              · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 4454; omega)
            · 
              by_cases h110 : i < 4458
              · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 4458; omega)
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 4462; omega)
          · 
            by_cases h111 : i < 4469
            · 
              by_cases h112 : i < 4465
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 4465; omega)
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 4469; omega)
            · 
              by_cases h113 : i < 4472
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 4472; omega)
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 4475; omega)
        · 
          by_cases h114 : i < 4490
          · 
            by_cases h115 : i < 4483
            · 
              by_cases h116 : i < 4479
              · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 4479; omega)
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 4483; omega)
            · 
              by_cases h117 : i < 4487
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 4487; omega)
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 4490; omega)
          · 
            by_cases h118 : i < 4497
            · 
              by_cases h119 : i < 4495
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 4495; omega)
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 4497; omega)
            · 
              by_cases h120 : i < 4499
              · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 4499; omega)
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 4500; omega)

end NarP08

end XYXAvoid
